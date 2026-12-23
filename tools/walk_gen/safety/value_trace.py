# SPDX-License-Identifier: Apache-2.0
"""Symbolic value visits. Arithmetic and read nodes require range proofs
before their natural-number interpretation can be used for a machine step.
"""
from dataclasses import dataclass

from . import loop_condition, value_loop
from .compose import Gap


@dataclass(frozen=True)
class Term:
    op: str
    args: tuple = ()

    def show(self):
        if self.op in ("var", "lit"):
            return str(self.args[0])
        xs = [x.show() for x in self.args]
        if self.op == "read":
            return f"{xs[0]}[{xs[1]}]"
        if self.op == "if":
            return f"(if {xs[0]} then {xs[1]} else {xs[2]})"
        if self.op == SIGNED_LT:
            return f"({xs[0]} <ₛ{'' if self.args[2].args[0] == 64 else '32'} {xs[1]})"
        return f"({xs[0]} {self.op} {xs[1]})"


# Signed order of two natural numbers read as two's-complement values of
# the comparison width, which is the third argument.
SIGNED_LT = "signed<"


def lit(n):
    return Term("lit", (n,))


def var(name):
    return Term("var", (name,))


@dataclass(frozen=True)
class Test:
    word: int
    source: int
    bits: int
    predicate: Term
    taken: bool

    def show(self):
        return ("" if self.taken else "¬") + self.predicate.show()


@dataclass(frozen=True)
class Segment:
    index: int
    tests: tuple[Test, ...]
    writes: tuple[tuple[int, int, Term], ...]
    end: tuple[tuple[int, Term], ...]

    def get(self, reg):
        return dict(self.end)[reg]


def trace(program, abi, index, start):
    path = program.paths[index]
    regs = dict(start)
    tests, updates, flags = [], [], {}
    arrays = {var(name): bits for name, bits, _, n in abi.arguments if n is not None}
    widths = {var(name): bits for name, bits, _, n in abi.arguments if n is None}

    def fail(reason):
        raise Gap(i, row.tag, "binding", reason, paths=(path,))

    def read(r, bits=64):
        if r == 31:
            return lit(0)
        if r not in regs:
            fail("missing incoming value")
        x = regs[r]
        if x in arrays:
            fail("array base used as a number")
        if x in widths and widths[x] < bits:
            fail(f"undeclared high bits of {x.show()}")
        if bits < 64 and x.op != "lit" and widths.get(x) != bits:
            if x.op != "read" or arrays[x.args[0]] != bits:
                fail(f"missing {bits}-bit projection for {x.show()}")
        return x

    def condition(c):
        src = loop_condition.producer(program.rows, path, i)
        if src not in flags:
            fail("unresolved comparison")
        bits, a, b = flags[src]
        if c in (0, 1):
            return src, bits, Term("=", (a, b)), c == 0
        if c in (2, 3):
            return src, bits, Term("<", (a, b)), c == 3
        if c in (8, 9):
            return src, bits, Term("<", (b, a)), c == 8
        # LT/GE and GT/LE keep the machine meaning. The author's invariant
        # carries any range the model needs. Reads and arithmetic are proved
        # from the generated bounds alone (value_bounds).
        if c in (10, 11):
            return src, bits, Term(SIGNED_LT, (a, b, lit(bits))), c == 11
        if c in (12, 13):
            return src, bits, Term(SIGNED_LT, (b, a, lit(bits))), c == 12
        fail("unsupported comparison polarity")

    for i in path.words:
        row = program.rows[i]
        t, f = row.tag, row.fields
        rd = f[-1] if f else None
        if t in ("jump", "ret", "nop"):
            continue
        if row.flow == "branch":
            chosen = dict(path.edges)[i] == row.targets[0]
            if t in ("cbz", "cbnz"):
                bits = 32 << f[0]
                src, test, sense = i, Term("=", (read(f[2], bits), lit(0))), t == "cbz"
            elif t == "condBranch":
                src, bits, test, sense = condition(f[1])
            else:
                fail("unsupported branch")
            tests.append(Test(i, src, bits, test, sense == chosen))
            continue
        if t == "orr" and f[0:2] == (1, 0) and f[3:5] == (0, 31):
            if f[2] != 31 and f[2] not in regs:
                fail("copy without a reaching definition")
            x = lit(0) if f[2] == 31 else regs[f[2]]
        elif t == "movz":
            x = lit(f[2] << (16 * f[1]))
        elif t in ("addImm", "subImm") and f[0] and 31 not in f[1:3]:
            rd = f[1]
            x = Term("+" if t == "addImm" else "-", (read(f[2]), lit(f[3] << (12*f[4]))))
        elif t == "ubfm" and f[:2] == (1, 1) and f[3] == 63:
            x = Term("/", (read(f[4]), lit(1 << f[2])))
        elif t == "subsImm" and f[1] == 31 and f[2] != 31:
            # CMP with a constant. Only the flags are written.
            bits = 32 << f[0]
            flags[i] = bits, read(f[2], bits), lit(f[3] << (12*f[4]))
            continue
        elif t in ("subShift", "subsShift", "addShift") and (f[1] == 1 or (f[1] == 0 and f[3] == 0)):
            bits = 32 << f[0]
            a, b = read(f[4], bits), read(f[2], bits)
            if f[3]:
                b = Term("/", (b, lit(1 << f[3])))
            if t == "subsShift":
                flags[i] = bits, a, b
            if rd == 31:
                continue
            if bits != 64:
                fail("narrow arithmetic result")
            x = Term("+" if t == "addShift" else "-", (a, b))
        elif t == "ldrReg" and f[2:4] == (3, 1):
            base = regs.get(f[4])
            if arrays.get(base) != 32 << f[0]:
                fail("missing read-only array with matching element size")
            x = Term("read", (base, read(f[1])))
        elif t in ("csinc", "csel") and f[0]:
            _, _, pred, sense = condition(f[2])
            yes, no = read(f[3]), read(f[1])
            if t == "csinc":
                no = Term("+", (no, lit(1)))
            x = Term("if", (pred, yes, no) if sense else (pred, no, yes))
        else:
            fail("no value equation")
        if rd != 31:
            updates.append((i, rd, x))
            regs[rd] = x

    def require(registers, role):
        for reg in registers:
            if reg not in regs:
                word = path.words[-1] if path.words else program.skeleton.head
                raise Gap(word, program.rows[word].tag, "binding",
                          f"missing {role} value for x{reg}", paths=(path,))

    if path.returns:
        require((abi.result,), "return")
    else:
        require(program.skeleton.stable, "stable")
        require(program.skeleton.carried, "carried")
    return Segment(index, tuple(tests), tuple(updates), tuple(sorted(regs.items())))


@dataclass(frozen=True)
class Visits:
    entry: Segment
    bypass: tuple[Segment, ...]
    body: tuple[Segment, ...]


def visits(program, abi):
    binding = program.skeleton
    start = {r: var(name) for name, _, r, _ in abi.arguments}
    start.update({n: var(name + ".length") for name, _, _, n in abi.arguments if n is not None})
    entry, = [trace(program, abi, i, start) for i, p in enumerate(program.paths) if p.kind == "enter"]
    header = {r: entry.get(r) for r in binding.stable}
    header.update(zip(binding.carried, map(var, abi.values), strict=True))
    bypass = tuple(trace(program, abi, i, start) for i, p in enumerate(program.paths) if p.kind == "skip")
    body = tuple(trace(program, abi, i, header) for i, p in enumerate(program.paths)
                 if p.kind in ("back", "exit"))
    return Visits(entry, bypass, body)


def signed(plan):
    """Whether any decision of the loop is a signed comparison."""
    def inside(x):
        return x.op == SIGNED_LT or x.op not in ("lit", "var") and any(map(inside, x.args))
    return any(inside(t.predicate) for s in (plan.entry, *plan.bypass, *plan.body) for t in s.tests) or any(
        inside(x) for s in (plan.entry, *plan.bypass, *plan.body) for _, _, x in s.writes)


# Rewrites a signed test to linear arithmetic with a case split that omega decides.
SIGNED_FORM = "BitVec.toInt_eq_toNat_cond, BitVec.toNat_ofNat"


def specialize(x, choices):
    """Fold all selects sharing a comparison together, including the latch."""
    if x.op in ("lit", "var"):
        return x
    if x.op == "if" and x.args[0] in choices:
        return specialize(x.args[1 if choices[x.args[0]] else 2], choices)
    return Term(x.op, tuple(specialize(a, choices) for a in x.args))


def preview(program, abi, plan):
    carried = program.skeleton.carried
    initial = tuple(plan.entry.get(r).show() for r in carried)
    for s in (*plan.bypass, *plan.body):
        if program.paths[s.index].returns and s.get(abi.result) in {
                var(name) for name, bits, _, n in abi.arguments if n is not None or bits < 64}:
            raise Gap(program.paths[s.index].words[-1], "ret", "binding",
                      "return is an address or has undeclared upper bits")

    def edges(s):
        path = program.paths[s.index]
        # Bind a decision once even when opposite condition codes are used.
        choices = list(dict.fromkeys(x.args[0] for _, _, x in s.writes if x.op == "if"))
        if len(choices) > 6:
            raise Gap(path.words[0], "loop", "binding", "too many independent selects")
        for k in range(1 << len(choices)):
            env = {test: bool(k & (1 << j)) for j, test in enumerate(choices)}
            given = [("" if yes else "¬") + t.show() for t, yes in env.items()]
            given.extend(("" if t.taken else "¬") + specialize(t.predicate, env).show()
                         for t in s.tests)
            if path.returns:
                out = specialize(s.get(abi.result), env).show()
            else:
                out = tuple(specialize(s.get(r), env).show() for r in carried)
            yield value_loop.Edge(f"p{s.index}_{k}", " ∧ ".join(given) or "True", out)

    return value_loop.Preview(initial, tuple(e for s in plan.body for e in edges(s)),
                              tuple(e for s in plan.bypass for e in edges(s)))
