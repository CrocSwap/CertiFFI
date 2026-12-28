# SPDX-License-Identifier: Apache-2.0
"""Register values along one visit of a search loop, with the Lean proof of each step.

A value is a Lean term over the element variables, the visit index, the length,
the base addresses and the scalar arguments. A role marks the terms that move
with the visit. Roles only select lemmas. Lean checks every equation.
"""
from dataclasses import dataclass, replace
import re

from . import flag_value, scalar
from .compare_value import holds
from .compose import Gap
from .loop_memory import SIGNED, access, effective

N = "xs.length"
LIMIT = "this is a limit of the tool, not a fault found in your function"


@dataclass(frozen=True)
class Val:
    """A 64-bit term. `low` is set if it is the zero extension of a 32-bit term."""
    wide: str
    low: str | None = None
    elem: tuple | None = None   # (term, bits) if low is its zero extension
    const: int | None = None
    diff: tuple | None = None   # operands of a 32-bit or 64-bit subtraction
    role: tuple | None = None
    raw: int | None = None      # number of an untouched scalar argument
    selem: tuple | None = None  # (term, bits, width) if this is term with its sign extended to width


def constant(c):
    return Val(f"{c}#64", const=c)


def widened(low, **kw):
    return Val(f"(BitVec.setWidth 64 {low})", low, **kw)


def kept(dest, r):
    return f"Scalar.kept (r := {dest}) (j := {r}) _ (by decide) (by decide)"


def index(a):
    return f"(i+{a})" if a else "i"


def role(kind, arr=None, a=0, *, search=None):
    at = index(a)
    base = f"(base{arr} s)"
    term = {
        "base": base,
        "cursor": f"(Exit.elem {search.arrays[arr].width if arr is not None else 0} {base} {at})",
        "limit": f"(Exit.elem {search.arrays[arr].width if arr is not None else 0} {base} {N})",
        "index": f"(BitVec.ofNat 64 {at})",
        "remain": f"(BitVec.ofNat 64 ({N} - {at}))",
        "len": f"(BitVec.ofNat 64 {N})",
    }[kind]
    return Val(term, role=(kind, arr, a))


def low32(v):
    """The low half and the simp rules used to expose it."""
    if v.const is not None:
        c = v.const % 2**32
        return f"{c}#32", [f"show BitVec.setWidth 32 ({v.wide}) = {c}#32 from rfl"]
    if v.low is not None:
        return v.low, ["Exit.lowWide"]
    if v.raw is not None:
        return f"(key{v.raw} s)", []
    return f"(BitVec.setWidth 32 {v.wide})", []


@dataclass(frozen=True)
class Test:
    """A decidable relation between two bit vectors, spelled as a Bool."""
    rel: str
    left: str
    right: str

    def __str__(self):
        if self.rel in ("eq", "ne"):
            return f"({self.left} {'==' if self.rel == 'eq' else '!='} {self.right})"
        if self.rel in ("slt", "sle"):
            return f"(BitVec.{self.rel} {self.left} {self.right})"
        if self.rel in ("bit", "nobit"):
            return f"({'!' if self.rel == 'nobit' else ''}BitVec.getLsbD {self.left} {self.right})"
        return f"decide ({self.left} {'≤' if self.rel == 'le' else '<'} {self.right})"

    def negate(self):
        if self.rel in ("eq", "ne"):
            return replace(self, rel="ne" if self.rel == "eq" else "eq")
        if self.rel in ("bit", "nobit"):
            return replace(self, rel="nobit" if self.rel == "bit" else "bit")
        other = {"le": "lt", "lt": "le", "sle": "slt", "slt": "sle"}[self.rel]
        return Test(other, self.right, self.left)

    def opposite(self):
        """Prove that self is the Boolean opposite of the negated test."""
        if self.rel == "eq":
            return f"(Bool.not_not ({self.left} == {self.right})).symm"
        if self.rel in ("ne", "nobit"):
            return "rfl"
        if self.rel == "bit":
            return "(Bool.not_not _).symm"
        lemma = {"le": "notLt", "lt": "notLe", "sle": "notSlt", "slt": "notSle"}[self.rel]
        return f"(Exit.{lemma} {self.right} {self.left}).symm"

    def flip(self, datum):
        """From datum about the negated test, prove the opposite answer for self."""
        turned, opposite = f"(congrArg not {datum})", self.opposite()
        return turned if opposite == "rfl" else f"{opposite}.trans {turned}"

    @property
    def leaves(self):
        return (self,)


@dataclass(frozen=True)
class Joined:
    """Two tests joined by CCMP or CCMN. Each side is a Test or joined again."""
    op: str
    left: object
    right: object

    def __str__(self):
        return f"({self.left} {self.op} {self.right})"

    def negate(self):
        return Joined("||" if self.op == "&&" else "&&", self.left.negate(), self.right.negate())

    def opposite(self):
        """De Morgan, from the same statement about each side."""
        a, b = (f"(show {t} = !{t.negate()} from {t.opposite()})" for t in (self.left, self.right))
        word, rule = ("and", "not_or") if self.op == "&&" else ("or", "not_and")
        return (f"((congr (congrArg {word} {a}) {b}).trans "
                f"(Bool.{rule} ({self.left.negate()}) ({self.right.negate()})).symm)")

    def flip(self, datum):
        return f"{self.opposite()}.trans (congrArg not {datum})"

    @property
    def leaves(self):
        return self.left.leaves + self.right.leaves


# The generated file states these only if one of its paths uses them.
JOIN = """theorem joinedAnd {c d fl arm n : BitVec 4} {p q : Bool} (first : condHolds c fl = p)
    (second : condHolds d arm = q) (rest : condHolds d n = false) :
    condHolds d (if condHolds c fl then arm else n) = (p && q) := by
  subst first second
  cases condHolds c fl
  · exact rest
  · rfl

theorem joinedOr {c d fl arm n : BitVec 4} {p q : Bool} (first : condHolds c fl = !p)
    (second : condHolds d arm = q) (rest : condHolds d n = true) :
    condHolds d (if condHolds c fl then arm else n) = (p || q) := by
  subst second
  rw [first]
  cases p
  · rfl
  · exact rest
"""


_CONDITIONS = {0: ("eq", "eq", False), 1: ("ne", "ne", False), 2: ("hs", "le", True),
               3: ("lo", "lt", False), 8: ("hi", "lt", True), 9: ("ls", "le", False),
               10: ("ge", "sle", True), 11: ("lt", "slt", False),
               12: ("gt", "slt", True), 13: ("le", "sle", False)}


def compare(cond, a, b, width):
    """Test at the narrowest width that gives the same answer, and its proof."""
    if cond not in _CONDITIONS:
        raise ValueError("sign or overflow condition on array data")
    rule, rel, swap = _CONDITIONS[cond]
    left, right = (b, a) if swap else (a, b)
    proof = f"Exit.{rule}{width} {a[0]} {b[0]}"

    def side(x, bits):
        text, elem, const = x[:3]
        if elem and elem[1] == bits:
            return elem[0]
        if const is not None and const < 2**bits:
            return f"{const}#{bits}"
        return None

    if rel in ("eq", "ne") and right[2] == 0 and left[3]:
        # A zero difference. The machine compares the difference with zero.
        p, q = left[3]
        extra = f"Exit.eqDiff {p[0]} {q[0]}"
        inner = compare(cond, p, q, width)
        tail = f"(Exit.{rule}{width} {p[0]} {q[0]}).symm.trans ({inner[1]})"
        if rel == "ne":
            extra = f"congrArg not ({extra})"
        return inner[0], f"({proof}).trans (({extra}).trans ({tail}))"
    signed = [x[4] for x in (left, right) if len(x) > 4 and x[4]]
    if len(signed) == 1 and signed[0][2] == width and rel in ("eq", "ne", "slt", "sle"):
        # A narrow value with the sign extended, and a written number that the narrow width holds with its sign,
        # for example TBNZ on bit 31 of an extended int8_t. Lean reads c#width as signExtend of the narrow number.
        term, bits = signed[0][:2]
        const = (right if left[4:] and left[4] else left)[2]
        half = 2 ** (bits - 1)
        if const is not None and (const < half or 2 ** width - half <= const < 2 ** width):
            narrow = f"{const % 2 ** bits}#{bits}"
            signed = [x[4] if len(x) > 4 and x[4] else (narrow, bits, width) for x in (left, right)]
    if len(signed) == 2 and signed[0][1] == signed[1][1] and rel in ("eq", "ne", "slt", "sle"):
        # Both sides are narrow values with the sign extended: test the narrow values.
        l, r = signed[0][0], signed[1][0]
        lemma = f"Exit.{'eq' if rel in ('eq', 'ne') else rel}Signed (by decide) {l} {r}"
        if rel == "ne":
            lemma = f"congrArg not ({lemma})"
        return Test(rel, l, r), f"({proof}).trans ({lemma})"
    widths = [x[1][1] for x in (left, right) if x[1]]
    if widths and widths[0] < width and rel in ("eq", "ne", "le", "lt"):
        l, r = side(left, widths[0]), side(right, widths[0])
        if l and r:
            lemma = f"Exit.{'eq' if rel in ('eq', 'ne') else rel}Wide (by decide) {l} {r}"
            if rel == "ne":
                lemma = f"congrArg not ({lemma})"
            return Test(rel, l, r), f"({proof}).trans ({lemma})"
    return Test(rel, left[0], right[0]), proof


@dataclass(frozen=True)
class Flags:
    word: int
    width: int
    machine: str
    logical: str | None      # result whose zero bit is tested
    left: tuple | None = None
    right: tuple | None = None
    roles: tuple | None = None
    negated: str | None = None   # turns an addition of a constant into a comparison
    chain: tuple | None = None   # condition, flags before it and fallback of a conditional comparison
    held: str | None = None      # proof that the state holds the flags of a conditional comparison


class Walk:
    """Symbolic execution of one recorded path. Collects tactics as it goes."""

    def __init__(self, program, path, search, start, origin, hit=None, *, body):
        self.p, self.path, self.search = program, path, search
        self.body = body
        self.regs = dict(start)
        self.facts = {r: (0, origin[r]) for r in start}
        self.lines = []
        self.writes = []         # (state name, equation, destination or None)
        self.names = ["t"]
        self.flags = None
        self.hit = hit           # the exit test, once it is known
        self.args = ""
        self.values = {}         # positional arguments of the path lemma
        self.counts, self.tests = [], []
        self.steps = {st.word: st for b in program.blocks for st in b.steps}

    def gap(self, i, why):
        raise Gap(i, self.p.rows[i].tag, "search loop", why, paths=(self.path,))

    @property
    def state(self):
        return self.names[-1]

    def fact(self, r):
        """Prove the value of a register now from the state that last wrote it."""
        at, name = self.facts[r]
        now = len(self.names) - 1
        if at == now:
            return name
        new = f"r{now}_{r}"
        rules = []
        for k in range(now, at, -1):
            eq, dest = self.writes[k-1]
            rules.append(eq)
            rules += [kept(d, r) for d in reversed(dest)]
        self.lines += [f"have {new} : {self.state}.g[{r}] = {self.regs[r].wide} := by",
                       f"  rw [{', '.join(rules)}]", f"  exact {name}"]
        self.facts[r] = (now, new)
        return new

    def push(self, i, eq, updates):
        """Enter the state after word i with the given register updates."""
        nxt, prev = f"v{i}", self.state
        self.lines += eq
        self.names.append(nxt)
        if self.flags and self.flags.chain:
            # The kernel must not compute conditional flags. Carry the proof of what the state holds.
            held = self.flags.held
            same = (f"(show {nxt}.fl = some ({prev}.fl.getD 0#4) from rfl).trans "
                    f"(congrArg some ({flag_value.read_back(held)}))" if self.steps[i].flags_in and
                    self.p.rows[i].flow == "next" else f"(show {nxt}.fl = {prev}.fl from rfl).trans {held}")
            self.lines.append(f"have held{i} : {nxt}.fl = some ({self.flags.machine}) := {same}")
            self.flags = replace(self.flags, held=f"held{i}")
        self.writes.append((f"eq{i}", [r for r, _ in updates]))
        for k, (r, v) in enumerate(updates):
            name = f"w{i}_{r}"
            later = [kept(d, r) for d, _ in reversed(updates[k+1:])]
            self.lines += [f"have {name} : {nxt}.g[{r}] = {v.wide} := by",
                           f"  rw [{', '.join([f'eq{i}', *later])}]",
                           "  exact Scalar.written _ (by decide) rfl _"]
            self.regs[r] = v
            self.facts[r] = (len(self.names) - 1, name)

    def enter(self, i):
        self.lines.append(f"let v{i} := path{self.p.paths.index(self.path)}.after{i} img t{self.args}")

    def need(self, i, r):
        if r not in self.regs or self.regs[r] is None:
            self.gap(i, f"X{r} holds no known value here")
        return self.regs[r]

    def run(self):
        edges = dict(self.path.edges)
        for i in self.path.words[:self.path.before_ret]:
            row = self.p.rows[i]
            if row.flow != "next":
                self.branch(i, row, edges[i])
            elif self.steps[i].access:
                self.load(i, row)
            else:
                self.compute(i, row)
        return self

    def unchanged(self, i):
        self.enter(i)
        self.push(i, [f"have eq{i} : v{i}.g = {self.state}.g := rfl"], [])

    # Memory

    def load(self, i, row):
        rn, size, rt, off, wb = access(row)
        if not row.tag.startswith("ld"):
            self.gap(i, "expected a load from a declared array")
        base = self.need(i, rn)
        fact = self.fact(rn)
        prev, eff = self.state, effective(row, self.state)
        kind = base.role[0] if base.role else None
        if off is None:
            rm, opt, scale = row.fields[-5:-2]
            ix = self.need(i, rm)
            shift = size.bit_length() - 1 if scale else 0
            if kind != "base" or not ix.role or ix.role[::2] != ("index", 0) or opt != 3:
                self.gap(i, "expected a declared array indexed by the visit number")
            arr = base.role[1]
            if shift != self.search.arrays[arr].width.bit_length() - 1:
                self.gap(i, "index is not scaled by the element width")
            other = self.fact(rm)
            root = f"(base{arr} s)"
            if row.tag in ("ldrbReg",):
                offset = (f"IsaWitness.Release.Export.KitL1.rd64G {rm} {prev}.g", f"(WordResult.read64 {prev}.g {rm} (by decide)).trans {other}")
                close = f"exact Exit.elem_plain {root} i"
            else:
                offset = (f"regOffsetG {rm} {opt} {shift} {prev}.g",
                          f"Exit.scaled (rm := {rm}) (k := {shift}) (by decide) (by decide) rfl {other}")
                close = f"exact Exit.elem_index {size} {shift} {root} i (by decide)"
            loc = [f"  have offset : {offset[0]} = _ := {offset[1]}", "  rw [offset]",
                   f"  change {prev}.g[{rn}] + _ = _", f"  rw [{fact}]", "  " + close]
        else:
            if kind != "cursor":
                self.gap(i, "the tool cannot show that this address is the current element of a declared array. "
                         "Check that the function reads only the declared arrays, and in each visit only the "
                         f"element of that visit. If that is right, {LIMIT}")
            _, arr, a = base.role
            width = self.search.arrays[arr].width
            if width * a + off:
                self.gap(i, f"reads element {(width*a + off) / width:+g} from the current one")
            if wb is not None:
                loc = [f"  change {prev}.g[{rn}] = _", f"  exact {fact}"]
            else:
                loc = [f"  change {prev}.g[{rn}] + BitVec.ofInt 64 ({off}) = _", f"  rw [{fact}]",
                       f"  exact Exit.elem_use {width} (base{arr} s) i {a} ({off}) (by decide)"]
        width = self.search.arrays[arr].width
        if size != width:
            self.gap(i, f"reads {size} bytes from {width}-byte elements")
        at = f"(Exit.elem {width} (base{arr} s) i)"
        item = "xy"[arr]
        self.lines += [f"have loc{i} : {eff} = {at} := by", *loc,
                       f"have span{i} : SpanAt {self.search.scope} {eff} {size} {size} := by",
                       f"  rw [loc{i}]; exact inside{arr}",
                       f"have perm{i} : ReadOK s {prev}.V {eff} {size} {item} := by",
                       f"  rw [loc{i}]; exact read{arr}"]
        self.args += f" {item}"
        self.values[f"d{i}"] = item
        self.enter(i)
        lemma = f"Transfer.loadX {item}" if size == 8 else f"IsaWitness.Release.Export.Entry.CallSafety.Transfer.loadW {item} (by decide)"
        if row.tag in SIGNED and (size == 4 or row.fields[0] == 0):
            value = Val(f"(BitVec.signExtend 64 {item})", selem=(item, 8*size, 64))
            lemma = f"Transfer.loadSX {item} (by decide)"
        elif row.tag in SIGNED:
            value = widened(f"(BitVec.signExtend 32 {item})", selem=(item, 8*size, 32))
            lemma = f"Transfer.loadSW {item} (by decide)"
        elif size == 8:
            value = Val(item, elem=(item, 64))
        elif size == 4:
            value = widened(item, elem=(item, 32))
        else:
            value = widened(f"(BitVec.setWidth 32 {item})", elem=(item, 8*size))
            lemma = f"({lemma}).trans (Exit.twice {item} (by decide))"
        put = f"{prev}.g.setIfInBounds {rt} "
        updates = [(rt, value)]
        eq = f"(congrArg (fun z => {put}z) ({lemma}))"
        rhs = put + value.wide
        if wb is not None:
            if wb != width or a:
                self.gap(i, f"advances by {wb} bytes, not by one element")
            moved = role("cursor", arr, 1, search=self.search)
            updates.append((rn, moved))
            step = (f"((congrArg (fun z => z + BitVec.ofNat 64 {wb}) {fact}).trans "
                    f"(Exit.elem_next {width} (base{arr} s) i))")
            eq = (f"congr (congrArg (fun z w => ({put}z).setIfInBounds {rn} w) ({lemma})) {step}")
            rhs = f"({rhs}).setIfInBounds {rn} {moved.wide}"
        self.push(i, [f"have eq{i} : v{i}.g = {rhs} :=", f"  {eq}"], updates)

    # Values

    def substitute(self, i, row, reduce, **kw):
        """Reduce an instruction on current values. Returns term, proof lines and rules."""
        prev = self.state
        sources = sorted(self.steps[i].reads)
        for r in sources:
            self.need(i, r)
        # Reduce over an arbitrary register file, so that no earlier step is unfolded.
        try:
            machine, lemma = reduce(i, row, "g", {r: f"g[{r}]" for r in sources}, sp="sp", **kw)
            expr, _ = reduce(i, row, "g", {r: self.regs[r].wide for r in sources}, sp="sp", **kw)
        except KeyError as missing:
            self.gap(i, f"unresolved operand {missing}")
        facts = [self.fact(r) for r in sources]
        rules = []
        for r in sources:
            v = self.regs[r]
            narrow = f"(BitVec.setWidth 32 {v.wide})"
            if narrow in expr:
                low, used = low32(v)
                if v.raw is not None and self.search.scalars[v.raw].bits == 32:
                    used = [f"← Exit.low32 {v.wide}"]
                elif v.raw is not None:
                    low, used = narrow, []
                expr = expr.replace(narrow, low)
                rules += [u for u in used if u not in rules]
        return machine, lemma, expr, facts, rules

    def equation(self, name, machine, lemma, facts, rules, extra=None, flags=None):
        prev = self.state
        bind, arg = (" (fl : BitVec 4)", f" {flags}") if flags else ("", "")
        out = [f"have {name} := (fun (g : Vector (BitVec 64) 31) (sp : BitVec 64){bind} =>",
               f"  show _ = {machine} from {lemma}) {prev}.g {prev}.sp{arg}"]
        out += [f"rw [{f}] at {name}" for f in dict.fromkeys(facts)]
        if rules:
            out.append(f"simp only [{', '.join(rules)}] at {name}")
        if extra:
            out.append(f"replace {name} := {name}.trans ({extra})")
        return out

    def move(self, i, row):
        """Address and count updates that keep a role. Returns the value and its proof."""
        t, f, s = row.tag, row.fields, self.search
        if not f[0]:
            return None
        if t in ("addImm", "subImm", "subsImm") and f[2] < 31 and not f[4]:
            v = self.regs.get(f[2])
            if v is None or not v.role:
                return None
            kind, arr, a = v.role
            if t == "addImm" and kind == "cursor" and f[3] == s.arrays[arr].width:
                return (role(kind, arr, a+1, search=s),
                        f"Exit.elem_next {f[3]} (base{arr} s) {index(a)}")
            if t == "addImm" and kind == "index" and f[3] == 1:
                return role(kind, None, a+1, search=s), f"Exit.index_next {index(a)}"
            if t == "subImm" and kind == "cursor" and a and f[3] == s.arrays[arr].width:
                return (role(kind, arr, a-1, search=s),
                        f"Exit.elem_prev {f[3]} (base{arr} s) {index(a-1)}")
            if t != "addImm" and kind == "remain" and f[3] == 1:
                return role(kind, None, a+1, search=s), "Exit.remain_next (by omega)"
        if t == "addShift" and f[1] == 0:
            _, _, rm, k, rn, _ = f
            left, right = self.regs.get(rn), self.regs.get(rm)
            swap = False
            if k == 0 and left and right and right.role and right.role[0] == "base":
                left, right, swap = right, left, True
            if not (left and right and left.role and right.role and left.role[0] == "base"):
                return None
            arr, (kind, _, a) = left.role[1], right.role
            if kind not in ("len", "index") or a or s.arrays[arr].width != 1 << k:
                return None
            moved = role("limit" if kind == "len" else "cursor", arr, 0, search=s)
            at = N if kind == "len" else "i"
            proof = (f"Exit.elem_index {1 << k} {k} (base{arr} s) {at} (by decide)" if k else
                     f"Exit.elem_plain (base{arr} s) {at}")
            return moved, f"(BitVec.add_comm _ _).trans ({proof})" if swap else proof
        return None

    def compute(self, i, row):
        t, f, prev = row.tag, row.fields, self.state
        if t == "nop":
            self.unchanged(i)
            return
        step = self.steps[i]
        flags = None
        if t in flag_value.CONDITIONAL:
            self.join(i, row)
            return
        if step.flags_out:
            flags = self.produce(i, row)
            self.flags = None
        if t in ("csel", "csinc", "csinv", "csneg"):
            self.choose(i, row)
            return
        if step.flags_in:
            self.gap(i, "unsupported use of carry or flags in the loop")
        dest = step.writes
        if not dest:
            self.enter(i)
            self.push(i, [f"have eq{i} : v{i}.g = {prev}.g :=",
                          "  Vector.setIfInBounds_eq_of_size_le (i := 31) (by decide)"], [])
            self.flags = flags
            return
        rd, = dest
        moved = self.move(i, row)
        machine, lemma, expr, facts, rules = self.substitute(i, row, scalar.operation)
        extra, value = None, None
        copy = t == "orr" and f[1] == 0 and f[3:5] == (0, 31) and f[2] < 31
        if moved:
            value, extra = moved
        elif copy and f[0]:
            value = self.regs[f[2]]
        elif copy:
            low, _ = low32(self.regs[f[2]])
            src = self.regs[f[2]]
            if src.const is not None:
                value = constant(src.const % 2**32)
                rules = [*rules, "BitVec.zero_or"]
                extra = f"show BitVec.setWidth 64 ({value.const}#32) = {value.wide} from rfl"
            else:
                if low not in expr:
                    low = f"(BitVec.setWidth 32 {src.wide})"
                value = widened(low, elem=src.elem, diff=src.diff)
                rules = [*rules, "BitVec.zero_or"]
        elif m := re.fullmatch(r"(\d+)#64", expr):
            value = constant(int(m[1]))
        elif mask := self.key_mask(i, row) or self.key_sign(i, row):
            value, extra = mask
        elif not f[0] and expr.startswith("BitVec.setWidth 64 (") and expr.endswith(")"):
            low = expr.removeprefix("BitVec.setWidth 64 ")
            value = widened(low, diff=self.difference(row, 32))
        else:
            value = Val(f"({expr})", diff=self.difference(row, 64) if f[0] else None)
        lines = self.equation(f"q{i}", machine, lemma, facts, rules, extra)
        self.lines += lines
        self.enter(i)
        self.push(i, [f"have eq{i} : v{i}.g = {prev}.g.setIfInBounds {rd} {value.wide} :=",
                      f"  congrArg (fun z => {prev}.g.setIfInBounds {rd} z) q{i}"], [(rd, value)])
        if step.flags_out:
            self.flags = flags

    def key_mask(self, i, row):
        """Selecting the declared low bits of a narrow scalar argument."""
        if row.tag != "andImm" or row.fields[0]:
            return None
        from .scalar_value import mask_value
        sf, n, r, s, rn, _ = row.fields
        v = self.regs.get(rn)
        if v is None or v.raw is None:
            return None
        bits = self.search.scalars[v.raw].bits
        if bits >= 32 or mask_value(sf, n, r, s) != 2**bits - 1:
            return None
        key = f"(key{v.raw} s)"
        proof = f"congrArg (BitVec.setWidth 64) (Exit.keyMask {v.wide} {bits} (by decide))"
        return widened(f"(BitVec.setWidth 32 {key})", elem=(key, bits)), proof

    def key_extended(self, row):
        """CMP Wn, Wm, SXTB or SXTH where Wm holds a narrow scalar argument of that width."""
        if row.tag != "subsExtend":
            return None
        sf, rm, option, shift, rn, rd = row.fields
        v = self.regs.get(rm)
        bits = {4: 8, 5: 16}.get(option)
        if sf or shift or rd != 31 or rn == 31 or not bits or v is None or v.raw is None:
            return None
        return (v.raw, bits) if self.search.scalars[v.raw].bits == bits else None

    def key_sign(self, i, row):
        """SXTB or SXTH of a narrow scalar argument: its declared low bits with the sign extended."""
        if row.tag != "sbfm" or row.fields[0]:
            return None
        _, _, r, s, rn, _ = row.fields
        v = self.regs.get(rn)
        if v is None or v.raw is None or r:
            return None
        bits = self.search.scalars[v.raw].bits
        if bits >= 32 or s + 1 != bits:
            return None
        key = f"(key{v.raw} s)"
        proof = f"Exit.keySign {v.wide} {bits} (by decide)"
        return widened(f"(BitVec.signExtend 32 {key})", selem=(key, bits, 32)), proof

    def operand(self, r, width):
        """Comparison operand as text, element, constant and difference."""
        if r == 31:
            return (f"0#{width}", None, 0, None, None)
        v = self.regs[r]
        if width == 64:
            elem = v.elem if v.elem and v.elem[1] == 64 else None
            if v.raw is not None and self.search.scalars[v.raw].bits == 64:
                elem = (v.wide, 64)
            diff = v.diff if v.diff and v.low is None else None
            return (v.wide, elem, v.const, diff, v.selem if v.selem and v.selem[2] == 64 else None)
        text, _ = low32(v)
        elem = v.elem
        if v.raw is not None:
            bits = self.search.scalars[v.raw].bits
            text = f"(key{v.raw} s)" if bits == 32 else f"(BitVec.setWidth 32 {v.wide})"
            elem = (text, 32) if bits == 32 else None
        const = None if v.const is None else v.const % 2**32
        return (text, elem, const, v.diff if v.low else None, v.selem if v.selem and v.selem[2] == 32 else None)

    def difference(self, row, width):
        t, f = row.tag, row.fields
        if t in ("subShift", "subsShift") and f[1] == f[3] == 0 and 31 not in (f[2], f[4]):
            return self.operand(f[4], width), self.operand(f[2], width)
        return None

    # Flags

    def produce(self, i, row):
        """Relate NZCV to the operands before the destination is written."""
        t, f = row.tag, row.fields
        width = 64 if f[0] else 32
        machine, lemma, expr, facts, rules = self.substitute(i, row, flag_value.nzcv, flags=None)
        ext = self.key_extended(row)
        if ext:
            rules = [*rules, f"Exit.keyExt _ {ext[1]} (by decide)"]
        term = self.machine(machine, lemma)
        self.lines += self.equation(f"z{i}", machine, lemma, facts, rules)
        if t in ("andsImm", "andsShift"):
            value = expr.removeprefix("FlagValue.logical ")
            return Flags(i, width, term, value)
        if ext:
            key = f"(key{ext[0]} s)"
            b = (f"(BitVec.signExtend 32 {key})", None, None, None, (key, ext[1], 32))
            return Flags(i, width, term, None, self.operand(f[4], 32), b, None)
        if t == "addsImm" and f[1] == 31 and f[2] < 31 and f[3]:
            return self.compared(i, width, term, f[2], None, f[3] << (12 * f[4]), add=True)
        if t not in ("subsImm", "subsShift") or t == "subsShift" and (f[1] or f[3]):
            return Flags(i, width, term, None)
        left = f[2] if t == "subsImm" else f[4]
        right = None if t == "subsImm" else f[2]
        return self.compared(i, width, term, left, right, f[3] << (12 * f[4]) if right is None else None)

    def machine(self, machine, lemma):
        """The flags as the instruction computes them, over the current state."""
        term = lemma[len("(show "):lemma.index(f" = {machine} by ")]
        return re.sub(r"\bg\b", f"{self.state}.g", re.sub(r"\bsp\b", f"{self.state}.sp", term))

    def join(self, i, row):
        """A conditional comparison: compare if the condition holds, else install constant flags."""
        t, (sf, rhs, cond, rn, fallback) = row.tag, row.fields
        before, prev, width = self.flags, self.state, 64 if sf else 32
        if before is None:
            self.gap(i, "no comparison reaches this use of the flags")
        if cond > 13:
            self.gap(i, "conditional comparison under condition AL")
        if before.held is None:
            held = f"held{before.word}_{i}"
            self.lines.append(f"have {held} : {prev}.fl = some ({before.machine}) := rfl")
            before = replace(before, held=held)
        machine, lemma, _, facts, rules = self.substitute(i, row, flag_value.nzcv, flags="fl")
        now = f"({prev}.fl.getD 0#4)"
        term = re.sub(r"\bfl\b", lambda _: now, self.machine(machine, lemma))
        self.lines += self.equation(f"z{i}", machine, lemma, facts, rules, flags=now)
        right, c = (rhs, None) if t == "ccmpReg" else (None, rhs)
        if t == "ccmnImm" and not c:
            self.gap(i, "unsupported comparison form")
        flags = self.compared(i, width, term, rn, right, c, add=t == "ccmnImm")
        self.enter(i)
        self.flags = None
        self.push(i, [f"have eq{i} : v{i}.g = {prev}.g := rfl"], [])
        self.lines.append(f"have held{i} : v{i}.fl = some ({term}) := rfl")
        self.flags = replace(flags, chain=(cond, before, fallback), held=f"held{i}")

    def compared(self, i, width, term, left, right, c, add=False):
        """Flags of a comparison of X[left] with X[right], or with the constant c if right is None."""
        negated = None
        if add:
            minus = -c % 2**width
            negated = (f"CompareValue.negate {'(.inr rfl)' if width == 64 else '(.inl rfl)'} "
                       f"{self.operand(left, width)[0]} {c}#{width} {minus}#{width} (by decide)")
            c = minus
        roles = None
        a = self.operand(left, width)
        if right is None:
            b = (f"{c}#{width}", None, c, None)
        else:
            b = self.operand(right, width)
        if width == 64 and not add:
            va = self.regs.get(left)
            vb = constant(b[2]) if right is None else (constant(0) if right == 31 else self.regs[right])
            roles = (va, vb)
        return Flags(i, width, term, None, a, b, roles, negated)

    def natural(self, v):
        """The numeric meaning of a count or address, for omega."""
        if v.const is not None:
            return f"{v.const}", "rfl", lambda i, n: v.const
        if not v.role:
            return None
        kind, arr, a = v.role
        at = index(a)
        if arr is not None:
            w = self.search.arrays[arr].width
            base = f"(base{arr} s).toNat"
            if kind == "base":
                return f"{base} + {w} * 0", "rfl", lambda i, n: ("p", arr, 0)
            if kind == "limit":
                return (f"{base} + {w} * {N}", f"Exit.elem_toNat inp.low{arr} (Nat.le_refl _)",
                        lambda i, n: ("p", arr, n))
            return (f"{base} + {w} * {at}", f"Exit.elem_toNat inp.low{arr} (by omega)",
                    lambda i, n: ("p", arr, i+a))
        if kind == "len":
            return N, "Exit.index_toNat inp.bounded (Nat.le_refl _)", lambda i, n: n
        if kind == "remain":
            return f"{N} - {at}", "Exit.index_toNat inp.bounded (by omega)", lambda i, n: n-i-a
        return at, "Exit.index_toNat inp.bounded (by omega)", lambda i, n: i+a

    def count(self, i, cond, left, right):
        """Decide a comparison of counts or cursors under the bounds of this path."""
        if cond not in _CONDITIONS or cond > 9 or not left or not right:
            return None
        a, b = self.natural(left), self.natural(right)
        if a is None or b is None or left.const is not None and right.const is not None:
            return None
        rule, rel, swap = _CONDITIONS[cond]

        def answer(k, n):
            x, y = a[2](k, n), b[2](k, n)
            if isinstance(x, tuple) != isinstance(y, tuple) or (
                    isinstance(x, tuple) and x[1] != y[1]):
                self.gap(i, "comparison of an address with something else than its own limit")
            if swap:
                x, y = y, x
            return {"eq": x == y, "ne": x != y, "le": x <= y, "lt": x < y}[rel]

        def prove(truth):
            pair = [(left.wide, a), (right.wide, b)]
            l, r = reversed(pair) if swap else pair
            lemma = {"eq": "natEq", "ne": "natNe", "le": "natLe", "lt": "natLt"}[rel]
            rules = [f"Exit.{lemma} {l[0]} {r[0]}"]
            for term, (value, proof, _) in dict([l, r]).items():
                rules.append(f"show ({term}).toNat = {value} from {proof}")
            answer = truth != (rel == "ne")
            decide = f"decide_eq_{str(answer).lower()} (by omega)"
            if rel == "ne":
                decide = f"congrArg not ({decide})"
            return ["  rw [" + ",\n    ".join(rules) + "]", f"  exact {decide}"]
        return answer, prove

    def condition(self, i, cond, fl=None):
        """Classify the flags reaching word i as a count or a data test."""
        fl = fl or self.flags
        if fl is None:
            self.gap(i, "no comparison reaches this use of the flags")
        if fl is self.flags and fl.negated and not fl.chain:
            self.gap(i, "unsupported comparison form")
        kind, found, proof = self.relation(i, cond, fl)
        if fl.chain:
            found, proof = self.both(i, cond, fl, kind, found, proof)
        return kind, found, f"(congrArg (condHolds {cond}#4) z{fl.word}).trans ({proof})"

    def both(self, i, cond, fl, kind, second, proof):
        """Join the test of a conditional comparison with the condition it stands under."""
        under, before, fallback = fl.chain
        other, first, given = self.condition(i, under, before)
        if "count" in (kind, other):
            self.gap(i, "one conditional comparison joins the count with a data test")
        given = f"(congrArg (condHolds {under}#4) ({flag_value.read_back(before.held)})).trans ({given})"
        rest = holds(cond, fallback)
        if rest:
            given, first = f"({given}).trans {first.opposite()}", first.negate()
        return (Joined("||" if rest else "&&", first, second),
                f"joined{'Or' if rest else 'And'} ({given}) ({proof}) (by decide +kernel)")

    def relation(self, i, cond, fl):
        """The meaning of a condition right after one comparison, whatever condition it stands under."""
        if fl.logical:
            if cond not in (0, 1):
                self.gap(i, "only the zero test of a logical result is supported")
            test = Test("eq", fl.logical, f"0#{fl.width}")
            proof = f"FlagValue.logicalZero {fl.logical}"
            if cond:
                test, proof = test.negate(), f"congrArg not ({proof})"
            return "data", test, proof
        if fl.roles:
            found = self.count(i, cond, *fl.roles)
            if found:
                rule = _CONDITIONS[cond][0]
                return "count", found, f"(Exit.{rule}64 {fl.roles[0].wide} {fl.roles[1].wide}).trans ?_"
        if fl.left is None:
            self.gap(i, "unsupported comparison form")
        try:
            test, proof = compare(cond, fl.left, fl.right, fl.width)
        except ValueError as exc:
            self.gap(i, str(exc))
        if fl.negated:
            proof = f"(congrArg (condHolds {cond}#4) ({fl.negated})).trans ({proof})"
        return "data", test, proof

    def visits(self):
        """Sample visits (index, length) that satisfy everything this path has decided."""
        if not self.body:
            samples = [(0, 0), (0, 5)]
            return [z for z in samples if all(end == (z[1] == 0) for _, end, _ in self.counts)]
        # After reading an element the index is below the length.
        samples = [(k, 5) for k in range(5 if self.args else 6)]
        for _, end, ahead in self.counts:
            samples = [z for z in samples if (z[0] + ahead == 5 if end else z[0] + ahead < 5)]
        return samples

    def settle(self, i, truth, found):
        """Record whether this decision means the count is used up now or after this visit.

        The samples only choose which bound to claim. Lean proves it for every length.
        """
        answer = found[0]
        for ahead in (0, 1) if self.body else (0,):
            before = {answer(k, 5) for k in range(5 - ahead)} if self.body else {answer(0, 5)}
            end = answer(5 - ahead, 5) if self.body else answer(0, 0)
            if len(before) == 1 and end not in before:
                self.counts.append((i, truth == end, ahead))
                return
        self.gap(i, "the count comparison does not separate the last visit from the others")

    def branch(self, i, row, target):
        t, f, prev = row.tag, row.fields, self.state
        truth = target == row.targets[0]
        word = str(truth).lower()
        if t == "jump":
            self.enter(i)
            self.flags = None
            self.push(i, [f"have eq{i} : v{i}.g = {prev}.g := rfl"], [])
            return
        if t == "condBranch":
            cond = f[-1]
            kind, found, proof = self.condition(i, cond)
            goal = f"have guard{i} : ∃ fl, {prev}.fl = some fl ∧ condHolds {cond}#4 fl = {word} := by"
            head = f"  refine ⟨{self.flags.machine}, {self.flags.held or 'rfl'}, ?_⟩"
            if kind == "count":
                self.settle(i, truth, found)
                self.lines += [goal, head, f"  refine {proof}", *found[1](truth)]
            else:
                self.lines += [goal, head, *self.datum(i, found, proof, truth)]
        elif t in ("cbz", "cbnz"):
            sf, _, r = f
            v = self.need(i, r)
            fact = self.fact(r)
            negate = t == "cbnz"
            test = f"cbzIsZero {sf}#1 {r} {prev}.g"
            zero = truth != negate
            wrap = "congrArg not " if negate else ""
            goal = f"have guard{i} : {f'(!{test})' if negate else test} = {word} := by"
            self.lines += [goal, f"  have zero : {test} = {str(zero).lower()} := by"]
            found = self.count(i, 0, v, constant(0)) if sf else None
            width = 64 if sf else 32
            lines = [f"refine (Exit.zero{'X' if sf else 'W'} {prev}.g {r} (by decide)).trans ?_",
                     f"change ({prev}.g[{r}] == 0#64) = _" if sf else
                     f"change (BitVec.setWidth 32 {prev}.g[{r}] == 0#32) = _", f"rw [{fact}]"]
            if found:
                self.settle(i, zero, found)
                lines += [x[2:] for x in found[1](zero)]
            else:
                a = self.operand(r, width)
                _, rules = low32(v)
                if not sf:
                    if v.raw is not None:
                        rules = ([f"← Exit.low32 {v.wide}"]
                                 if self.search.scalars[v.raw].bits == 32 else [])
                    if rules:
                        lines.append(f"simp only [{', '.join(rules)}]")
                zero_op = (f"0#{width}", None, 0, None)
                rel, proof = compare(0, a, zero_op, width)
                # The shared comparison lemma starts from flags. Drop that first step.
                proof = f"(Exit.eq{width} {a[0]} 0#{width}).symm.trans ({proof})"
                lines += [x.strip() for x in self.datum(i, rel, proof, zero)]
            self.lines += ["    " + x for x in lines]
            self.lines.append(f"  exact {wrap}zero")
            self.flags = None
        elif t in ("tbz", "tbnz"):
            self.bit(i, row, truth)
        else:
            self.gap(i, "unsupported conditional branch in a search loop")
        self.enter(i)
        self.push(i, [f"have eq{i} : v{i}.g = {prev}.g := rfl"], [])

    def bit(self, i, row, truth):
        """Branch on one bit of a data value. The top bit of an element is its sign."""
        high, low, _, r = row.fields
        v, prev = self.need(i, r), self.state
        fact = self.fact(r)
        k = 32 * high + low
        width = 64 if high else 32
        text, elem, *rest = self.operand(r, width)
        selem = rest[2] if len(rest) > 2 else None
        _, rules = low32(v)
        if high:
            rules = []
        elif v.raw is not None:
            rules = [f"← Exit.low32 {v.wide}"] if elem else []
        proof, bits = "rfl", width
        if elem and k < elem[1] < width:
            proof, text, bits = f"Exit.bitWide (by decide) {elem[0]} {k}", *elem
        test = Test("bit", text, str(k))
        if k + 1 == bits:
            proof = f"({proof}).trans (Exit.bitSign {text} {k} rfl)"
            test = Test("slt", text, f"0#{bits}")
            if selem and selem[2] == bits:
                # The sign of an element widened with its sign is the sign of the element.
                proof = f"({proof}).trans (Exit.sltSigned (by decide) {selem[0]} 0#{selem[1]})"
                test = Test("slt", selem[0], f"0#{selem[1]}")
        negate = row.tag == "tbnz"
        machine = f"tbzIsZero {high} {low} {r} {prev}.g"
        seen = truth == negate  # the bit is set on this path
        shown = f"BitVec.setWidth 32 {prev}.g[{r}]" if not high else f"{prev}.g[{r}]"
        self.lines += [
            f"have guard{i} : {f'(!{machine})' if negate else machine} = {str(truth).lower()} := by",
            f"  have bit : ({shown}).getLsbD {k} = {str(seen).lower()} := by", f"    rw [{fact}]",
            *([f"    simp only [{', '.join(rules)}]"] if rules else []),
            *("  " + x for x in self.datum(i, test, proof, seen)),
            f"  have zero := (Exit.bit{'X' if high else 'W'} {prev}.g {low} {r} (by decide)).trans (congrArg not bit)",
            f"  exact {'congrArg not zero' if negate else 'zero'}"]
        self.flags = None

    def datum(self, i, test, proof, truth):
        """Use the hypothesis `datum` about the exit test for this branch."""
        self.tests.append((i, test, truth))
        if self.hit is None or test == self.hit:
            return [f"  exact ({proof}).trans datum"]
        return [f"  exact ({proof}).trans ({test.flip('datum')})"]

    def choose(self, i, row):
        """Select by a data test, or by a count comparison this path decides."""
        sf, rm, cond, rn, rd = row.fields
        prev = self.state
        inc, inv = flag_value.SELECT[row.tag]
        kind, found, proof = self.condition(i, cond)
        zero = constant(0)
        a, b = (zero if r == 31 else self.need(i, r) for r in (rn, rm))
        sources = sorted({r for r in (rn, rm) if r != 31})
        facts = [self.fact(r) for r in sources]
        flags = f"({prev}.fl.getD 0#4)"
        if self.flags.chain:
            proof = f"(congrArg (condHolds {cond}#4) ({flag_value.read_back(self.flags.held)})).trans ({proof})"
        machine, lemma = flag_value.operation(i, row, "g", {r: f"g[{r}]" for r in sources},
                                              flags=flags, sp="sp")
        self.lines += self.equation(f"q{i}", machine, lemma, facts, [])
        width = 64 if sf else 32
        rules = []
        texts = []
        for v in (a, b):
            if sf:
                texts.append(v.wide)
            else:
                low, used = low32(v)
                if v.raw is not None and self.search.scalars[v.raw].bits == 32:
                    used = [f"← Exit.low32 {v.wide}"]  # the low half is the whole declared argument
                elif v.raw is not None:
                    low, used = f"(BitVec.setWidth 32 {v.wide})", []
                texts.append(low)
                rules += used
        left, right = texts
        other = right
        if inv == "true":
            other = f"(~~~{other})"
        if inc == "true":
            other = f"({other} + 1#{width})"
        const = b.const
        if const is not None:
            const %= 2**width
            if inv == "true":
                const ^= 2**width - 1
            const = (const + (inc == "true")) % 2**width
            other = f"{const}#{width}"
        if kind == "count":
            # The machine test has one answer on this path. Which one follows from the bounds.
            truth = self.decided(i, found)
            self.lines += [f"have pick{i} : condHolds {cond}#4 {flags} = {str(truth).lower()} := by",
                           f"  refine {proof}", *found[1](truth)]
            plain = left if truth else other
            if truth and (sf or a.low is not None):
                value = a
            elif not truth and inc == inv == "false" and (sf or b.low is not None):
                value = b
            elif (c := a.const if truth else const) is not None:
                value = constant(c % 2**width)
            else:
                value = Val(plain) if sf else widened(plain)
        else:
            self.lines.append(f"have pick{i} : condHolds {cond}#4 {flags} = {found} := {proof}")
            plain = f"(if {found} then {left} else {other})"
            value = Val(plain) if sf else widened(plain)
        lemma = "pickX" if sf else "pickW"
        self.lines.append(f"replace q{i} := q{i}.trans (Exit.{lemma} {inc} {inv} {cond}#4 {flags} "
                          f"{a.wide} {b.wide} pick{i})")
        if rules:
            self.lines.append(f"simp only [{', '.join(dict.fromkeys(rules))}] at q{i}")
        self.enter(i)
        self.push(i, [f"have eq{i} : v{i}.g = {prev}.g.setIfInBounds {rd} {value.wide} :=",
                      f"  congrArg (fun z => {prev}.g.setIfInBounds {rd} z) q{i}"], [(rd, value)])

    def decided(self, i, found):
        answers = {found[0](k, n) for k, n in self.visits()}
        if len(answers) != 1:
            self.gap(i, "the count comparison is not decided on this path")
        return answers.pop()
