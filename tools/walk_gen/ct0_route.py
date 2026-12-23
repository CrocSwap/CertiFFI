# SPDX-License-Identifier: Apache-2.0
"""Checked CT0 schedules from a program's linked listings.

Infer the registers that must be public at each boundary, from uses as
addresses, control inputs, or public arguments to children. A proposed
recovery is never evidence of equality: the generated Lean interface asks
for equality at that visit.
"""
from dataclasses import dataclass

from .decoded import Listings
from .encodings import require, require_targets
from .render import EmitConfig, Span, module
from .program import Program, program

SAVED = frozenset(range(19, 31))
PAIR = {"stp", "stpPre", "stpPost", "ldp", "ldpPost"}
MEMORY = PAIR | {"ldur", "ldrU", "ldrbU", "ldrbPost", "ldrPost",
                 "strPost", "strbPost", "strU", "strbU"}
IMM = {"subsImm", "subImm", "addsImm", "addImm"}
ALU = set("umulh madd addsShift csinc adcs adc movz movk subsShift addShift "
          "csel subShift andShift andImm sbc sbfm sbcs movn rev ubfm csinv "
          "orn bic adrp eorShift eorImm lsrv extr orrImm bfm andsShift orr mrs".split())
NO_WRITE = {"condBranch", "cbz", "jump", "ret", "msr", "msrImm", "sb"}


def lean_name(symbol):
    return "".join(p.capitalize() for p in symbol.split("_"))


@dataclass(frozen=True)
class Listing:
    name: str
    rows: tuple
    children: dict


def listings(data):
    source = data if isinstance(data, Listings) else Listings(data)
    functions = {f["name"]: f for f in source.functions}
    require(len(functions) == len(source.functions), "duplicate symbol")
    result = {}
    for sym, f in functions.items():
        rows = source.decoded(f).rows
        require_targets(rows, sym)
        calls, offsets = {}, {}
        for k, r in enumerate(rows):
            if r.tag == "bl":
                rel = f["words"][k]["relocs"]
                require(len(rel) == 1 and rel[0]["type"] == "R_AARCH64_CALL26" and
                        rel[0]["target"] in functions and r.fields != (0,), "unlinked call")
                child = rel[0]["target"]
                require(offsets.setdefault(child, r.targets[0]) == r.targets[0],
                        "inconsistent linked child")
                calls[k] = child
        result[sym] = Listing(lean_name(sym), rows, calls)
    return result


def successors(r, count):
    if r.tag == "ret":
        require(r.fields == (30,), "unsupported return")
        return (count,)
    edges = r.targets[1:] if r.tag == "bl" else r.targets
    require(edges and all(0 <= x <= count for x in edges), "bad control edge")
    return edges


def written(r):
    tag, f = r.tag, r.fields
    if tag in MEMORY:
        if tag.startswith("st"):
            return set()
        return ({f[2], f[-1]} if tag in PAIR else {f[-1]}) - {31}
    if tag in IMM:
        return {f[1]} - {31}
    if tag in ALU:
        return {f[-1]} - {31}
    require(tag in NO_WRITE, "unsupported transfer " + tag)
    return set()


def before(r, after):
    """Backward transfer. Writeback cursor equality is preserved by decode."""
    tag, f = r.tag, r.fields
    dest = written(r)
    live = after - dest
    if tag in MEMORY:
        live |= {f[-2]}
    elif tag in ("ret", "cbz", "msr"):
        live |= {f[-1]}
    elif tag in IMM and (dest & after or (tag == "subsImm" and f[1] == f[2])):
        live |= {f[2]}
    elif dest & after:
        if tag in ("orr", "addShift", "subShift"):
            live |= {f[2], f[-2]}
        elif tag in ("andImm", "orrImm", "ubfm"):
            live |= {f[-2]}
        elif tag == "movk":
            live |= dest
    return live - {31}


@dataclass(frozen=True)
class Labels:
    public: list
    middle: list
    entry: list
    restore: list


def analyze(table, *, inputs=None):
    """Solve liveness to a fixed point, including all exits and back edges."""
    inputs = inputs or program()
    plans = {}
    active = set()

    def solve(sym):
        if sym in plans:
            return plans[sym]
        require(sym not in active, "recursive child")
        active.add(sym)
        fn = table[sym]
        count = len(fn.rows)
        children = {k: solve(child) for k, child in fn.children.items()}
        pub = [set() for _ in range(count)] + [{30}]
        if sym in inputs.result_x0:
            pub[count].add(0)
        edges = [successors(r, count) for r in fn.rows]

        def after(k):
            return set().union(*(pub[j] for j in edges[k]))

        changed = True
        while changed:
            changed = False
            for k in reversed(range(count)):
                if k in children:
                    need = children[k].public[0] | (after(k) & SAVED)
                else:
                    need = before(fn.rows[k], after(k))
                if not need <= pub[k]:
                    pub[k] |= need
                    changed = True

        mid, entry, restore = [], [], []
        for k, r in enumerate(fn.rows):
            if k in children:
                m = pub[k]
                target = children[k].public[0]
            else:
                m = pub[k] - written(r)
                if r.tag == "ret":
                    m = m - {8, 9, 10, 11}
                target = after(k)
            mid.append(m)
            entry.append(target)
            restore.append(target - m)
        plans[sym] = Labels(pub, mid, entry, restore)
        active.remove(sym)
        return plans[sym]

    for sym in table:
        solve(sym)
    return plans


def bits(regs):
    require(set(regs) <= set(range(31)), "bad register mask")
    return sum(1 << r for r in regs)


def mask_def(name, values):
    """Compressed run-length masks, indexed only by static position."""
    changes = []
    for i, regs in enumerate(values):
        if not changes or changes[-1][1] != regs:
            changes.append((i, regs))
    arg = "x" if len(changes) > 1 else "_"
    lines = [f"def {name} ({arg} : Nat) : Nat :="]
    for (_, m), (end, _) in zip(changes, changes[1:]):
        lines.append(f"  if x < {end} then {bits(m):#x} else")
    return "\n".join(lines + [f"  {bits(changes[-1][1]):#x}"])


# Loop counts are public domain parameters. All positions and displacements
# are recovered from the linked control graph, including skipped regions.
def immediate(rows, k, reg):
    """Resolve the nearest argument definition in the same straight-line tail."""
    for r in reversed(rows[:k]):
        require(r.flow == "next", "missing immediate before call")
        if reg in written(r):
            if r.tag == "movz":
                return r.fields[2] << (16*r.fields[1])
            return None
    raise ValueError("missing argument")


class Schedule:
    """The same control graph produces Lean paths and counts fixed child cycles."""

    def __init__(self, table, *, inputs=None):
        self.inputs = inputs or program()
        self.bounds = dict(self.inputs.fixed)
        self.table = table
        self.memo = {}

    def cycles(self, name, arg=0):
        key = (name, arg)
        if key not in self.memo:
            self.memo[key] = self.path(name, arg)
        return self.memo[key]

    def costs(self, name, arg=None, retry=False):
        fn = self.table[name]
        values = {}
        for k, child in fn.children.items():
            if child in self.inputs.counted:
                count = immediate(fn.rows, k, 2)
                require(count is not None, "unresolved square count")
                v = self.cycles(child, count)
            elif child == self.inputs.role("hmac"):
                count = immediate(fn.rows, k, 3)
                if count is not None:
                    v = self.cycles(child, count)
                else:
                    require(name == self.inputs.role("init"), "unresolved message length")
                    v = self.aux_choice(self.inputs.role("hmac"), arg, 129, 97)
            elif child == self.inputs.role("init"):
                v = self.aux_choice(self.inputs.role("init"), arg, True, False)
            elif child == self.inputs.role("next"):
                v = self.cycles(self.inputs.role("next"), retry)
            elif child == self.inputs.role("sign"):
                v = "inner" if arg is None else arg
            else:
                v = self.cycles(child)
            values[k] = v
        return values

    def aux_choice(self, name, arg, yes, no):
        if arg is None:
            return f"(if aux then {self.cycles(name, yes)} else {self.cycles(name, no)})"
        return self.cycles(name, yes if arg else no)

    def path(self, name, arg=None):
        """With no argument, emit Lean. Otherwise evaluate a fixed duration."""
        fn = self.table[name]
        rows = fn.rows
        end = len(rows)
        ret, = [i for i, r in enumerate(rows) if r.tag == "ret"]
        back = [(r.targets[0], k) for k, r in enumerate(rows)
                if r.flow == "branch" and r.targets[0] < k]
        forward = [(k, r.targets[0]) for k, r in enumerate(rows)
                   if r.flow == "branch" and r.targets[0] > k]
        jumps = [(k, r.targets[0]) for k, r in enumerate(rows) if r.flow == "jump"]
        numeric = arg is not None
        costs = self.costs(name, arg) if numeric else {}
        extra = (" aux" if name in (self.inputs.role("init"), self.inputs.role("sign"))
                 else " inner" if name == self.inputs.role("envelope") else "")

        def span(i, stop, dest=None, retry=False):
            require(i < stop <= end, f"bad segment {name} {i}..{stop}")
            if numeric:
                return stop-i + sum(costs.get(k, 0) for k in range(i, stop))
            cost = "retryCost" if retry else "cost"
            return f"(block c listing ({cost}{extra}) {i} {stop-1} {stop if dest is None else dest})"

        def seq(*items):
            if numeric:
                return sum(items)
            return "(" + " ⟫\n    ".join(items) + ")"

        def choice(expr, cond, yes, no):
            if numeric:
                return yes if cond else no
            return f"(if {expr} then {yes} else {no})"

        def repeat(body, n):
            return body * max(n, 0) if numeric else f"({body}.loop ({n}))"

        def loops(i, stop, counts, dest=None):
            parts = []
            found = [(h, k) for h, k in back if i <= h and k < stop]
            require(len(found) == len(counts), f"unexpected loops in {name} {i}..{stop}")
            for (h, k), count in zip(found, counts):
                require(i <= h, "overlapping loops")
                if i < h:
                    parts.append(span(i, h))
                n = count-1 if isinstance(count, int) else count + " - 1"
                parts.append(repeat(span(h, k+1, h), n))
                i = h
            parts.append(span(i, stop, dest))
            return seq(*parts)

        if not forward and not jumps:
            return loops(0, ret+1, self.bounds.get(name, ()), end)
        if name in self.inputs.counted:
            (guard, join), = forward
            return seq(choice("rounds = 0", arg == 0, span(0, guard+1, join),
                              loops(0, join, [arg if numeric else "rounds"])), span(join, end))
        if name in (self.inputs.role("init"), self.inputs.role("next")):
            (guard, join), = forward
            first = [32] if name == self.inputs.role("init") else []
            tail = [32] * (3 if name == self.inputs.role("init") else 1)
            return seq(choice("aux" if name == self.inputs.role("init") else "retry", arg,
                              loops(0, join, first + [32]), loops(0, guard+1, first, join)),
                       loops(join, end, tail))
        if name == self.inputs.role("hmac"):
            (short, small), (empty, zero), (fits, pad) = forward
            (long_end, join), (large_end, merge) = jumps
            require(pad == merge, "bad padding join")
            q = arg // 64 if numeric else "bytes.val / 64"
            r = arg % 64 if numeric else "bytes.val % 64"
            return seq(loops(0, short, [32]),
                       choice("bytes.val < 64", numeric and arg < 64,
                              seq(span(short, short+1, small), span(small, join)),
                              loops(short, long_end+1, [q], join)),
                       choice("bytes.val % 64 = 0", r == 0,
                              seq(span(join, empty+1, zero), span(zero, merge)),
                              seq(loops(join, fits, [r]),
                                  choice("bytes.val % 64 ≤ 55", numeric and r <= 55,
                                         span(fits, fits+1, merge), span(fits, large_end+1, merge)))),
                       loops(merge, end, [32, 32]))
        require(name == self.inputs.role("sign") and not numeric, "unsupported path " + name)
        (bad, fail), (ok, good) = forward
        (jump, join), = jumps
        (head, latch), _ = back
        failure = span(fail, jump+1, join)
        start = span(0, head)
        first = span(head, latch+1, head)
        further = span(head, latch+1, head, True)
        win = choice("attempt.val = 0", False, span(head, ok+1, good),
                     seq(first, repeat(further, "attempt.val - 1"), span(head, ok+1, good, True)))
        success = seq(start, win, loops(good, join, [65]))
        exhausted = seq(start, first, repeat(further, 254), span(head, fail, retry=True), failure)
        invalid = seq(span(0, bad+1, fail), failure)
        return f"""let body : Path c listing 0 {join} :=
    match exit with
    | .invalid => {invalid}
    | .success attempt => {success}
    | .exhausted => {exhausted}
  body ⟫ {span(join, end)}"""


def numbers(name, nums, extra=""):
    """Keep large tables flat so that checking a site has bounded recursion."""
    if len(set(nums)) == 1:
        return f"def {name} {extra}(_ : Nat) : Nat := {nums[0]}"
    chunks = [", ".join(str(v) for v in nums[k:k+12]) for k in range(0, len(nums), 12)]
    values = ",\n    ".join(chunks)
    return f"def {name} {extra}(k : Nat) : Nat :=\n  (#[\n    {values}] : Array Nat)[k]?.getD 0"


def _parameters(inputs, sym):
    if sym in inputs.counted:
        return "(rounds : Nat)"
    for role, params in (("hmac", "(bytes : Fin (2 ^ 32))"),
                         ("init", "(aux : Bool)"), ("next", "(retry : Bool)"),
                         ("sign", "(aux : Bool) (exit : CT0Loops.SignExit)"),
                         ("envelope", "(inner : Nat)")):
        if sym == inputs.role(role):
            return params
    return ""


def render_route(table, plans, sched, sym):
    inputs = sched.inputs
    kernel, gen = inputs.card, inputs.gen
    fn, labels = table[sym], plans[sym]
    n, name = len(fn.rows), fn.name
    imports = [kernel + ".CT0PlanPayload", kernel + ".SharedPlacement",
                gen + "." + name + "CT1", gen + "." + name + "Decode"]
    imports += [gen + "." + table[ch].name for ch in sorted(set(fn.children.values()))]
    if sym == inputs.role("sign"):
        imports.append(kernel + ".CT0Loops")
    params = _parameters(inputs, sym)
    args = " ".join(part.split()[0] for part in params.split("(")[1:] if ":" in part)
    schedule = f"(path c {args})" if args else "(path c)"
    declarations = []
    for key, sets in (("pubAt", labels.public), ("during", labels.middle),
                      ("restore", labels.restore),
                      ("childMask", [labels.entry[k] if k in fn.children else set() for k in range(n)])):
        decl = mask_def(key, sets)
        if decl.count("if ") > 12:
            decl = numbers(key, [hex(bits(m)) for m in sets])
        declarations.append(decl)
    if fn.children:
        callees = sorted(set(fn.children.values()))
        ids = {ch: j for j, ch in enumerate(callees)}
        if len(callees) == 1:
            declarations.append(f"def callee (_ : Nat) : Text := {table[callees[0]].name}.listing")
        else:
            declarations.append(numbers("childId", [ids.get(fn.children.get(k), 0) for k in range(n)]))
            choices = [f"  | {j} => {table[ch].name}.listing" for ch, j in ids.items()]
            choices[-1] = f"  | _ => {table[callees[-1]].name}.listing"
            # Match a variable, so Lean can derive equations without first
            # reducing the entire childId table at a symbolic program counter.
            declarations.append("def calleeById : Nat → Text\n" + "\n".join(choices))
            declarations.append("def callee (k : Nat) : Text := calleeById (childId k)")
    else:
        declarations.append("def callee (_ : Nat) : Text := listing")
    for retry in ([False, True] if sym == inputs.role("sign") else [False]):
        cs = sched.costs(sym, retry=retry)
        extra = ("(aux : Bool) " if sym in (inputs.role("sign"), inputs.role("init"))
                 else "(inner : Nat) " if sym == inputs.role("envelope") else "")
        declarations.append(numbers("retryCost" if retry else "cost",
                                    [cs.get(k, 0) for k in range(n)], extra))
    body = f"""open {kernel}
open CT0Plan CT0LabelPlan CT0Route IsaWitness.Std
open {gen}.{name}
local infixr:60 " ⟫ " => Path.seq

{(chr(10)*2).join(declarations)}

def labels : Labels := ⟨pubAt,during,restore,childMask,callee⟩

theorem valid : labels.check listing = true := by decide +kernel
theorem pre : (List.range count).all
    (fun k => CT0Decode.precheck (mask (pubAt k)) (operands k)) = true := by decide +kernel
theorem decode : CT0Decode.checked 0 count (fun k => mask (during k)) operands = true := by
  decide +kernel

theorem checked : Static labels listing :=
  ⟨valid,pre,{name}Decode.span0_{n}_encoded,decode⟩

theorem placed : links Shared.base listing labels = true := by decide +kernel

def path (c : Context) {params} : Path c listing 0 count :=
  {sched.path(sym)}

variable (c : Context) {params}
"""
    cycles = f"{schedule}.cycles"
    if not params:
        cycles = str(sched.cycles(sym))
        proof = ("simp only [path,Path.seq,Path.loop,block]\n  decide +kernel"
                 if sym in sched.bounds else "rfl")
        body += f"""
theorem duration : {schedule}.cycles = {cycles} := by
  {proof}
"""
    body += f"""
def certified [IsaWitness.ModelIface.ModelFacts.Model.LocFrame.Alg.Facts]
    {{H : Nat → State → Prop}} (d : Inputs labels {schedule} H) :
    CT0Assembly.Certified c listing (labels.point H 0 0)
      (labels.point H {schedule}.cycles count) {cycles} :=
  CT0Assembly.ofTimed ct1_spec (timed checked d) {"(duration c)" if not params else "rfl"}
"""
    data_type = "Data" if fn.children else "Visits"
    evidence = "d" if fn.children else "(d.leaf (by decide +kernel))"
    apply = " ".join(["certified", "c"] + args.split())
    body += f"""
def atBase [IsaWitness.ModelIface.ModelFacts.Model.LocFrame.Alg.Facts]
    (hc : c.base = Shared.base) {{p : Payload}} (d : {data_type} labels {schedule} p) :=
  {apply} ({evidence}.inputs (linkedOfCheck placed hc))
"""
    return module(gen, name + "Route", imports, "\n".join(x.rstrip() for x in body.splitlines()))


def render_routes(data, *, inputs=None):
    from .ct0_decode import render_decode
    table = listings(data)
    inputs = inputs or program()
    cfg = EmitConfig(inputs.gen, inputs.gen)
    plans = analyze(table, inputs=inputs)
    schedule = Schedule(table, inputs=inputs)
    outputs = {}
    for sym, fn in table.items():
        n = len(fn.rows)
        span = Span(fn.name, sym, n*4, n, fn.name+"Text", sym, "")
        outputs[fn.name + "Decode"] = render_decode(cfg, span, fn.rows, inputs.card)
        outputs[fn.name + "Route"] = render_route(table, plans, schedule, sym)
    require(len(outputs) == 2*len(table), "duplicate module")
    return outputs


if __name__ == "__main__":
    import argparse
    import json
    from pathlib import Path
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--listings", required=True, type=Path, help="linked listings.json")
    cli.add_argument("--out-dir", required=True, type=Path)
    cli.add_argument("--program-inputs", type=Path)
    args = cli.parse_args()
    routes = render_routes(json.loads(args.listings.read_text(encoding="utf-8")),
                           inputs=Program.read(args.program_inputs) if args.program_inputs else None)
    args.out_dir.mkdir(parents=True, exist_ok=True)
    for stem, source in routes.items():
        (args.out_dir / (stem + ".lean")).write_text(source, encoding="utf-8")
