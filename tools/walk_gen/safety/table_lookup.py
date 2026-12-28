# SPDX-License-Identifier: Apache-2.0
"""Connect straight-line scalar operations and bounded table reads to a recorded path."""
from dataclasses import dataclass, replace
from textwrap import indent

from ..encodings import require
from . import loop_memory, scalar, scalar_value, table_spec
from .compose import Gap, address_reason, compose
from .scalar_flow import budget
from .table_spec import TABLE
from .terminal import emit_exit
from .typed_spec import preserve_from, project


@dataclass(frozen=True)
class Bound:
    """A strict upper bound with a Lean proof for any sufficiently large extent."""
    limit: int
    proof: str


def _bound(row, values, bounds):
    t, f = row.tag, row.fields
    if t == "orr" and f[:2] == (1, 0) and f[3:5] == (0, 31):
        return bounds.get(f[2])
    if t not in ("andImm", "andsImm", "ubfm"):
        return None
    sf, n, r, s, rn, _ = f
    bits = 64 if sf else 32
    x = values[rn] if rn != 31 else "0#64"
    if not sf:
        x = f"(BitVec.setWidth 32 {x})"
    if t == "ubfm":
        # Non-wrapping extractions select the low s-r+1 bits of the rotation.
        # A field reaching the top bit is printed as a right shift instead.
        if r > s or s == bits - 1:
            return None
        x = f"(BitVec.rotateRight {x} {r})"
        mask = (1 << (s - r + 1)) - 1
    else:
        mask = scalar_value.mask_value(sf, n, r, s)
    proof = f"exact {TABLE}.mask_lt {x} {mask}#{bits} (by decide)"
    if not sf:
        proof = (f"change (BitVec.setWidth 64 ({x} &&& {mask}#32)).toNat < _; "
                 "rw [BitVec.toNat_setWidth_of_le (by decide : 32 ≤ 64)]; " + proof)
    return Bound(mask + 1, proof)


def _cover(tables, a):
    proof = "h"
    pos = tables.index(a)
    if pos < len(tables) - 1:
        proof = "Or.inl h"
    for _ in range(pos):
        proof = f"Or.inr ({proof})"
    return f"(fun _ h => {proof})"


def _access(i, row, table, values, bounds):
    """Return an element index, proof against the fixed extent, and address conversion."""
    rn, size, rt, off, wb = loop_memory.access(row)
    def reject(reason):
        raise Gap(i, row.tag, "table", reason)

    if table is None or wb is not None or rt == 31 or row.tag in loop_memory.SIGNED:
        reject("expected an unsigned load from an unchanged table base")
    if size != table.size:
        reject(f"load width {size * 8} disagrees with declared {table.bits}-bit elements")
    if off is not None:
        if off < 0 or off % size or off // size >= table.extent:
            reject("constant address outside declared elements")
        return str(off // size), "decide", "rfl"
    rm, opt, shift = loop_memory._index(row)
    if rm not in values:
        reject(f"the index into the table comes from x{rm}, and x{rm} does not hold a number here. "
               "It can hold, for example, the address of the table")
    if opt not in (2, 3, 6):
        reject("this form of the index into the table (SXTX) is not supported")
    if 1 << shift != size:
        reject(f"one step of the index moves the address by {1 << shift}, and an element of the table has {size} bytes. This is not supported yet")
    if opt == 6 and table.extent > 2**31:
        reject(f"the table has more than {2**31} elements. An index of type int cannot reach all of them")
    x = values[rm]
    bound = bounds.get(rm)
    if opt == 2 and 2**32 <= table.extent:
        proof = f"exact {TABLE}.width_lt (BitVec.setWidth 32 {x}) (by decide)"
    elif bound is None or bound.limit > table.extent:
        reject(f"index x{rm} has no proved bound within {table.extent} elements")
    else:
        proof = bound.proof
        if opt == 2:
            proof = f"apply {TABLE}.uxtw_lt; " + proof
    index = f"(BitVec.setWidth 32 {x}).toNat" if opt == 2 else f"{x}.toNat"
    method = "uxtw_addr" if opt == 2 else "uxtx_addr"
    rule = f"{TABLE}.{method} ptr{rn} {x} {shift} (by decide)"
    if opt == 6:        # SXTW: the proved bound is below 2^31, so the sign bit is clear.
        rule = f"{TABLE}.sxtw_addr ptr{rn} {x} {shift} (by decide) (Nat.lt_of_lt_of_le hi{i} (by rw [len{rn}]; decide))"
    if row.tag == "ldrbReg" and opt == 3 and not row.fields[-3]:
        rule = f"({TABLE}.shift_addr ptr{rn} {x} 0)"
        rule = f"by simpa only [BitVec.shiftLeft_zero] using {rule}"
    return index, proof, rule


def plan(fn, abi):
    rows = fn.rows
    require(rows and all(r.flow == "next" for r in rows[:-1]) and rows[-1].tag == "ret"
            and rows[-1].fields == (30,), "fixed tables need a straight-line body ending in RET X30")
    preserve_from(rows)
    program = compose(rows, inputs={a.reg: a.name for a in abi.arguments})
    # A second form using the same pointer can still require natural alignment.
    reads = [s for block in program.blocks for s in block.steps if s.access]
    bases = {a.reg for a in abi.tables if a.size == 8}
    bases -= {s.access[0] for s in reads if s.tag != "ldrU" or s.access[1] != 8}
    return replace(program, byte_aligned_loads=frozenset(s.word for s in reads if s.access[0] in bases))


def byte_bases(program):
    return {loop_memory.access(program.rows[i])[0] for i in program.byte_aligned_loads}


def _register(i, row, rd, g, reads, values):
    expr, _ = scalar.operation(i, row, g, values)
    raw, lemma = scalar.operation(i, row, g, {r: f"{g}[{r}]" for r in reads})
    lines = [f"  have h := {lemma}", f"  change _ = {raw} at h"]
    lines.extend(f"  rw [arg{i}_{r}] at h" for r in sorted(reads))
    lines.append(f"  exact congrArg (fun z => {g}.setIfInBounds {rd} z) h")
    return expr, "by\n" + "\n".join(lines)


def _load(i, row, a, index, bound, rule, abi, pre, model, proof, byte_aligned):
    r = a.reg
    d = f"d{i}"
    pos = f"idx{i}"
    bind = [f"let {pos} : Nat := {index}",
            f"have hi{i} : {pos} < {a.name}.length := by",
            f"  rw [len{r}]",
            f"  unfold {pos}",
            f"  {bound}",
            f"let {d} : BitVec {a.bits} := {a.name}[{pos}]'hi{i}"]
    model.extend(bind)
    proof.extend(bind)
    address = loop_memory.effective(row, pre)
    g = f"{pre}.g" if i else "s.regs.gpr"
    base = f"{g}[{r}]"
    proof.append(f"have address{i} : {address} = {TABLE}.addr ptr{r} {a.size} {pos} := by")
    if row.tag.endswith("Reg"):
        rm, opt, sh = loop_memory._index(row)
        offset = f"{g}[{rm}]"
        if row.tag != "ldrbReg" or opt != 3 or row.fields[-3]:
            offset = f"AddSubExtend.regValue (AddSubExtend.kind {opt}#3) {sh} {offset}"
        proof.extend([f"  change {base} + {offset} = _", f"  rw [arg{i}_{r}, arg{i}_{rm}]"])
    else:
        proof.extend([f"  change {base} + BitVec.ofInt 64 {a.size * int(index)} = _",
                      f"  rw [arg{i}_{r}]"])
    alignment = 1 if byte_aligned else a.size
    span = "byteSpan" if byte_aligned else "span"
    proof.extend([f"  exact {rule}",
                  f"have span{i} : SpanAt (dataScope s) {address} {a.size} {alignment} := by",
                  f"  rw [address{i}]",
                  f"  exact inp{r}.{span} hi{i} {_cover(abi.tables, a)}",
                  f"have perm{i} : ReadOK s (initial s).V {address} {a.size} {d} := by",
                  f"  rw [address{i}]",
                  f"  exact inp{r}.read {pos} hi{i}"])
    return (d, f"Transfer.loadX {d}") if a.bits == 64 else (
        f"BitVec.setWidth 64 {d}", f"IsaWitness.Release.Export.Entry.CallSafety.Transfer.loadW {d} (by decide)")


def reduction(fn, abi, program):
    require(program == plan(fn, abi), "stale table program")
    rows = program.rows
    n = len(rows) - 1
    steps = [step for b in program.blocks for step in b.steps]
    path, = program.paths
    tables = {a.reg: a for a in abi.tables}
    inputs = {r: f"ptr{r}" for r in tables}
    values = {a.reg: a.name for a in abi.scalars}
    inputs.update(values)
    last, bounds = {}, {}
    proof = [f"let {x} := s.regs.gpr[{r}]" for r, x in inputs.items()]
    proof.extend(f"have len{r} := inp{r}.len" for r in tables)
    model, data = [], []
    pre = "(initial s)"
    for i, step in enumerate(steps[:-1]):
        row = rows[i]
        g = f"{pre}.g" if i else "s.regs.gpr"
        if step.access and (not row.tag.startswith("ld") or step.rule != "loop_memory.step"):
            raise Gap(i, row.tag, "table", "expected a single read-only access")
        if (row.tag in ("adr", "adrp") or
                row.tag in ("addImm", "subImm", "addsImm", "subsImm") and row.fields[2] == 31 or
                row.tag in ("addExtend", "subExtend", "subsExtend") and row.fields[4] == 31):
            raise Gap(i, row.tag, "table", address_reason(row.tag))
        if len(step.writes) != 1 or step.flags_in:
            raise Gap(i, row.tag, "table", "expected a scalar result or single load")
        rd, = step.writes
        for r in sorted(step.reads):
            rhs = inputs[r] if r in tables else values[r]
            proof.append(f"have arg{i}_{r} : {g}[{r}] = {rhs} := {scalar._read(i, r, last, inputs)}")
        if step.access:
            rn = step.access[0]
            a = tables.get(rn)
            args = _access(i, row, a, values, bounds)
            expr, load = _load(i, row, a, *args, abi, pre, model, proof,
                               i in program.byte_aligned_loads)
            data.append(f"d{i}")
            equation = f"congrArg (fun z => {g}.setIfInBounds {rd} z) ({load})"
            bound = Bound(2**a.bits, f"exact {TABLE}.narrow_lt d{i} (by decide) (by decide)")
        else:
            if not step.reads <= values.keys() or 31 in step.reads:
                raise Gap(i, row.tag, "table", "cannot use a table pointer as a scalar")
            expr, equation = _register(i, row, rd, g, step.reads, values)
            bound = _bound(row, values, bounds)
        pre = f"(path0.after{i} img (initial s){''.join(' '+d for d in data)})"
        binding = f"let v{i} : BitVec 64 := {expr}"
        model.append(binding)
        proof.append(binding)
        proof.append(f"have write{i} : {pre}.g = {g}.setIfInBounds {rd} v{i} := {equation}")
        tables.pop(rd, None)
        values[rd], bounds[rd], last[rd] = f"v{i}", bound, i
    if not data or abi.result not in values:
        raise Gap(n, "ret", "table", "expected table read and a scalar result")
    result = abi.result
    model.append(project(values[result], abi.result_bits))
    names = " ".join(a.name for a in abi.arguments)
    lists = " ".join(a.name for a in abi.tables)
    grants = " ".join(f"inp{a.reg}" for a in abi.tables)
    lengths = " ".join(f"len{a.reg}" for a in abi.tables)
    params = " ".join([f"({a.name} : {a.type})" for a in abi.tables] +
                      [f"({a.name} : BitVec 64)" for a in abi.scalars] +
                      [f"(len{a.reg} : {a.name}.length = {a.extent})" for a in abi.tables])
    applied = "f " + " ".join([lists] + [project(a.name, a.bits) for a in abi.scalars])
    args = " ".join(program.arguments(path))
    out = f"path0.out img (initial s) {' '.join(data)}"
    rules = ", ".join([f"write{i}" for i in reversed(range(n))] + ["Vector.getElem_setIfInBounds_ne"])
    proof.extend(["obtain ⟨u,pathRun,cursor,snap,log⟩ :=",
                  f"  path0.body l good det s (dataScope s) (initial s) {args} s start (startSnap s)",
                  f"have same : Same s ({out}).g := by",
                  "  intro j hj hi",
                  f"  change {pre}.g[j] = s.regs.gpr[j]",
                  f"  simp (disch := omega) only [{rules}]",
                  f"have answer : {pre}.g[{result}] = {values[result]} := "
                  f"{scalar._read(n, result, last, inputs)}"])
    ans = "answer" if abi.result_bits == 64 else "(congrArg (fun z : BitVec 64 => z.extractLsb' 0 32) answer)"
    proof.extend([f"have val : {project(f'({out}).g[{result}]', abi.result_bits)} = {applied} :=",
                  f"  {ans}.trans (value {names} {lengths})",
                  f"have finish : ∀ dst, atSnap s ({out}) dst → Done s ({applied}) dst := by",
                  "  intro dst h",
                  "  exact ⟨_, ⟨h.1,h.2.1,h.2.2.1,trivial,h.2.2.2.2⟩,same,val⟩",
                  emit_exit(rows, n, out=out, run="pathRun", cursor="cursor", snap="snap", log="log",
                            saved="same 30 (by decide) (by decide)", post="finish", cost="by rfl")])
    spec = table_spec.emit(abi, len(rows), preserve_from(rows), byte_bases(program))
    return spec + f"""
def tableValue {params} : BitVec {abi.result_bits} :=
{indent(chr(10).join(model), "  ")}

{budget(len(rows))}theorem prove (img : Image) (shape : Certify.ValueShape) (f : {abi.domain})
    (fit : shape = abi)
    (value : ∀ {params}, tableValue {names} {lengths} = {applied}) :
    Spec img shape f := by
  refine ⟨fit, ?_⟩
  intro plan E s {lists} l good det start {grants} low lr
{indent(chr(10).join(proof), "  ")}
"""
