# SPDX-License-Identifier: Apache-2.0
"""Connect a composed straight-line execution to a scalar model and RET."""
from textwrap import indent

from .compose import Gap, compose
from . import bitfield_value, flag_value, scalar_value
from .terminal import emit_exit
from .typed_spec import exact_scalar, preserve_from, project


def operation(i, row, g, values, *, sp="s.regs.SP_EL0", pc=None, flags="flags"):
    """Return (substituted value, reduction lemma on the incoming register file).

    Values are Lean atoms indexed by register. The caller proves their binding
    to projections from g. Pass parenthesized terms for non-atomic arguments.
    """
    if pc is None:
        pc = f"(site img {i})"
    t, f = row.tag, row.fields
    if t in ("addImm", "subImm") and f[0] and f[2] < 31 and not f[4]:
        _, rd, rn, imm, _ = f
        op, lemma = ("+", "Transfer.addImm") if t == "addImm" else ("-", "Scalar.subX")
        return (f"{values[rn]} {op} {imm}#64",
                f"{lemma} {g} {pc} {sp} {rd} {rn} {imm} (by decide)")
    if t == "movz" and f[1:3] == (0, 0):
        rule = "Transfer.zeroX" if f[0] else "Scalar.zeroW"
        return "0#64", f"{rule} {g} {f[-1]}"
    if t == "orr" and f[1:5] == (0, 31, 0, 31):
        return "0#64", f"Scalar.zeroOrr {g} {f[0]} {f[-1]}"
    if t == "madd" and f[0] and max(f[1], f[3]) < 31:
        _, rm, ra, rn, rd = f
        product = f"{values[rn]} * {values[rm]}"
        if ra == 31:
            return product, f"Scalar.mulX {g} {rm} {rn} {rd} (by decide) (by decide)"
        return (f"{values[ra]} + {product}",
                f"Scalar.maddX {g} {rm} {ra} {rn} {rd} (by decide) (by decide) (by decide)")
    if t in ("madd", "msub", "smaddl", "umaddl", "umulh"):
        return scalar_value.multiply(row, g, values)
    if t in ("adr", "adrp"):
        return scalar_value.address(row, g, values, pc, sp)
    if t in ("addExtend", "subsExtend"):
        return scalar_value.extended(row, g, values, sp)
    if t in bitfield_value.TAGS:
        return bitfield_value.operation(i, row, g, values)
    if t in ("adc", "sbc", "adcs", "sbcs", "csel", "csinv", "csinc", "csneg"):
        return flag_value.operation(i, row, g, values, flags=flags, sp=sp, pc=pc)
    if t in ("movk", "movn", "movz"):
        return scalar_value.wide(i, row, g, values)
    if t in ("andImm", "andsImm", "orrImm", "eorImm"):
        return scalar_value.logical_immediate(row, g, values)
    if t in ("orr", "orn", "eorShift", "andShift", "andsShift", "bic"):
        if t == "orr" and f[:2] == (1, 0) and f[3:5] == (0, 31) and f[2] < 31:
            return values[f[2]], f"Transfer.copyX {g} {f[2]} {f[-1]} (by decide)"
        return scalar_value.logical_shift(row, g, values)
    if t in ("addImm", "subImm", "addsImm", "subsImm", "addShift",
             "subShift", "addsShift", "subsShift"):
        return scalar_value.arithmetic(row, g, values, pc, sp)
    raise Gap(i, t, "model", "missing register value reduction")


def _g(k):
    return f"(path0.after{k-1} img (initial s)).g" if k else "s.regs.gpr"


def _read(k, reg, last, inputs):
    """Follow one register to its reaching definition, skipping unrelated writes."""
    j = last.get(reg, -1)
    lines = [f"write{n}" for n in range(k-1, j-1, -1) if n >= 0]
    if not lines:
        return "rfl"
    if k > j + 1:
        lines.append("Vector.getElem_setIfInBounds_ne")
    lines.append("Vector.getElem_setIfInBounds_self" if j >= 0 else inputs[reg])
    rules = ", ".join(lines)
    return f"by simp (disch := decide +kernel) only [{rules}]"


def _reduce(program, interface):
    steps = [step for block in program.blocks for step in block.steps]
    inputs = interface.scalar_inputs
    values, last = dict(inputs), {}
    model, proof = [], []
    for step in steps[:-1]:
        i, row = step.word, program.rows[step.word]
        if step.access or step.flags_in or len(step.writes) != 1:
            raise Gap(i, step.tag, "model", "expected a single register result")
        if row.tag in ("adr", "adrp") or (
                row.tag in ("addImm", "subImm", "addsImm", "subsImm") and row.fields[2] == 31
                or row.tag in ("addExtend", "subsExtend") and row.fields[4] == 31):
            raise Gap(i, step.tag, "model", "address depends on an undeclared PC or SP")
        missing = step.reads - values.keys()
        if missing:
            raise Gap(i, step.tag, "model", f"undeclared operands {sorted(missing)}")
        rd, = step.writes
        expr, lemma = operation(i, row, _g(i), values)
        model.append(f"let v{i} : BitVec 64 := {expr}")
        proof.append(model[-1])
        for reg in sorted(step.reads):
            proof.append(f"have arg{i}_{reg} : {_g(i)}[{reg}] = {values[reg]} := "
                         f"{_read(i, reg, last, inputs)}")
        proof.append(f"have write{i} : {_g(i+1)} = {_g(i)}.setIfInBounds {rd} v{i} := by")
        proof.append(f"  have h := {lemma}")
        raw, _ = operation(i, row, _g(i), {r: f"{_g(i)}[{r}]" for r in step.reads})
        proof.append(f"  change _ = {raw} at h")
        for reg in sorted(step.reads):
            proof.append(f"  rw [arg{i}_{reg}] at h")
        proof.append(f"  exact congrArg (fun z => {_g(i)}.setIfInBounds {rd} z) h")
        values[rd], last[rd] = f"v{i}", i
    result = interface.result
    if result not in values:
        raise Gap(len(steps)-1, "ret", "model", "undeclared result register")
    # Only the model can omit dead writes. Every step remains in the proof.
    needed = {result}
    live = []
    for step, binding in reversed(list(zip(steps[:-1], model))):
        if needed & step.writes:
            live.append(binding)
            needed.difference_update(step.writes)
            needed.update(step.reads)
    model = [*reversed(live), values[result]]
    proof.append(f"have answer : {_g(len(steps)-1)}[{result}] = {values[result]} := "
                 f"{_read(len(steps)-1, result, last, inputs)}")
    return model, proof, needed


def emit(rows, interface, program):
    """Emit after the driver has rendered the single path and typed specification."""
    rows = tuple(rows)
    if not rows or interface.length is not None or any(r.flow != "next" for r in rows[:-1]):
        raise ValueError("expected a straight-line scalar interface")
    inputs = interface.scalar_inputs
    if program != compose(rows, inputs=inputs):
        raise ValueError("stale program or mismatched scalar inputs")
    if len(program.paths) != 1 or program.paths[0].words != tuple(range(len(rows))):
        raise ValueError("expected a complete path from entry through return")
    preserve_from(rows)
    model, proof, needed = _reduce(program, interface)
    # Binder order is part of the ABI, including arguments dead in the pure result.
    args = " ".join(inputs[reg] for reg in interface.inputs)
    binders = " ".join(inputs[reg] if reg in needed else "_" + inputs[reg]
                       for reg in interface.inputs)
    function_type = interface.scalar_type
    model_args = interface.model_args(inputs.values())
    bits = interface.result_bits
    actual = project(f"scalarValue {args}", bits)
    answer = "answer" if bits == 64 else "(congrArg (fun z : BitVec 64 => z.extractLsb' 0 32) answer)"
    initial = [f"let {inputs[reg]} := s.regs.gpr[{reg}]" for reg in interface.inputs]
    n = len(rows) - 1
    out = "path0.out img (initial s)"
    rules = ", ".join([f"write{i}" for i in reversed(range(n))] +
                      ["Vector.getElem_setIfInBounds_ne"])
    proof.append(f"have same : Same s ({out}).g := by")
    proof.append("  intro j hj hi")
    proof.append(f"  change {_g(n)}[j] = s.regs.gpr[j]")
    proof.append(f"  simp (disch := omega) only [{rules}]" if n else "  rfl")
    returned = project(f"({out}).g[{interface.result}]", bits)
    proof.append(f"have val : {returned} = f {model_args} := {answer}.trans (value {args})")
    proof.append(f"have finish : ∀ dst, atSnap s ({out}) dst → Done s (f {model_args}) dst := by")
    proof.append("  intro dst h")
    if exact_scalar(rows, interface):
        r = interface.result
        proof.extend([
            "  refine ⟨h.1, h.2.1.trans ?_, h.2.2.1, trivial, h.2.2.2.2⟩",
            f"  change {_g(n)} = s.regs.gpr.setIfInBounds {r} (f {model_args})",
            "  apply Vector.ext",
            "  intro j hj",
            f"  by_cases e : j = {r}",
            "  · subst j",
            "    rw [Vector.getElem_setIfInBounds_self]",
            "    exact val",
            f"  · simp (disch := omega) only [{rules}]"])
    else:
        proof.append("  exact ⟨_, ⟨h.1,h.2.1,h.2.2.1,trivial,h.2.2.2.2⟩,same,val⟩")
    proof.append(emit_exit(rows, n, out=out, run="pathRun", cursor="cursor", snap="snap",
                           log="log", saved="same 30 (by decide) (by decide)",
                           post="finish", cost="by rfl"))
    return f"""def scalarValue ({binders} : BitVec 64) : BitVec 64 :=
{indent(chr(10).join(model), '  ')}

theorem prove (img : Image) (shape : {interface.shape}) (f : {function_type})
    (fit : shape = abi) (value : ∀ {args}, {actual} = f {model_args}) :
    Spec img shape f := by
  refine ⟨fit, ?_⟩
  intro plan E s l good det start low lr
  obtain ⟨u,pathRun,cursor,snap,log⟩ :=
    path0.body l good det s (fun _ => False) (initial s) s start (startSnap s)
{indent(chr(10).join(initial + proof), '  ')}
"""
