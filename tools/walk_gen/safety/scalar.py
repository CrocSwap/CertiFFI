# SPDX-License-Identifier: Apache-2.0
"""Connect a composed scalar execution to a scalar model and RET."""
import re
from textwrap import indent

from .compose import Gap, compose
from . import bitfield_value, compare_value, flag_value, scalar_value
from .scalar_frame import Slots, adjusts_sp, bounded, compose_inputs
from .terminal import emit_exit
from .typed_spec import BranchCost, exact_scalar, preserve_from, project


# Branches that may select one of two scalar paths.
BRANCHES = ("condBranch", "cbz", "cbnz")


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
    if t in ("addExtend", "addsExtend", "subsExtend"):
        return scalar_value.extended(row, g, values, sp)
    if t in bitfield_value.TAGS:
        return bitfield_value.operation(i, row, g, values)
    if t in ("adc", "sbc", "adcs", "sbcs", "csel", "csinv", "csinc", "csneg"):
        return flag_value.operation(i, row, g, values, flags=flags, sp=sp, pc=pc)
    if t in ("movk", "movn", "movz"):
        return scalar_value.wide(i, row, g, values)
    if t in ("andImm", "andsImm", "orrImm", "eorImm"):
        return scalar_value.logical_immediate(row, g, values)
    if t in ("orr", "orn", "eorShift", "andShift", "andsShift", "bicsShift", "bic"):
        if t == "orr" and f[:2] == (1, 0) and f[3:5] == (0, 31) and f[2] < 31:
            return values[f[2]], f"Transfer.copyX {g} {f[2]} {f[-1]} (by decide)"
        return scalar_value.logical_shift(row, g, values)
    if t in ("addImm", "subImm", "addsImm", "subsImm", "addShift",
             "subShift", "addsShift", "subsShift"):
        return scalar_value.arithmetic(row, g, values, pc, sp)
    raise Gap(i, t, "model", "missing register value reduction")


def _read(k, reg, last, inputs, *, pairs=False):
    """Follow one register to its reaching definition, skipping unrelated writes.

    With pairs, the reaching load may set another register after this one.
    """
    j = last.get(reg, -1)
    lines = [f"write{n}" for n in range(k-1, j-1, -1) if n >= 0]
    if not lines:
        return "rfl"
    if k > j + 1 or pairs:
        lines.append("Vector.getElem_setIfInBounds_ne")
    if j >= 0:
        lines.append("Vector.getElem_setIfInBounds_self")
    elif reg in inputs:
        lines.append(inputs[reg])
    rules = ", ".join(lines)
    return f"by simp (disch := decide +kernel) only [{rules}]"


def _names(expr):
    return set(re.findall(r"\b(?:v\d+|x\d*)\b", expr))


def _live(model, result):
    """Keep the bindings that the result mentions. Each name is bound once."""
    needed = _names(result)
    live = []
    for name, line, expr in reversed(model):
        if name in needed:
            live.append(line)
            needed |= _names(expr)
    return list(reversed(live)), needed


def _snap(index, words, k):
    return f"(path{index}.after{words[k-1]} img (initial s))"


def _reduce(program, interface, index, taken, frame=None, outputs=None):
    """Follow one path. `outputs` asks for other registers than the declared result."""
    words = program.paths[index].words
    lookup = {step.word: step for block in program.blocks for step in block.steps}
    steps = [lookup[word] for word in words]

    def _reg(k, reg):
        return _read(k, reg, last, inputs, pairs=frame is not None)

    def _at(k):
        return frame.snaps[k] if frame else _snap(index, words, k)

    def _g(k):
        return _at(k) + ".g" if k else "s.regs.gpr"

    def _flags(k):
        return f"({_at(k)}.fl.getD 0#4)"

    selector = None
    inputs = interface.scalar_inputs
    values, last = dict(inputs), {}
    producer = before = None
    model, proof = [], []
    if frame:
        frame.begin(index, words, values, _reg)
        proof.extend(frame.start())
    for i, step in enumerate(steps[:-1]):
        word, row = step.word, program.rows[step.word]
        if frame:
            lines, loaded = frame.step(i, word, row, step.access)
            proof.extend(lines)
            for reg, value in loaded:
                last[reg] = i
                if value is None:
                    # An entry value came back. It is not an operand of the model.
                    values.pop(reg, None)
                else:
                    values[reg] = value
            if step.access or adjusts_sp(row):
                if row.tag == "stpPre":
                    producer = before = None
                continue
        if row.tag == "condBranch":
            if producer is None:
                raise Gap(word, step.tag, "model", "missing incoming NZCV")
            cond = row.fields[-1]
            prop, test = before.condition(cond)
            prefix, needed = _live(model, prop)
            selector = prefix + [f"decide ({prop})"], needed
            fl = _at(i) + ".fl"
            guard = [
                f"have guard{word} : ∃ fl, {fl} = some fl ∧ condHolds {cond} fl = {taken} := by",
                f"  refine ⟨{_flags(i)}, rfl, ?_⟩",
                f"  have incoming : {_flags(i)} = f{producer} := flags{producer}",
                "  rw [incoming]",
                f"  have test : condHolds {cond}#4 f{producer} = decide ({prop}) := {test}",
                "  exact test.trans edge"]
        elif row.tag in ("cbz", "cbnz"):
            sf, reg = row.fields[0], row.fields[-1]
            if reg not in values:
                raise Gap(word, step.tag, "model", f"undeclared operands [{reg}]")
            prop = f"{scalar_value._read(values, reg, sf)} {'=' if row.tag == 'cbz' else '≠'} 0#{64 if sf else 32}"
            prefix, needed = _live(model, prop)
            selector = prefix + [f"decide ({prop})"], needed
            zero = f"cbzIsZero {sf}#1 {reg} {_g(i)}"
            guard = [
                f"have guard{word} : {zero if row.tag == 'cbz' else f'(!{zero})'} = {taken} := by",
                f"  have operand : {_g(i)}[{reg}] = {values[reg]} := {_reg(i, reg)}",
                f"  exact (CompareValue.{row.tag}{'X' if sf else 'W'} _ {reg} (by decide) operand).trans edge"]
            producer = before = None
        if row.tag in BRANCHES and frame:
            proof.extend(guard)
        elif row.tag in BRANCHES:
            proof.extend([
                *guard,
                "obtain ⟨u,pathRun,cursor,snap,log⟩ :=",
                f"  path{index}.body l good det s (fun _ => False) (initial s) guard{word} s start (startSnap s)"])
        if row.tag in ("nop", "jump", *BRANCHES):
            if row.tag == "jump":
                producer = before = None
            # Keep the visit in the path and leave reaching definitions intact.
            proof.append(f"have write{i} : {_g(i+1)} = {_g(i)} := rfl")
            continue
        if step.access or not (len(step.writes) == 1 or (not step.writes and step.flags_out)):
            raise Gap(word, step.tag, "model", "expected a register or NZCV result")
        if row.tag in ("adr", "adrp") or (
                row.tag in ("addImm", "subImm", "addsImm", "subsImm") and row.fields[2] == 31
                or row.tag in ("addExtend", "addsExtend", "subsExtend") and row.fields[4] == 31):
            raise Gap(word, step.tag, "model", "address depends on an undeclared PC or SP")
        operands = dict(values)
        missing = step.reads - values.keys()
        if missing:
            raise Gap(word, step.tag, "model", f"undeclared operands {sorted(missing)}")
        if step.flags_in and producer is None:
            raise Gap(word, step.tag, "model", "missing incoming NZCV")
        flags = f"f{producer}" if step.flags_in else None
        raw_flags = _flags(i) if step.flags_in else None
        raw_values = {r: f"{_g(i)}[{r}]" for r in step.reads}
        arguments = []
        for reg in sorted(step.reads):
            arguments.append(f"have arg{i}_{reg} : {_g(i)}[{reg}] = {values[reg]} := {_reg(i, reg)}")
        if step.flags_in:
            arguments.append(f"have incoming{i} : {raw_flags} = {flags} := flags{producer}")

        # State the condition on the compared values before reading the operands.
        reading = None
        if step.flags_in and step.writes:
            reading = compare_value.use(word, row, values, before)
            arguments.append(f"have test{i} : condHolds {reading.cond}#4 {flags} = "
                             f"decide ({reading.prop}) := {reading.proof}")

        # Both outputs read the same pre-state, even for ADCS writing a source.

        # Inside a frame the current SP is not the entry SP.
        here = {"sp": _at(i) + ".sp"} if frame else {}

        def output(reduce, dest, name, width, target):
            expr, _ = reduce(word, row, _g(i), values, flags=flags, **here)
            shown = reading.expr if reading and dest != "NZCV" else expr
            raw, lemma = reduce(word, row, _g(i), raw_values, flags=raw_flags, **here)
            line = f"let {name} : BitVec {width} := {shown}"
            proof.append(line)
            if dest != "NZCV":
                model.append((name, line, shown))
            proof.extend(arguments)
            arguments.clear()
            proof.append(f"have {target} := by")
            start = len(proof)
            if taken is not None:
                # Check instruction conversion independently of the full snapshot chain.
                abstract = {r: f"baseRegs[{r}]" for r in step.reads}
                sp = _at(i) + ".sp" if i else "s.regs.SP_EL0"
                rhs, rule = reduce(word, row, "baseRegs", abstract, flags="fl", sp=sp)
                bind = " (fl : BitVec 4)" if step.flags_in else ""
                arg = f" {raw_flags}" if step.flags_in else ""
                proof.extend([
                    f"  have stepEq := fun (baseRegs : Vector (BitVec 64) 31){bind} =>",
                    f"    (show _ = {rhs} from {rule})",
                    f"  have h := stepEq {_g(i)}{arg}"])
            else:
                proof.append(f"  have h := {lemma}")
                proof.append(f"  change _ = {raw} at h")
            for reg in sorted(step.reads):
                proof.append(f"  rw [arg{i}_{reg}] at h")
            if step.flags_in:
                term, _ = reduce(word, row, _g(i), values, flags="fl")
                proof.append(f"  have hv := h.trans (congrArg (fun fl => {term}) incoming{i})")
            value = "hv" if step.flags_in else "h"
            if shown != expr:
                proof.append(f"  have plain : _ = {shown} := hv.trans ({reading.rule.format(test=f'test{i}')})")
                value = "plain"
            if dest == "NZCV":
                proof.append(f"  exact {value}")
            else:
                proof.append(f"  exact congrArg (fun z => {_g(i)}.setIfInBounds {dest} z) {value}")

            if taken is not None:
                # Give the kernel a separate declaration for each conversion.
                if dest == "NZCV":
                    proof.insert(start, f"  change _ = {expr}")
                    start += 1
                proof[start:] = ["  as_aux_lemma =>", *["  " + line for line in proof[start:]]]

        if step.flags_out:
            output(flag_value.nzcv, "NZCV", f"f{i}", 4, f"flags{i} : {_flags(i+1)} = f{i}")
        if step.writes:
            rd, = step.writes
            output(operation, rd, f"v{i}", 64,
                   f"write{i} : {_g(i+1)} = {_g(i)}.setIfInBounds {rd} v{i}")
            values[rd], last[rd] = f"v{i}", i
        else:
            # A comparison writes the zero register. A conditional one writes no register.
            kept = ("rfl" if row.tag in ("ccmpImm", "ccmnImm", "ccmpReg") else
                    "Vector.setIfInBounds_eq_of_size_le (i := 31) (by decide)")
            proof.append(f"have write{i} : {_g(i+1)} = {_g(i)} := {kept}")
        if step.flags_out:
            producer, before = i, compare_value.producer(word, row, operands, before)
    if outputs is not None:
        for reg in outputs:
            if reg not in values:
                raise Gap(steps[-1].word, steps[-1].tag, "call", f"argument register x{reg} has no known value")
        live, needed = _live(model, " ".join(values[reg] for reg in outputs))
        proof.extend(f"have answer{reg} : {_g(len(steps)-1)}[{reg}] = {values[reg]} := "
                     f"{_reg(len(steps)-1, reg)}" for reg in outputs)
        return live, proof, needed, {reg: values[reg] for reg in outputs}
    result = interface.result
    if frame:
        proof.extend(frame.finish(program, len(steps)-1))
    if result not in values:
        raise Gap(len(steps)-1, "ret", "model", "undeclared result register")
    model, needed = _live(model, values[result])
    model.append(values[result])
    proof.append(f"have answer : {_g(len(steps)-1)}[{result}] = {values[result]} := "
                 f"{_reg(len(steps)-1, result)}")
    return model, proof, needed, selector


def _finish(rows, interface, program, index, proof, agreement, cost, frame=None):
    words = program.paths[index].words
    n = len(words) - 1
    out = f"path{index}.out img (initial s)" + (frame.loads if frame else "")
    g = (frame.snaps[n] if frame else _snap(index, words, n)) + ".g" if n else "s.regs.gpr"
    model_args = interface.model_args(interface.scalar_inputs.values())
    bits = interface.result_bits
    answer = "answer" if bits == 64 else "(congrArg (fun z : BitVec 64 => z.extractLsb' 0 32) answer)"
    rules = ", ".join([f"write{i}" for i in reversed(range(n))] +
                      ["Vector.getElem_setIfInBounds_ne"])
    proof.append(f"have same : Same s ({out}).g := by")
    proof.append("  intro j hj hi")
    proof.append(f"  change {g}[j] = s.regs.gpr[j]")
    if frame:
        proof.extend(frame.restored(rows))
    proof.append(f"  simp (disch := omega) only [{rules}]" if n else "  rfl")
    returned = project(f"({out}).g[{interface.result}]", bits)
    proof.append(f"have val : {returned} = f {model_args} := {answer}.trans {agreement}")
    proof.append(f"have finish : ∀ dst, atSnap s ({out}) dst → Done s (f {model_args}) dst := by")
    proof.append("  intro dst h")
    if exact_scalar(rows, interface):
        r = interface.result
        proof.extend([
            "  refine ⟨h.1, h.2.1.trans ?_, h.2.2.1, trivial, h.2.2.2.2⟩",
            f"  change {g} = s.regs.gpr.setIfInBounds {r} (f {model_args})",
            "  apply Vector.ext",
            "  intro j hj",
            f"  by_cases e : j = {r}",
            "  · subst j",
            "    rw [Vector.getElem_setIfInBounds_self]",
            "    exact val",
            f"  · simp (disch := omega) only [{rules}]"])
    elif frame:
        proof.append("  exact ⟨_, _, ⟨h.1,h.2.1,h.2.2.1.trans spEnd,trivial,h.2.2.2.2⟩,same,memEnd,val⟩")
    else:
        proof.append("  exact ⟨_, ⟨h.1,h.2.1,h.2.2.1,trivial,h.2.2.2.2⟩,same,val⟩")
    proof.append(emit_exit(rows, words[-1], out=out, run="pathRun", cursor="cursor", snap="snap",
                           log="log", saved="same 30 (by decide) (by decide)",
                           post="finish", cost=cost))


def _definition(name, inputs, needed, model, width="BitVec 64"):
    binders = " ".join(x if x in needed else "_" + x for x in inputs.values())
    return f"def {name} ({binders} : BitVec 64) : {width} :=\n" + indent("\n".join(model), "  ")


def reduction(rows, interface, program):
    """Return the exact input-dependent cost (if needed) and scalar proof."""
    rows = tuple(rows)
    inputs = interface.scalar_inputs
    if not rows or interface.length is not None or program != compose(rows, inputs=compose_inputs(rows, interface)):
        raise ValueError("stale program or mismatched scalar inputs")
    preserve_from(rows, interface.frame)
    args = " ".join(inputs.values())
    function_type = interface.scalar_type
    model_args = interface.model_args(inputs.values())
    actual = project(f"scalarValue {args}", interface.result_bits)
    initial = [f"let {x} := s.regs.gpr[{reg}]" for reg, x in inputs.items()]
    theorem = f"""theorem prove (img : Image) (shape : {interface.shape}) (f : {function_type})
    (fit : shape = abi) (value : ∀ {args}, {actual} = f {model_args}) :
    Spec img shape f := by
  refine ⟨fit, ?_⟩
  intro plan E s l good det start {"grant _entry " if interface.frame else ""}low lr
"""

    def slots():
        return Slots(rows, interface.frame) if interface.frame else None

    if len(program.paths) == 1 and all(r.flow == "next" for r in rows[:-1]):
        frame = slots()
        model, proof, needed, _ = _reduce(program, interface, 0, None, frame)
        _finish(rows, interface, program, 0, proof, f"(value {args})", "by rfl", frame)
        entry = [] if frame else [
            "obtain ⟨u,pathRun,cursor,snap,log⟩ :=",
            "  path0.body l good det s (fun _ => False) (initial s) s start (startSnap s)"]
        body = [*entry, *initial, *proof]
        definition = _definition("scalarValue", inputs, needed, model)
        cost = None
    else:
        branches = [i for i, r in enumerate(rows) if r.tag in BRANCHES]
        if (program.skeleton or len(program.paths) != 2 or len(branches) != 1
                or any(r.flow != "next" and r.tag not in ("jump", "ret", *BRANCHES) for r in rows)
                or {i for p in program.paths for i in p.words} != set(range(len(rows)))):
            raise ValueError("expected a straight-line scalar or one conditional branch")
        branch, = branches
        arms = {}
        for index, path in enumerate(program.paths):
            target = dict(path.edges)[branch]
            taken = str(target == rows[branch].targets[0]).lower()
            arms[taken] = index, len(path.words)
        if set(arms) != {"true", "false"}:
            raise ValueError("expected both outcomes of conditional branch")
        body = [*initial, f"have agreement := value {args}", f"cases edge : branchTaken {args} with"]
        definitions = []
        for taken in ("false", "true"):
            index, count = arms[taken]
            frame = slots()
            model, proof, needed, selector = _reduce(program, interface, index, taken, frame)
            name = "onTaken" if taken == "true" else "onFall"
            definitions.append(_definition(name, inputs, needed, model))
            _finish(rows, interface, program, index, proof, "agreement",
                    "by unfold steps; rw [edge] <;> rfl", frame)
            body.extend([f"| {taken} =>", "  unfold scalarValue at agreement",
                         "  simp only [edge, Bool.false_eq_true, if_false, if_true] at agreement", indent("\n".join(proof), "  ")])
        prefix, needed = selector
        predicate = _definition("branchTaken", inputs, needed, prefix, "Bool")
        regs = " ".join(f"s.regs.gpr[{r}]" for r in inputs)
        cost = BranchCost(predicate, f"if branchTaken {regs} then {arms['true'][1]} else {arms['false'][1]}")
        definitions.append(_definition("scalarValue", inputs, set(inputs.values()),
                           [f"if branchTaken {args} then onTaken {args} else onFall {args}"]))
        definition = "\n\n".join(definitions)
    text = indent("\n".join(body), "  ")
    if interface.frame:
        text = bounded(text)
    return cost, definition + "\n\n" + theorem + text + "\n"


def emit(rows, interface, program):
    return reduction(rows, interface, program)[1]
