# SPDX-License-Identifier: Apache-2.0
"""Connect a composed scalar execution to a scalar model and RET."""
from textwrap import indent

from .compose import Gap, compose
from . import bitfield_value, flag_value, scalar_value
from .terminal import emit_exit
from .typed_spec import BranchCost, exact_scalar, preserve_from, project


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


def _live(steps, model, result):
    # Kill simultaneous outputs before adding their shared inputs.
    needed = {result}
    live = []
    for step, bindings in reversed(list(zip(steps, model))):
        if needed & bindings.keys():
            live.extend(line for dest, line in bindings.items() if dest in needed)
            needed.difference_update(bindings)
            needed.update(step.reads)
            if step.flags_in:
                needed.add("NZCV")
    return list(reversed(live)), needed


def _snap(index, words, k):
    return f"(path{index}.after{words[k-1]} img (initial s))"


def _reduce(program, interface, index, taken):
    words = program.paths[index].words
    lookup = {step.word: step for block in program.blocks for step in block.steps}
    steps = [lookup[word] for word in words]

    def _g(k):
        return _snap(index, words, k) + ".g" if k else "s.regs.gpr"

    def _flags(k):
        return f"({_snap(index, words, k)}.fl.getD 0#4)"

    selector = None
    inputs = interface.scalar_inputs
    values, last = dict(inputs), {}
    producer = None
    model, proof = [], []
    for i, step in enumerate(steps[:-1]):
        word, row = step.word, program.rows[step.word]
        if row.tag == "condBranch":
            if producer is None:
                raise Gap(word, step.tag, "model", "missing incoming NZCV")
            prefix, needed = _live(steps[:i], model, "NZCV")
            cond = row.fields[-1]
            selector = prefix + [flag_value.condition(cond, f"f{producer}")], needed
            fl = _snap(index, words, i) + ".fl"
            proof.extend([
                f"have guard{word} : ∃ fl, {fl} = some fl ∧ condHolds {cond} fl = {taken} := by",
                f"  refine ⟨{_flags(i)}, rfl, ?_⟩",
                f"  have incoming : {_flags(i)} = f{producer} := flags{producer}",
                "  rw [incoming]",
                "  exact edge",
                "obtain ⟨u,pathRun,cursor,snap,log⟩ :=",
                f"  path{index}.body l good det s (fun _ => False) (initial s) guard{word} s start (startSnap s)"])
        if row.tag in ("nop", "jump", "condBranch"):
            if row.tag == "jump":
                producer = None
            # Keep the visit in the path and leave reaching definitions intact.
            proof.append(f"have write{i} : {_g(i+1)} = {_g(i)} := rfl")
            model.append({})
            continue
        if step.access or not (len(step.writes) == 1 or (not step.writes and step.flags_out)):
            raise Gap(word, step.tag, "model", "expected a register or NZCV result")
        if row.tag in ("adr", "adrp") or (
                row.tag in ("addImm", "subImm", "addsImm", "subsImm") and row.fields[2] == 31
                or row.tag in ("addExtend", "addsExtend", "subsExtend") and row.fields[4] == 31):
            raise Gap(word, step.tag, "model", "address depends on an undeclared PC or SP")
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
            arguments.append(f"have arg{i}_{reg} : {_g(i)}[{reg}] = {values[reg]} := {_read(i, reg, last, inputs)}")
        if step.flags_in:
            arguments.append(f"have incoming{i} : {raw_flags} = {flags} := flags{producer}")

        # Both outputs read the same pre-state, even for ADCS writing a source.
        bindings = {}

        def output(reduce, dest, name, width, target):
            expr, _ = reduce(word, row, _g(i), values, flags=flags)
            raw, lemma = reduce(word, row, _g(i), raw_values, flags=raw_flags)
            bindings[dest] = f"let {name} : BitVec {width} := {expr}"
            proof.append(bindings[dest])
            if len(bindings) == 1:
                proof.extend(arguments)
            proof.append(f"have {target} := by")
            start = len(proof)
            if taken is not None:
                # Check instruction conversion independently of the full snapshot chain.
                abstract = {r: f"baseRegs[{r}]" for r in step.reads}
                sp = _snap(index, words, i) + ".sp" if i else "s.regs.SP_EL0"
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
            proof.append(f"have write{i} : {_g(i+1)} = {_g(i)} := "
                         f"Vector.setIfInBounds_eq_of_size_le (i := 31) (by decide)")
        if step.flags_out:
            producer = i
        model.append(bindings)
    result = interface.result
    if result not in values:
        raise Gap(len(steps)-1, "ret", "model", "undeclared result register")
    model, needed = _live(steps[:-1], model, result)
    model.append(values[result])
    proof.append(f"have answer : {_g(len(steps)-1)}[{result}] = {values[result]} := "
                 f"{_read(len(steps)-1, result, last, inputs)}")
    return model, proof, needed, selector


def _finish(rows, interface, program, index, proof, agreement, cost):
    words = program.paths[index].words
    n = len(words) - 1
    out = f"path{index}.out img (initial s)"
    g = _snap(index, words, n) + ".g" if n else "s.regs.gpr"
    model_args = interface.model_args(interface.scalar_inputs.values())
    bits = interface.result_bits
    answer = "answer" if bits == 64 else "(congrArg (fun z : BitVec 64 => z.extractLsb' 0 32) answer)"
    rules = ", ".join([f"write{i}" for i in reversed(range(n))] +
                      ["Vector.getElem_setIfInBounds_ne"])
    proof.append(f"have same : Same s ({out}).g := by")
    proof.append("  intro j hj hi")
    proof.append(f"  change {g}[j] = s.regs.gpr[j]")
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
    else:
        proof.append("  exact ⟨_, ⟨h.1,h.2.1,h.2.2.1,trivial,h.2.2.2.2⟩,same,val⟩")
    proof.append(emit_exit(rows, words[-1], out=out, run="pathRun", cursor="cursor", snap="snap",
                           log="log", saved="same 30 (by decide) (by decide)",
                           post="finish", cost=cost))


def _definition(name, inputs, needed, model, width="BitVec 64"):
    binders = " ".join(x if reg in needed else "_" + x for reg, x in inputs.items())
    return f"def {name} ({binders} : BitVec 64) : {width} :=\n" + indent("\n".join(model), "  ")


def reduction(rows, interface, program):
    """Return the exact input-dependent cost (if needed) and scalar proof."""
    rows = tuple(rows)
    inputs = interface.scalar_inputs
    if not rows or interface.length is not None or program != compose(rows, inputs=inputs):
        raise ValueError("stale program or mismatched scalar inputs")
    preserve_from(rows)
    args = " ".join(inputs.values())
    function_type = interface.scalar_type
    model_args = interface.model_args(inputs.values())
    actual = project(f"scalarValue {args}", interface.result_bits)
    initial = [f"let {x} := s.regs.gpr[{reg}]" for reg, x in inputs.items()]
    theorem = f"""theorem prove (img : Image) (shape : {interface.shape}) (f : {function_type})
    (fit : shape = abi) (value : ∀ {args}, {actual} = f {model_args}) :
    Spec img shape f := by
  refine ⟨fit, ?_⟩
  intro plan E s l good det start low lr
"""
    if len(program.paths) == 1 and all(r.flow == "next" for r in rows[:-1]):
        model, proof, needed, _ = _reduce(program, interface, 0, None)
        _finish(rows, interface, program, 0, proof, f"(value {args})", "by rfl")
        body = ["obtain ⟨u,pathRun,cursor,snap,log⟩ :=",
                "  path0.body l good det s (fun _ => False) (initial s) s start (startSnap s)",
                *initial, *proof]
        definition = _definition("scalarValue", inputs, needed, model)
        cost = None
    else:
        branches = [i for i, r in enumerate(rows) if r.tag == "condBranch"]
        if (program.skeleton or len(program.paths) != 2 or len(branches) != 1
                or any(r.flow != "next" and r.tag not in ("jump", "ret", "condBranch") for r in rows)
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
            model, proof, needed, selector = _reduce(program, interface, index, taken)
            name = "onTaken" if taken == "true" else "onFall"
            definitions.append(_definition(name, inputs, needed, model))
            _finish(rows, interface, program, index, proof, "agreement",
                    "by unfold steps; rw [edge] <;> rfl")
            body.extend([f"| {taken} =>", "  unfold scalarValue at agreement",
                         "  simp only [edge, Bool.false_eq_true, if_false, if_true] at agreement", indent("\n".join(proof), "  ")])
        prefix, needed = selector
        predicate = _definition("branchTaken", inputs, needed, prefix, "Bool")
        regs = " ".join(f"s.regs.gpr[{r}]" for r in inputs)
        cost = BranchCost(predicate, f"if branchTaken {regs} then {arms['true'][1]} else {arms['false'][1]}")
        definitions.append(_definition("scalarValue", inputs, inputs,
                           [f"if branchTaken {args} then onTaken {args} else onFall {args}"]))
        definition = "\n\n".join(definitions)
    return cost, definition + "\n\n" + theorem + indent("\n".join(body), "  ") + "\n"


def emit(rows, interface, program):
    return reduction(rows, interface, program)[1]
