# SPDX-License-Identifier: Apache-2.0
"""Prove one or two whole paths of a scalar function.

This is for a straight line or one conditional branch, with or without a stack
frame, and for the path up to a tail call. Any other control flow is proved
block by block, see scalar_flow.
"""
from dataclasses import replace
from textwrap import indent

from .compose import Gap, address_reason, compose
from . import bitfield_value, compare_value, flag_value, scalar_value
from .scalar import _live, operation
from .scalar_flow import budget
from .scalar_frame import Slots, adjusts_sp, bounded, compose_inputs, frame_pointer, grouped
from .terminal import emit_exit
from .typed_spec import BranchCost, exact_scalar, narrowed, preserve_from, project


# Branches that may select one of two scalar paths.
BRANCHES = ("condBranch", "cbz", "cbnz")


def _read(k, reg, last, inputs, *, pairs=False, calls=()):
    """Follow one register to its reaching definition, skipping unrelated writes.

    With pairs, the reaching load may set another register after this one.
    `calls` are the steps that run a callee, which may only change registers it need not keep.
    """
    j = last.get(reg, -1)
    lines = [(f"returned{n}" if n == j else f"kept{n}") if n in calls else f"write{n}"
             for n in range(k-1, j-1, -1) if n >= 0]
    if not lines:
        return "rfl"
    if k > j + 1 or pairs:
        lines.append("Vector.getElem_setIfInBounds_ne")
    if j >= 0 and j not in calls:
        lines.append("Vector.getElem_setIfInBounds_self")
    elif j < 0 and reg in inputs:
        lines.append(inputs[reg])
    rules = ", ".join(lines)
    return f"by simp (disch := decide +kernel) only [{rules}]"


def _snap(index, words, k):
    return f"(path{index}.after{words[k-1]} img (initial s))"


def _reduce(program, interface, index, taken, frame=None, outputs=None, calls=None):
    """Follow one path. `outputs` asks for other registers than the declared result.

    With `calls` the paths of the program follow each other, with a call after each but the last.
    `taken` may map each branch of the path to its outcome. Then the selectors come back by word, too.
    """
    ways = isinstance(taken, dict)
    words = calls.words if calls else program.paths[index].words
    crossed = calls.steps if calls else ()
    lookup = {step.word: step for block in program.blocks for step in block.steps}
    steps = [lookup[word] for word in words]

    def _reg(k, reg):
        return _read(k, reg, last, inputs, pairs=frame is not None, calls=crossed)

    def _at(k):
        return frame.snaps[k] if frame else _snap(index, words, k)

    def _g(k):
        return _at(k) + ".g" if k else "s.regs.gpr"

    def _flags(k):
        return f"({_at(k)}.fl.getD 0#4)"

    selector = {} if ways else None
    inputs = interface.scalar_inputs
    values, last = dict(inputs), {}
    producer = before = None
    held = None  # the proof that the state holds flags of a conditional comparison
    model, proof = [], []
    if frame:
        frame.begin(index, words, values, _reg)
        proof.extend(frame.start())
    for i, step in enumerate(steps[:-1]):
        word, row = step.word, program.rows[step.word]
        if i in crossed:
            proof.extend(calls.cross(program, frame, i, model, values, last, _reg))
            producer = before = held = None
            continue
        if calls:
            calls.reads(step, values, frame)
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
            if step.access or adjusts_sp(row) or frame_pointer(row):
                if row.tag == "stpPre":
                    producer = before = held = None
                continue
        outcome, edge = (taken[word], f"edge{word}") if ways and row.tag in BRANCHES else (taken, "edge")
        if row.tag == "condBranch":
            if producer is None:
                raise Gap(word, step.tag, "model", "missing incoming NZCV")
            cond = row.fields[-1]
            prop, test = before.condition(cond)
            prefix, needed = _live(model, prop)
            choice = prefix + [f"decide ({prop})"], needed
            fl = _at(i) + ".fl"
            guard = [
                f"have guard{word} : ∃ fl, {fl} = some fl ∧ condHolds {cond} fl = {outcome} := by",
                f"  refine ⟨{_flags(i)}, rfl, ?_⟩",
                f"  have incoming : {_flags(i)} = f{producer} := flags{producer}",
                "  rw [incoming]",
                f"  have test : condHolds {cond}#4 f{producer} = decide ({prop}) := {test}",
                f"  exact test.trans {edge}"]
            if held:
                guard[1:] = [guard[4], f"  exact ⟨f{producer}, {held}, test.trans {edge}⟩"]
        elif row.tag in ("cbz", "cbnz"):
            sf, reg = row.fields[0], row.fields[-1]
            if reg not in values:
                raise Gap(word, step.tag, "model", f"undeclared operands [{reg}]")
            prop = f"{scalar_value._read(values, reg, sf)} {'=' if row.tag == 'cbz' else '≠'} 0#{64 if sf else 32}"
            prefix, needed = _live(model, prop)
            choice = prefix + [f"decide ({prop})"], needed
            zero = f"cbzIsZero {sf}#1 {reg} {_g(i)}"
            guard = [
                f"have guard{word} : {zero if row.tag == 'cbz' else f'(!{zero})'} = {outcome} := by",
                f"  have operand : {_g(i)}[{reg}] = {values[reg]} := {_reg(i, reg)}",
                f"  exact (CompareValue.{row.tag}{'X' if sf else 'W'} _ {reg} (by decide) operand).trans {edge}"]
            producer = before = held = None
        if row.tag in BRANCHES:
            if ways:
                selector[word] = choice
            else:
                selector = choice
        if row.tag in BRANCHES and frame:
            proof.extend(guard)
        elif row.tag in BRANCHES:
            proof.extend([
                *guard,
                "obtain ⟨u,pathRun,cursor,snap,log⟩ :=",
                f"  path{index}.body l good det s (fun _ => False) (initial s) guard{word} s start (startSnap s)"])
        if row.tag in ("nop", "jump", *BRANCHES):
            if row.tag == "jump":
                producer = before = held = None
            # Keep the visit in the path and leave reaching definitions intact.
            proof.append(f"have write{i} : {_g(i+1)} = {_g(i)} := rfl")
            continue
        if step.access or not (len(step.writes) == 1 or (not step.writes and step.flags_out)):
            raise Gap(word, step.tag, "model", "expected a register or NZCV result")
        if row.tag in ("adr", "adrp") or (
                row.tag in ("addImm", "subImm", "addsImm", "subsImm") and row.fields[2] == 31
                or row.tag in ("addExtend", "addsExtend", "subExtend", "subsExtend") and row.fields[4] == 31):
            raise Gap(word, step.tag, "model", address_reason(step.tag))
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
            known = flag_value.read_back(held) if held and held.startswith("held") else f"flags{producer}"
            arguments.append(f"have incoming{i} : {raw_flags} = {flags} := {known}")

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
            if frame:
                raw, lemma = grouped(raw), grouped(lemma)
            line = f"let {name} : BitVec {width} := {shown}"
            proof.append(line)
            if dest != "NZCV":
                model.append((name, line, shown))
            proof.extend(arguments)
            arguments.clear()
            proof.append(f"have {target} := by")
            start = len(proof)
            if taken is not None or i and not step.reads or "BitVec.setWidth 32" in raw or any(program.rows[w].tag == "smulh" for w in words[:i]):
                # Check instruction conversion independently of the full snapshot chain.
                # With W registers, a constant or a signed product before it, Lean would reduce all steps before this one.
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
            if dest == "NZCV" and opened:
                proof.append(f"  exact (show {_at(i+1)}.fl = some _ from rfl).trans (congrArg some {value})")
            elif dest == "NZCV":
                proof.append(f"  exact {value}")
            else:
                proof.append(f"  exact congrArg (fun z => {_g(i)}.setIfInBounds {dest} z) {value}")

            if taken is not None:
                # Give the kernel a separate declaration for each conversion.
                if dest == "NZCV":
                    proof.insert(start, f"  change _ = {f'some {expr}' if opened else expr}")
                    start += 1
                proof[start:] = ["  as_aux_lemma =>", *["  " + line for line in proof[start:]]]

        opened = row.tag in flag_value.CONDITIONAL
        if step.flags_out:
            output(flag_value.nzcv, "NZCV", f"f{i}", 4,
                   f"opened{i} : {_at(i+1)}.fl = some f{i}" if opened else f"flags{i} : {_flags(i+1)} = f{i}")
            if opened:
                proof.append(f"have flags{i} : {_flags(i+1)} = f{i} := {flag_value.read_back(f'opened{i}')}")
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
            held = f"opened{i}" if opened else None
        elif step.flags_in and held and any(later.flags_in for later in steps[i+1:]):
            proof.append(flag_value.still_held(i, _at(i+1), flags))
            held = f"held{i}"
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


def _finish(rows, interface, program, index, proof, agreement, cost, frame=None, *, before=False, calls=None):
    words = calls.words if calls else program.paths[index].words
    crossed = calls.steps if calls else ()
    n = len(words) - 1
    out = f"path{frame.index}.out img {frame.base}{frame.loads}" if frame else f"path{index}.out img (initial s)"
    g = (frame.snaps[n] if frame else _snap(index, words, n)) + ".g" if n else "s.regs.gpr"
    model_args = interface.model_args(interface.scalar_inputs.values())
    bits = interface.result_bits
    answer = narrowed("answer", bits)
    rules = ", ".join([f"kept{i}" if i in crossed else f"write{i}" for i in reversed(range(n))] +
                      ["Vector.getElem_setIfInBounds_ne"])
    proof.append(f"have same : Same s ({out}).g := by")
    proof.append("  intro j hj hi")
    proof.append(f"  change {g}[j] = s.regs.gpr[j]")
    if frame:
        proof.extend(frame.restored(rows, [words[i] for i in crossed]))
    proof.append(f"  simp (disch := omega) only [{rules}]" if n else "  rfl")
    returned = project(f"({out}).g[{interface.result}]", bits)
    proof.append(f"have val : {returned} = f {model_args} := {answer}.trans {agreement}")
    if before:
        sp, effect = ("snap.2.2.1.trans spEnd", "memEnd") if frame else ("snap.2.2.1", "fun _ _ => rfl")
        proof.append(f"exact ⟨site img {words[-1]}, {'_' if calls else n}, u, _, _, Layout.checkedRet l (by decide +kernel), {cost},\n"
                     f"  pathRun, log, cursor, ⟨snap.1,snap.2.1,{sp},trivial,snap.2.2.2.2⟩, {effect}, same, val⟩")
        return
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


def before_theorem(interface, branched):
    """State the run up to the RET, by the raw 64-bit registers."""
    args = " ".join(interface.scalar_inputs.values())
    regs = " ".join(f"s.regs.gpr[{r}]" for r in interface.inputs)
    grant = ("\n    (grant : ByteBudget E s (bottom s) abi.frame) (sub : ∀ q, stackScope s q → scope q)"
             if interface.frame else "")
    widen = f"  suffices stops : KnownReturn.Stops plan E (stackScope s) _ s _ _ _ from stops.widen sub\n" if interface.frame else ""
    return f"""theorem before {{img : Image}} {{f : {' → '.join(['BitVec 64'] * (len(interface.inputs) + 1))}}}
    (value : ∀ {args}, scalarValue {args} = f {args}) {{plan : AccessPlan}} {{E : Env}} {{s : State}}
    {{scope : BitVec 64 → Prop}} (l : Loaded img plan E) (good : E.Safe) (det : CodeDet E.code)
    (start : At E (site img 0) s){grant} :
    KnownReturn.Stops plan E scope {'(steps s)' if branched else 'steps'} s
      (s.regs.SP_EL0 - BitVec.ofNat 64 abi.frame) abi.frame (Kept s (f {regs})) := by
{widen}"""


def reduction(rows, interface, program, *, before=False, callee=None):
    """Return the exact input-dependent cost (if needed) and scalar proof.

    With `before`, return only the theorem that ends at the RET, for a caller that
    continues afterwards. It uses the definitions of the scalar proof.
    With `callee`, reuse those facts to prove the frameless non-exact Spec.
    """
    declared, interface = interface, (replace(interface, input_bits=(64,) * len(interface.inputs), result_bits=64)
                                      if before else interface)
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
        _finish(rows, interface, program, 0, proof, f"(value {args})", "by rfl", frame, before=before)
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
            word = next((i for i in range(len(rows)-1) if rows[i].flow != "next" and i not in branches[:1]), 0)
            raise Gap(word, rows[word].tag, "control", "a function with a stack frame may have one conditional "
                      "branch (B.cond, CBZ or CBNZ) and no other control flow yet")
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
                    "by unfold steps; rw [edge] <;> rfl", frame, before=before)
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
    # One theorem holds all instructions, so it needs the limit of a block of this length.
    limit = "" if interface.frame else budget(len(rows))
    if interface.frame:
        text = bounded(text)
    if before:
        theorem = before_theorem(declared, cost is not None)
        return cost, limit + theorem + text.replace("(fun _ => False)", "scope") + "\n"
    if callee is not None:
        # before already establishes the path up to RET. A frameless leaf has
        # an empty memory effect. An exact snapshot still needs its stronger proof.
        assert not interface.frame and not exact_scalar(rows, interface)
        definition += "\n\n" + callee.rstrip("\n")
        unit = " ".join("_" for _ in inputs)
        regs = " ".join(f"s.regs.gpr[{r}]" for r in inputs)
        answer = narrowed("answer", interface.result_bits)
        text = f"""  obtain ⟨dst, g, V, pathRun, log, pc, snap, effect, same, answer⟩ :=
    (before (f := scalarValue) (fun {unit} => rfl) (scope := fun _ => False) l good det start).finish
      good det low (fun _ h => (h.1 30 (by decide) (by decide)).trans lr)
  have view : V = (initial s).V := funext fun q => effect q (Nat.zero_le _)
  rw [view] at snap
  exact ⟨dst, pathRun, log, pc, g, snap, same, {answer}.trans (value {regs})⟩"""
    return cost, definition + "\n\n" + limit + theorem + text + "\n"


def covers(rows, interface):
    """Whether the function belongs to these proofs. What they refuse then stays refused.

    The block proofs spell the count of instructions in another way. So every shape that
    had a statement before them keeps these proofs.
    """
    branches = [r for r in rows if r.flow == "branch"]
    if interface.frame:
        return True
    if branches:
        return len(branches) == 1 and branches[0].tag in BRANCHES
    return all(r.flow == "next" for r in rows[:-1])
