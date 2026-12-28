# SPDX-License-Identifier: Apache-2.0
"""Connect a composed scalar execution to a scalar model and RET."""
from dataclasses import dataclass
import re
from textwrap import indent

from .compose import Gap, address_reason
from . import bitfield_value, compare_value, flag_value, scalar_blocks as blocks, scalar_value
from .loop_paths import Segment
from .terminal import emit_exit
from .typed_spec import exact_scalar, narrowed, preserve_from, project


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
    if t in ("madd", "msub", "smaddl", "umaddl", "umulh", "smulh"):
        return scalar_value.multiply(row, g, values)
    if t in ("udiv", "sdiv"):
        return scalar_value.divide(row, g, values)
    if t in ("adr", "adrp"):
        return scalar_value.address(row, g, values, pc, sp)
    if t in ("addExtend", "addsExtend", "subExtend", "subsExtend"):
        return scalar_value.extended(row, g, values, sp)
    if t in bitfield_value.TAGS:
        return bitfield_value.operation(i, row, g, values)
    if t in ("adc", "sbc", "adcs", "sbcs", "csel", "csinv", "csinc", "csneg"):
        return flag_value.operation(i, row, g, values, flags=flags, sp=sp, pc=pc)
    if t in ("movk", "movn", "movz"):
        return scalar_value.wide(i, row, g, values)
    if t in ("andImm", "andsImm", "orrImm", "eorImm"):
        return scalar_value.logical_immediate(row, g, values)
    if t in ("orr", "orn", "eorShift", "eonShift", "andShift", "andsShift", "bicsShift", "bic"):
        if t == "orr" and f[:2] == (1, 0) and f[3:5] == (0, 31) and f[2] < 31:
            return values[f[2]], f"Transfer.copyX {g} {f[2]} {f[-1]} (by decide)"
        return scalar_value.logical_shift(row, g, values)
    if t in ("addImm", "subImm", "addsImm", "subsImm", "addShift",
             "subShift", "addsShift", "subsShift"):
        return scalar_value.arithmetic(row, g, values, pc, sp)
    raise Gap(i, t, "model", "missing register value reduction")


def _read(k, reg, last, inputs, here="rfl", pairs=False):
    """Follow one register to its reaching definition, skipping unrelated writes.

    here proves the equation if nothing was executed yet. With pairs, one step may write two registers.
    """
    j = last.get(reg, -1)
    lines = [f"write{n}" for n in range(k-1, j-1, -1) if n >= 0]
    if not lines:
        return here
    if k > j + 1 or pairs:
        lines.append("Vector.getElem_setIfInBounds_ne")
    lines.append("Vector.getElem_setIfInBounds_self" if j >= 0 else inputs[reg])
    rules = ", ".join(lines)
    return f"by simp (disch := decide +kernel) only [{rules}]"


def _names(expr):
    return set(re.findall(r"\b(?:[tvy]\d+|x\d*)\b", expr))


def _constant(row, values):
    """The value of a constant that is built in two halves."""
    if row.tag != "movk" or not re.fullmatch(r"\d+#64", values.get(row.fields[-1], "")):
        return None
    sf, hw, imm, rd = row.fields
    old = int(values[rd].split("#")[0]) % (1 << (64 if sf else 32))
    return f"{old & ~(0xffff << 16 * hw) | imm << 16 * hw}#64"


def _live(model, result):
    """Keep the bindings that the result mentions. Each name is bound once."""
    needed = _names(result)
    live = []
    for name, line, expr in reversed(model):
        if name in needed:
            live.append(line)
            needed |= _names(expr)
    return list(reversed(live)), needed


def _place(name, value, text):
    """Put a value where its name is used once, if a reader does not lose a useful name."""
    if text == name:
        return value
    amount = value.startswith("if ") and value.endswith(" else 0#64")
    if len(re.findall(rf"\b{name}\b", text)) != 1 or not (amount or text.startswith("if ")):
        return None
    side = re.search(rf"\b(?:then|else) {name}(?: else\b|$)", text) and not value.startswith("if ")
    return re.sub(rf"\b{name}\b", lambda _: value if side else f"({value})", text)


def shorten(model, result):
    """Leave out the names that serve a single side of an `if`, or an amount that may be zero."""
    lines, needed = _live(model, result)
    texts = {name: text for name, line, text in model if line in lines}
    for name, value in list(texts.items()):
        value = texts[name]
        users = [n for n, text in texts.items() if name in _names(text)]
        if users:
            text = _place(name, value, texts[users[0]]) if len(users) == 1 and name not in _names(result) else None
            if text is not None:
                texts[users[0]] = text
                del texts[name]
        elif (text := _place(name, value, result)) is not None:
            result = text
            del texts[name]
    return [f"let {name} : BitVec 64 := {text}" for name, text in texts.items()], result, needed


@dataclass(frozen=True)
class Entry:
    """What is known before the first of a run of instructions.

    values maps registers to Lean atoms, and rules to the simp rule that reads
    them. flags describes the last instruction that wrote NZCV. A block of a
    branching function starts in an arbitrary snapshot with file g.
    """
    values: dict
    rules: dict
    start: str = "(initial s)"
    g: str = "s.regs.gpr"
    flags: object = None
    block: bool = False


@dataclass(frozen=True)
class NZCV:
    """The instruction that wrote NZCV, its operands and the value of the flags."""
    word: int
    compared: object
    lets: tuple

    @property
    def term(self):
        return "(" + "; ".join([*self.lets, f"f{self.word}"]) + ")"


@dataclass(frozen=True)
class Reduced:
    """The values after a run of instructions, with the proof that they are reached."""
    model: list
    proof: list
    values: dict
    last: dict
    flags: object
    held: str | None  # the proof that the last state holds flags of a conditional comparison
    out: str
    g: str
    pairs: bool = False

    def read(self, reg, rules, n):
        return _read(n, reg, self.last, rules, rules.get(reg), self.pairs)


def reduce(program, index, words, entry, structs=None, decisions=None, plain=None, *, bti=False):
    """Name each value that is computed and prove that the registers hold it.

    structs supplies the loads of a function that reads structs, and settles what is known of its pointers.
    decisions gives the lines for a branch on the way. Without it a run of instructions has no branch.
    plain gives a shorter text for a value, with the proof that it is the same, or None.
    """
    start, inblock = entry.start, entry.block
    lookup = {step.word: step for block in program.blocks for step in block.steps}

    def snap(k):
        return f"(path{index}.after{words[k-1]} img {start}{structs.loaded(k) if structs else ''})" if k else start

    def _g(k):
        return snap(k) + ".g" if k else entry.g

    def _flags(k):
        return f"({snap(k)}.fl.getD 0#4)"

    rw_same = getattr(structs, "same_file", False)

    inputs = entry.rules
    values, last = dict(entry.values), {}
    nzcv = entry.flags
    held = f"opened{nzcv.word}" if nzcv and program.rows[nzcv.word].tag in flag_value.CONDITIONAL else None
    model, proof = [], []
    after_store = False
    for i, word in enumerate(words):
        step, row = lookup[word], program.rows[word]
        producer = None if nzcv is None else nzcv.word
        before = None if nzcv is None else nzcv.compared
        kept_g = f"by rw [path{index}.after{word}]" if after_store or rw_same else "rfl"
        if row.tag in ("nop", "jump") or (bti and row.tag == "bti"):
            if row.tag == "jump":
                nzcv = held = None
            # Keep the visit in the path and leave reaching definitions intact.
            proof.append(f"have write{i} : {_g(i+1)} = {_g(i)} := {kept_g}")
            continue
        if decisions and row.flow == "branch":
            proof += decisions(i, word, row, values, nzcv, held, snap(i), _g(i),
                               lambda reg: _read(i, reg, last, inputs, inputs.get(reg)))
            proof.append(f"have write{i} : {_g(i+1)} = {_g(i)} := {kept_g}")
            if row.tag != "condBranch":
                nzcv = held = None
            continue
        if step.access and structs:
            base = row.fields[-2]
            lines, loaded = structs.load(i, word, row, step, values, snap, _g,
                                         _read(i, base, last, inputs, inputs.get(base), True))
            proof += lines
            for reg, value in loaded:
                values[reg], last[reg] = value, i
            after_store = row.tag.startswith("st")
            continue
        after_store = False
        sign = getattr(structs, "signing", None)
        if sign and row.tag in ("paciasp", "autiasp"):
            lines, value = sign(i, word, row, snap, _g)
            proof += lines
            values[30], last[30] = value, i
            continue
        copy = getattr(structs, "copies_sp", None)
        if copy and (copied := copy(i, word, row, values, snap, _g)):
            lines, reg, value = copied
            proof += lines
            if reg is not None:
                values[reg], last[reg] = value, i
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
            arguments.append(f"have arg{i}_{reg} : {_g(i)}[{reg}] = {values[reg]} := "
                             + _read(i, reg, last, inputs, inputs.get(reg) if inblock else "rfl", bool(structs)))
        if step.flags_in:
            known = flag_value.read_back(held) if held and held.startswith("held") else f"flags{producer}"
            arguments.append(f"have incoming{i} : {raw_flags} = {flags} := {known}")

        # State the condition on the compared values before reading the operands.
        reading = None
        if step.flags_in and step.writes:
            reading = compare_value.use(word, row, values, before)
            if structs:
                reading = structs.settled(word, row, reading)
            arguments.append(f"have test{i} : condHolds {reading.cond}#4 {flags} = "
                             f"decide ({reading.prop}) := {reading.proof}")

        # Both outputs read the same pre-state, even for ADCS writing a source.

        def output(rule_for, dest, name, width, target):
            expr, _ = rule_for(word, row, _g(i), values, flags=flags)
            constant = _constant(row, values) if dest != "NZCV" else None
            short, same = (plain and dest != "NZCV" and not constant and plain(row, values)) or (None, None)
            shown = constant or short or (reading.expr if reading and dest != "NZCV" else expr)
            if structs and dest != "NZCV":
                structs.computed(word, row, shown, values)
            raw, lemma = rule_for(word, row, _g(i), raw_values, flags=raw_flags)
            line = f"let {name} : BitVec {width} := {shown}"
            if dest != "NZCV" and (re.fullmatch(r"\w+|\d+#64", shown) or structs and structs.pointer(shown)):
                name = shown  # A copy or a constant needs no name of its own.
            else:
                proof.append(line)
                if dest != "NZCV":
                    model.append((name, line, shown))
            proof.extend(arguments)
            arguments.clear()
            proof.append(f"have {target.format(name)} := by")
            start = len(proof)
            # Check instruction conversion independently of the full snapshot chain.
            # Lean would otherwise reduce all steps before this one, and each value uses the earlier ones several times.
            abstract = {r: f"baseRegs[{r}]" for r in step.reads}
            sp = snap(i) + ".sp" if i else "s.regs.SP_EL0"
            rhs, rule = rule_for(word, row, "baseRegs", abstract, flags="fl", sp=sp)
            bind = " (fl : BitVec 4)" if step.flags_in else ""
            arg = f" {raw_flags}" if step.flags_in else ""
            proof.extend([
                f"  have stepEq := fun (baseRegs : Vector (BitVec 64) 31){bind} =>",
                f"    (show _ = {rhs} from {rule})",
                f"  have h := stepEq {_g(i)}{arg}"])
            for reg in sorted(step.reads):
                proof.append(f"  rw [arg{i}_{reg}] at h")
            if step.flags_in:
                term, _ = rule_for(word, row, _g(i), values, flags="fl")
                proof.append(f"  have hv := h.trans (congrArg (fun fl => {term}) incoming{i})")
            value = "hv" if step.flags_in else "h"
            if shown != expr:
                rule = "by decide +kernel" if constant else same if short else reading.rule.format(test=f"test{i}")
                proof.append(f"  have plain : _ = {shown} := {value}.trans ({rule})")
                value = "plain"
            if dest == "NZCV" and opened:
                proof.append(f"  exact congrArg some {value}")
            elif dest == "NZCV":
                proof.append(f"  exact {value}")
            else:
                proof.append(f"  exact congrArg (fun z => {_g(i)}.setIfInBounds {dest} z) {value}")

            if inblock:
                # Give the kernel a separate declaration for each conversion.
                if dest == "NZCV":
                    proof.insert(start, f"  change _ = {f'some {expr}' if opened else expr}")
                    start += 1
                proof[start:] = ["  as_aux_lemma =>", *["  " + line for line in proof[start:]]]
            return name, line

        opened = row.tag in flag_value.CONDITIONAL
        if step.flags_out:
            n = word if inblock else i
            target = f"opened{n} : {snap(i+1)}.fl = some {{}}" if opened else f"flags{n} : {_flags(i+1)} = {{}}"
            name, line = output(flag_value.nzcv, "NZCV", f"f{n}", 4, target)
            if opened:
                proof.append(f"have flags{n} : {_flags(i+1)} = {name} := {flag_value.read_back(f'opened{n}')}")
        if step.writes:
            rd, = step.writes
            values[rd], _ = output(operation, rd, f"v{word if inblock else i}", 64,
                                   f"write{i} : {_g(i+1)} = {_g(i)}.setIfInBounds {rd} {{}}")
            last[rd] = i
        else:
            # A comparison writes the zero register. A conditional one writes no register.
            kept = (kept_g if row.tag in ("ccmpImm", "ccmnImm", "ccmpReg") else
                    "Vector.setIfInBounds_eq_of_size_le (i := 31) (by decide)")
            proof.append(f"have write{i} : {_g(i+1)} = {_g(i)} := {kept}")
        if step.flags_out:
            held = f"opened{n}" if opened else None
        elif step.flags_in and held and (inblock or any(lookup[w].flags_in for w in words[i+1:])):
            proof.append(flag_value.still_held(i, snap(i+1), flags))
            held = f"held{i}"
        if step.flags_out:
            earlier = nzcv.lets if step.flags_in else ()
            nzcv = NZCV(word if inblock else i, compare_value.producer(word, row, operands, before),
                        (*earlier, line))
    n = len(words)
    return Reduced(model, proof, values, last, nzcv, held, snap(n), _g(n), bool(structs))


def rewrites(n):
    """Simp rules that skip the first n writes when reading another register."""
    return ", ".join([f"write{i}" for i in reversed(range(n))] + ["Vector.getElem_setIfInBounds_ne"])


def _finish(rows, interface, program, reduced, agreement):
    """Close a straight line at its RET, before the values meet the author's model."""
    words = program.paths[0].words
    n = len(words) - 1
    out, g, proof = "path0.out img (initial s)", reduced.g, reduced.proof
    model_args = interface.model_args(interface.scalar_inputs.values())
    bits = interface.result_bits
    answer = narrowed("answer", bits)
    rules = rewrites(n)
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
                           post="finish", cost="by rfl"))
    return proof


def definition(name, inputs, needed, model, width="BitVec 64", types=()):
    """types gives the type of each name that is not a register."""
    words = " ".join(x if x in needed else "_" + x for x in inputs if x not in types)
    binders = "".join(f" ({x if x in needed else '_' + x} : {types[x]})" for x in inputs if x in types)
    binders += f" ({words} : BitVec 64)" if words else ""
    return f"def {name}{binders} : {width} :=\n" + indent("\n".join(model), "  ")


def reduction(rows, interface, program):
    """Return the exact input-dependent cost (if needed) and scalar proof."""
    rows = tuple(rows)
    inputs = interface.scalar_inputs
    from . import scalar_path
    if scalar_path.covers(rows, interface) and not any(isinstance(p, Segment) for p in program.paths):
        return scalar_path.reduction(rows, interface, program)
    if not rows or interface.length is not None or program != blocks.program(rows, inputs):
        raise ValueError("stale program or mismatched scalar inputs")
    preserve_from(rows)
    if blocks.branched(rows):
        from .scalar_flow import Flow
        return Flow(rows, interface, program).emit()
    args = " ".join(inputs.values())
    model_args = interface.model_args(inputs.values())
    actual = project(f"scalarValue {args}", interface.result_bits)
    theorem = f"""theorem prove (img : Image) (shape : {interface.shape}) (f : {interface.scalar_type})
    (fit : shape = abi) (value : ∀ {args}, {actual} = f {model_args}) :
    Spec img shape f := by
  refine ⟨fit, ?_⟩
  intro plan E s l good det start low lr
"""
    words = program.paths[0].words[:-1]
    reduced = reduce(program, 0, words, Entry(inputs, inputs))
    result = interface.result
    if result not in reduced.values:
        raise Gap(len(words), "ret", "model", "undeclared result register")
    answer = reduced.values[result]
    _, needed = _live(reduced.model, answer)
    reduced.proof.append(f"have answer : {reduced.g}[{result}] = {answer} := "
                         f"{_read(len(words), result, reduced.last, inputs)}")
    body = ["obtain ⟨u,pathRun,cursor,snap,log⟩ :=",
            "  path0.body l good det s (fun _ => False) (initial s) s start (startSnap s)",
            *(f"let {x} := s.regs.gpr[{reg}]" for reg, x in inputs.items()),
            *_finish(rows, interface, program, reduced, f"(value {args})")]
    model, shown, _ = shorten(reduced.model, answer)
    text = definition("scalarValue", inputs.values(), needed, [*model, shown])
    return None, text + "\n\n" + theorem + indent("\n".join(body), "  ") + "\n"


def emit(rows, interface, program):
    return reduction(rows, interface, program)[1]
