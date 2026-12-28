# SPDX-License-Identifier: Apache-2.0
"""Substitute the scalar operands of bitfields, extracts, swaps and shifts."""
from .compose import Gap, _check_scalar

FIELDS = ("ubfm", "sbfm", "bfm")
SHIFTS = ("lslv", "lsrv", "asrv", "rorv")
TAGS = (*FIELDS, "extr", "rev", "rbit", "rev16", *SHIFTS)


def _shift(g, f, ctor, src):
    sf, _, r, s, rn, rd = f
    bits = 64 if sf else 32
    left = s != bits - 1
    shift = bits - r if left else r
    value = src if sf else f"(BitVec.setWidth 32 {src})"
    if shift:
        value = f"({value} {'<<<' if left else '>>>'} ({shift} : Nat))"
    if not sf:
        value = f"BitVec.setWidth 64 {value}"
    x = f"({ctor} : MaskImmediate.Fields)"
    masks = f"((Bitfield.masks {x}).get (by decide +kernel))"
    args = (f"(IsaWitness.Release.Export.KitL1.operandG {bits} {rn} {g}) (IsaWitness.Release.Export.KitL1.operandG {bits} {rd} {g}) "
            f"{masks}.1 {masks}.2 {r} {s} {str(left).lower()}")
    rotation = "rfl" if r else "(by simp [IsaWitness.ModelIface.Model.ROR])"
    # `( :)`: the value of the lemma first. With the wanted value first, Lean unfolds `x <<< n` one bit
    # at a time, and each bit doubles the work.
    proof = (f"(congrArg (BitVec.setWidth 64) (Scalar.shiftAlias {args} (by decide) "
             f"{rotation} (by apply BitVec.eq_of_toNat_eq; decide +kernel)) :)")
    return value, proof


def _narrow(sf, value):
    return value if sf else f"(BitVec.setWidth 32 {value})"


def _wide(sf, value):
    return value if sf else f"BitVec.setWidth 64 ({value})"


def _field(tag, f, ctor, g, read):
    sf, _, r, s, rn, rd = f
    width = 64 if sf else 32
    # The low mask wraps modulo the operand width. The rotated mask may
    # also retain bits above it, so validate their intersection in Lean.
    ones = (1 << (s + 1)) - 1
    top = (1 << ((s - r) % width + 1)) - 1
    mask = ((ones >> r) | (ones << (width - r))) & top
    masks = f"((Bitfield.masks ({ctor} : MaskImmediate.Fields)).get (by decide +kernel))"
    args = (f"(IsaWitness.Release.Export.KitL1.operandG {width} {rn} {g}) (IsaWitness.Release.Export.KitL1.operandG {width} {rd} {g}) "
            f"{masks}.1 {masks}.2 {r} {s} (by decide)")
    check = "(by apply BitVec.eq_of_toNat_eq; decide +kernel)"
    args += f" {mask}#{width}"
    source = _narrow(sf, read(rn))
    rotated = f"(BitVec.rotateRight {source} {r})"
    term = f"{rotated} &&& {mask}#{width}"
    if tag == "bfm":
        rule = "insertField"
        term = f"({_narrow(sf, read(rd))} &&& ~~~{mask}#{width}) ||| ({term})"
    elif tag == "sbfm":
        rule = "signedField"
        sign = "IsaWitness.ModelIface.KitBitfieldM.signRep64" if sf else "Scalar.signWord"
        args += f" {top}#{width} {check} {check} ({sign} _ _ (by decide))"
        term = f"(if BitVec.getLsbD {source} {s} then ~~~{top}#{width} else 0#{width}) ||| ({term})"
    else:
        rule = "unsignedField"
    if tag != "sbfm":
        args += f" {check}"
    proof = f"congrArg (BitVec.setWidth 64) (Scalar.{rule} {args})"
    if tag == "sbfm" and (s == width - 1 or not r):
        # An arithmetic shift or a sign extension, without the masks of the encoding.
        name = "signedShift" if s == width - 1 else "signedLow"
        amount = f"{r} {s} (by decide)" if s == width - 1 else f"{s}"
        term = (f"BitVec.sshiftRight {source} {r}" if s == width - 1 else
                f"BitVec.signExtend {width} (BitVec.setWidth {s + 1} {source})")
        proof = f"({proof}).trans (congrArg (BitVec.setWidth 64) (Scalar.{name} _ _ {amount} (by decide) (by decide)))"
    return _wide(sf, term), proof


def _extract(f, ctor, g, read):
    sf, _, rm, r, rn, _ = f
    width = 64 if sf else 32
    a, b = _narrow(sf, read(rn)), _narrow(sf, read(rm))
    op = f"(Extract.Extr.operands {ctor})"
    if rn != rm:
        return _wide(sf, f"BitVec.extractLsb' {r} {width} ({a} ++ {b})"), f"Scalar.extractStep {g} {op}"
    raw = f"(IsaWitness.Release.Export.KitL1.rd{width}G {rn} {g})"
    proof = f"Scalar.extractRotate {raw} {r} (by decide)"
    if not sf:
        proof = f"congrArg (BitVec.setWidth 64) ({proof})"
    # Keep the step on the left so callers can rewrite the register projections.
    return _wide(sf, f"BitVec.rotateRight {a} {r}"), f"(Scalar.extractStep {g} {op}).trans ({proof})"


def _variable(tag, f, ctor, g, read):
    sf, rm, rn, _ = f
    width = 64 if sf else 32
    kind = tag[:3]
    x = _narrow(sf, read(rn))
    count = f"(BitVec.toNat {_narrow(sf, read(rm))} % {width})"
    term = {"lsl": f"{x} <<< {count}", "lsr": f"{x} >>> {count}",
            "asr": f"BitVec.sshiftRight {x} {count}",
            "ror": f"BitVec.rotateRight {x} {count}"}[kind]
    op = f"(VariableShift.{tag.capitalize()}.operands {ctor})"
    step = f"Scalar.variableStep {g} .ShiftType_{kind.upper()} {op}"
    proof = (f"Scalar.{kind}Value (IsaWitness.Release.Export.KitL1.rd{width}G {rn} {g}) "
             f"((IsaWitness.Release.Export.KitL1.rd{width}G {rm} {g}).toNat % {width})")
    if kind == "ror":
        proof += " (Nat.mod_lt _ (by decide))"
    if not sf:
        proof = f"congrArg (BitVec.setWidth 64) ({proof})"
    return _wide(sf, term), f"({step}).trans ({proof})"


# The source bytes of REV16, by their lowest bit, from the high end of the result to the low end.
REV16 = (48, 56, 32, 40, 16, 24, 0, 8)
REV16_END = "extractLsb' 8 8 :)"  # Only the value of a REV16 has this text.


def _reverse16(f, g, read):
    """The bytes are written out, because the author's file may not know a name from the library."""
    sf, rn, _ = f
    source = f"({read(rn)})" if sf else f"(BitVec.setWidth 32 {read(rn)})"
    value = " ++ ".join(f"{source}.extractLsb' {at} 8" for at in REV16 if sf or at < 32)
    return f"BitVec.setWidth 64 ({value} :)", f"Scalar.reverse16{'X' if sf else 'W'} {g} {rn}"


def operation(i, row, g, values):
    def read(reg):
        if reg == 31:
            return "0#64"
        if reg not in values:
            raise Gap(i, row.tag, "model", f"unbound register {reg}")
        return values[reg]

    tag, f = row.tag, row.fields
    if tag in FIELDS or tag == "extr":
        try:
            _check_scalar(row)
        except ValueError as exc:
            raise Gap(i, tag, "model", str(exc)) from exc
    ctor = "⟨" + ",".join(map(str, f)) + "⟩"
    wide = "true" if f[0] else "false"
    if tag == "ubfm" and (f[3] == (63 if f[0] else 31) or f[3] + 1 == f[2]):
        return _shift(g, f, ctor, read(f[4]))
    if tag in FIELDS:
        return _field(tag, f, ctor, g, read)
    if tag == "extr":
        return _extract(f, ctor, g, read)
    if tag == "rbit":
        src = read(f[1])
        op = f"(Reversal.Rbit.operands {ctor})"
        machine = f"Reversal.Bit.result {op} (IsaWitness.Release.Export.KitL1.onGpr {g})"

        def reverse(v):
            if f[0]:
                return f"BitVec.reverse {v}"
            return f"BitVec.setWidth 64 (BitVec.reverse (BitVec.setWidth 32 {v}))"

        raw = reverse("0#64" if f[1] == 31 else f"{g}[{f[1]}]")
        return reverse(src), f"(show {machine} = {raw} by rfl)"
    if tag == "rev":
        return (f"Scalar.reverseValue {wide} {read(f[2])}",
                f"Scalar.reverseStep {g} {wide} {f[2]}")
    if tag == "rev16":
        return _reverse16(f, g, read)
    if tag in SHIFTS:
        return _variable(tag, f, ctor, g, read)
    raise Gap(i, tag, "model", "not a bitfield, extract, reversal or variable shift")
