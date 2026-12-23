# SPDX-License-Identifier: Apache-2.0
"""Substitute the scalar operands of bitfields, extracts, swaps and shifts."""
from .compose import Gap

FIELDS = ("ubfm", "sbfm", "bfm")
SHIFTS = ("lslv", "lsrv", "asrv", "rorv")
TAGS = (*FIELDS, "extr", "rev", "rbit", *SHIFTS)


def _shift(g, f, ctor, src):
    sf, _, r, s, rn, rd = f
    bits = 64 if sf else 32
    left = s != bits - 1
    shift = bits - r if left else r
    value = src if sf else f"(WordResult.low {src})"
    if shift:
        value = f"({value} {'<<<' if left else '>>>'} ({shift} : Nat))"
    if not sf:
        value = f"BitVec.setWidth 64 {value}"
    x = f"({ctor} : MaskImmediate.Fields)"
    masks = f"((Bitfield.masks {x}).get (by decide +kernel))"
    args = (f"(KitL1.operandG {bits} {rn} {g}) (KitL1.operandG {bits} {rd} {g}) "
            f"{masks}.1 {masks}.2 {r} {s} {str(left).lower()}")
    rotation = "rfl" if r else "(by simp [IsaWitness.ModelIface.Model.ROR])"
    proof = (f"congrArg (BitVec.setWidth 64) (Scalar.shiftAlias {args} (by decide) "
             f"{rotation} (by apply BitVec.eq_of_toNat_eq; decide +kernel))")
    return value, proof


def operation(i, row, g, values):
    def read(reg):
        if reg == 31:
            return "0#64"
        if reg not in values:
            raise Gap(i, row.tag, "model", f"unbound register {reg}")
        return values[reg]

    tag, f = row.tag, row.fields
    ctor = "⟨" + ",".join(map(str, f)) + "⟩"
    wide = "true" if f[0] else "false"
    if tag == "ubfm" and (f[3] == (63 if f[0] else 31) or f[3] + 1 == f[2]):
        return _shift(g, f, ctor, read(f[4]))
    if tag in FIELDS:
        extend = "true" if tag == "sbfm" else "false"
        clear = "false" if tag == "bfm" else "true"
        args = f"{extend} {clear} {ctor} (by decide +kernel)"
        dst = read(f[-1]) if tag == "bfm" else "0#64"
        return (f"Scalar.fieldValue {args} {dst} {read(f[-2])}",
                f"Scalar.fieldStep {g} {args}")
    if tag == "extr":
        op = f"(Extract.Extr.operands {ctor})"
        return (f"Scalar.extractValue {op} {read(f[4])} {read(f[2])}",
                f"Scalar.extractStep {g} {op}")
    if tag == "rbit":
        src = read(f[1])
        op = f"(Reversal.Rbit.operands {ctor})"
        machine = f"Reversal.Bit.result {op} (KitL1.onGpr {g})"

        def reverse(v):
            if f[0]:
                return f"BitVec.reverse {v}"
            return f"BitVec.setWidth 64 (BitVec.reverse (WordResult.low {v}))"

        raw = reverse("0#64" if f[1] == 31 else f"{g}[{f[1]}]")
        return reverse(src), f"(show {machine} = {raw} by rfl)"
    if tag == "rev":
        return (f"Scalar.reverseValue {wide} {read(f[2])}",
                f"Scalar.reverseStep {g} {wide} {f[2]}")
    if tag in SHIFTS:
        kind = ".ShiftType_" + tag[:3].upper()
        op = f"(VariableShift.{tag.capitalize()}.operands {ctor})"
        return (f"Scalar.variableValue {kind} {wide} {read(f[2])} {read(f[1])}",
                f"Scalar.variableStep {g} {kind} {op}")
    raise Gap(i, tag, "model", "not a bitfield, extract, reversal or variable shift")
