# SPDX-License-Identifier: Apache-2.0
"""Reduce scalar instruction operands to expressions over incoming values."""
from ..ct1 import decode_bitmasks_valid
from .compose import Gap


def mask_value(sf, n, r, s):
    """Rotate one run of ones inside its element, then repeat across the word."""
    if not decode_bitmasks_valid(n, s, bool(sf)):
        raise ValueError("reserved logical immediate")
    bits = 1 << (((n << 6) | (63 ^ s)).bit_length() - 1)
    ones = (1 << (s % bits + 1)) - 1
    rot = r % bits
    elem = ((ones >> rot) | (ones << (bits - rot))) & ((1 << bits) - 1)
    return sum(elem << k for k in range(0, 64 if sf else 32, bits))


def _read(values, r, sf):
    if r == 31:
        return "0#64" if sf else "0#32"
    return values[r] if sf else f"(BitVec.setWidth 32 {values[r]})"


def _extend(sf, term):
    return term if sf else f"BitVec.setWidth 64 ({term})"


_ZERO = ("shiftLeft_zero", "shiftLeft_zero", "sshiftRight_zero")


def _shift(x, kind, amount, *, explicit=False):
    if not amount and not explicit:
        return x
    # The model reduces a zero-distance LSR to the same term as LSL 0.
    if not amount and kind == 1:
        kind = 0
    n = f"({amount} : Nat)"
    return (f"({x} <<< {n})", f"({x} >>> {n})", f"(BitVec.sshiftRight {x} {n})",
            f"(BitVec.rotateRight {x} {n})")[kind]


def _fields(f):
    return "⟨" + ",".join(map(str, f)) + "⟩"


def _equation(g, machine, expression, values, sources, proof="rfl"):
    raw = expression({r: f"{g}[{r}]" for r in sources})
    return expression(values), f"(show {machine} = {raw} by {proof})"


def wide(i, row, g, values):
    sf, hw, imm, rd = row.fields
    if not sf and hw >= 2:
        raise Gap(i, row.tag, "model", "wide move exceeds 32-bit destination")
    op = row.tag[-1].upper()
    bits = 64 if sf else 32
    value = imm << (16 * hw)
    machine = f"IsaWitness.Release.Export.KitL1.moveWideG .MoveWideOp_{op} {_fields(row.fields)} {g}"
    if op == "K":
        def expr(v):
            src = _read(v, rd, sf)
            return _extend(sf, f"Sail.BitVec.updateSubrange {src} {16*hw+15} {16*hw} {imm}#16")
        return _equation(g, machine, expr, values, [rd])
    if op == "N":
        value ^= (1 << bits) - 1
    closed = f"IsaWitness.Release.Export.KitL1.moveWideG .MoveWideOp_{op} {_fields((sf, hw, imm, 0))} (Vector.replicate 31 0)"
    return f"{value}#64", f"(show {machine} = {value}#64 by change {closed} = {value}#64; decide +kernel)"


def logical_immediate(row, g, values):
    sf, n, r, s, rn, _ = row.fields
    mask = mask_value(sf, n, r, s)
    op = row.tag[:3].upper()
    symbol = {"AND": "&&&", "ORR": "|||", "EOR": "^^^"}[op]
    operand = f"((LogicalImm.masks ({_fields(row.fields)} : MaskImmediate.Fields)).get (by decide +kernel)).1"
    machine = f"Sail.BitVec.zeroExtend (IsaWitness.Release.Export.KitL1.logicalImmG .LogicalOp_{op} {rn} {operand} {g}) 64"

    def expr(v):
        return _extend(sf, f"{_read(v, rn, sf)} {symbol} {mask}#{64 if sf else 32}")
    proof = f"rw [show Eq (α := BitVec {64 if sf else 32}) {operand} {mask}#{64 if sf else 32} by apply BitVec.eq_of_toNat_eq; decide +kernel] <;> rfl"
    return _equation(g, machine, expr, values, [rn], proof)


def logical_shift(row, g, values):
    sf, shift, rm, amount, rn, rd = row.fields
    name, op, inv, symbol = {
        "andShift": ("And", "AND", "false", "&&&"), "orr": ("Orr", "ORR", "false", "|||"),
        "eorShift": ("Eor", "EOR", "false", "^^^"), "eonShift": ("Eon", "EOR", "true", "^^^ ~~~"),
        "bic": ("Bic", "AND", "true", "&&& ~~~"),
        "bicsShift": ("Bics", "AND", "true", "&&& ~~~"),
        "orn": ("Orn", "ORR", "true", "||| ~~~"), "andsShift": ("Ands", "AND", "false", "&&&"),
    }[row.tag]
    machine = (f"(LogicalShift.result .LogicalOp_{op} {inv} "
               f"(LogicalShift.{name}.operands {_fields(row.fields)}) (IsaWitness.Release.Export.KitL1.onGpr r)).1")

    def expr(v, explicit=False):
        left = _read(v, rn, sf)
        right = _shift(_read(v, rm, sf), shift, amount, explicit=explicit)
        return _extend(sf, f"{left} {symbol} {right}")

    proof = "rfl"
    if not amount and shift < 3:
        raw = expr({n: f"r[{n}]" for n in (rn, rm)}, True)
        proof = f"change {raw} = _; rw [BitVec.{_ZERO[shift]}]"
    # Proved for any registers r: with a state of several steps in place of r, Lean unfolds all of it.
    raw = expr({n: f"r[{n}]" for n in (rn, rm)})
    return expr(values), f"((show ∀ r : Vector (BitVec 64) 31, {machine} = {raw} by intro r; {proof}) {g})"


def arithmetic(row, g, values, pc, sp):
    t, f = row.tag, row.fields
    sf, sub = f[0], t.startswith("sub")
    w = 64 if sf else 32
    op, flag = ("-", "true") if sub else ("+", "false")
    if t.endswith("Imm"):
        _, rd, rn, imm, sh = f
        machine = f"(IsaWitness.Release.Export.KitL1.addSubImmU {flag} {_fields(f)} (snapRegs {pc} {g} {sp} 0#4)).1"

        def expr(v):
            x = _read(v, rn, sf) if rn < 31 else sp if sf else f"BitVec.setWidth 32 {sp}"
            return _extend(sf, f"{x} {op} {imm << (12*sh)}#{w}")
        proof = f"rw [IsaWitness.Release.Export.KitL1.addSubImmU_val{w} _ _ _ (by decide)] <;> rfl"
        return _equation(g, machine, expr, values, [rn], proof)
    _, kind, rm, amount, rn, _ = f
    sets = "true" if t in ("addsShift", "subsShift") else "false"
    machine = f"(AddSubShift.result {sets} {flag} {_fields(f)} (IsaWitness.Release.Export.KitL1.onGpr {g})).1"

    def expr(v):
        return _extend(sf, f"{_read(v, rn, sf)} {op} {_shift(_read(v, rm, sf), kind, amount)}")

    x = f"(IsaWitness.Release.Export.KitL1.rd{w}G {rn} {g})"
    y = _shift(f"(IsaWitness.Release.Export.KitL1.rd{w}G {rm} {g})", kind, amount, explicit=True)
    value = f"(ArmFull.Functions.AddWithCarry {x} (AddSubImm.opnd2 {flag} {y}) (AddSubImm.cin {flag})).1"
    zero = f", BitVec.{_ZERO[kind]}" if not amount else ""
    proof = (f"change {_extend(sf, value)} = _; "
             f"rw [IsaWitness.Release.Export.KitL1.awc_{'sub' if sub else 'add'}{w}{zero}] <;> rfl")
    return _equation(g, machine, expr, values, [rn, rm], proof)


def address(row, g, values, pc, sp):
    lo, hi, _ = row.fields
    page = row.tag == "adrp"
    operands = f"(AddressRelative.{row.tag.capitalize()}.operands {_fields(row.fields)})"
    machine = f"IsaWitness.Release.Export.KitL1.addrRelU {str(page).lower()} {operands} (snapRegs {pc} {g} {sp} 0#4)"
    base = f"(Sail.BitVec.updateSubrange {pc} 11 0 0#12)" if page else pc
    offset = (hi << 2) | lo
    if offset >= 1 << 20:
        offset -= 1 << 21
    displacement = (offset << (12 if page else 0)) % (1 << 64)
    return _equation(g, machine, lambda _: f"{base} + {displacement}#64", values, [])


def multiply(row, g, values):
    tag, f = row.tag, row.fields
    name = f"Multiply.{tag.capitalize()}"
    machine = f"mulVal ({name}.op {_fields(f)}) ({name}.operands {_fields(f)}) {g}"
    high = tag in ("umulh", "smulh")
    wide = tag not in ("madd", "msub") or f[0]
    full = high or (tag in ("madd", "msub") and wide)
    rm, rn = f[0] if high else f[-4], f[-2]
    ra = 31 if high else f[-3]

    def expr(v):
        def integer(r, sf):
            x = _read(v, r, sf)
            if tag in ("smaddl", "smulh"):
                return f"(BitVec.toInt {x})"
            return f"(BitVec.toNat {x} : Int)"

        product = f"{integer(rn, full)} * {integer(rm, full)}"
        if high:
            return f"ArmFull.Functions.integer_subrange ({product}) 127 64"
        op = "-" if tag == "msub" else "+"
        total = f"{integer(ra, wide)} {op} {product}"
        return _extend(wide, f"ArmFull.Functions.integer_subrange ({total}) {63 if wide else 31} 0")
    return _equation(g, machine, expr, values, [rn, rm, ra])


def divide(row, g, values):
    """`x / y` for UDIV, `x.sdiv y` for SDIV. By 0 both give 0, and the smallest number `sdiv` -1 is itself."""
    sf, rm, rn, _ = row.fields
    signed = row.tag == "sdiv"
    machine = (f"CertiFFI.Card.Walk.Divide.value {str(not signed).lower()} "
               f"(Divide.{row.tag.capitalize()}.operands {_fields(row.fields)}) {g}")

    def expr(v):
        x, y = _read(v, rn, sf), _read(v, rm, sf)
        return _extend(sf, f"BitVec.sdiv ({x}) ({y})" if signed else f"{x} / {y}")
    return _equation(g, machine, expr, values, [rn, rm])


# Bits kept by each extension option, and whether it repeats the sign.
_KEEP = ((8, False), (16, False), (32, False), (64, False),
         (8, True), (16, True), (32, True), (64, True))


def extension(x, sf, option, shift):
    """An extended register operand, without the option encoding."""
    w = 64 if sf else 32
    keep, signed = _KEEP[option]
    if keep < w:
        x = f"(BitVec.{'signExtend' if signed else 'setWidth'} {w} (BitVec.setWidth {keep} {x}))"
    return f"({x} <<< ({shift} : Nat))" if shift else x


def extension_rule(sf, option):
    keep, signed = _KEEP[option]
    if keep < (64 if sf else 32):
        name = ("sxt" if signed else "uxt") + {8: "b", 16: "h", 32: "w"}[keep]
        width = "" if keep == 32 else "(.inr rfl) " if sf else "(.inl rfl) "
        home = "IsaWitness.Release.Export.Entry.CallSafety." if name == "uxtw" else ""
        return f"{home}CompareValue.{name} {width}(by decide)"
    return f"CompareValue.lsl{'X' if sf else 'W'} (by decide) _ {option} (by decide)"


def extended(row, g, values, sp):
    sf, rm, option, shift, rn, _ = row.fields
    sub = row.tag in ("subExtend", "subsExtend")
    flag, op = ("true", "-") if sub else ("false", "+")
    w = 64 if sf else 32
    form = {"addExtend": "Add", "addsExtend": "Adds",
            "subExtend": "Sub", "subsExtend": "Subs"}[row.tag]
    operands = f"(AddSubExtend.{form}.operands {_fields(row.fields)})"
    machine = f"(extendedValue {flag} {operands} {g} {sp}).1"

    def left(v):
        if rn == 31:
            return sp if sf else f"(BitVec.setWidth 32 {sp})"
        return _read(v, rn, sf)

    def right(v):
        return extension(_read(v, rm, sf), sf, option, shift)

    def expr(v):
        return _extend(sf, f"{left(v)} {op} {right(v)}")

    raw = {r: f"{g}[{r}]" for r in (rn, rm)}
    coded = f"(AddSubExtend.regValue (AddSubExtend.kind {option}) {shift} {_read(raw, rm, sf)})"
    value = (f"(ArmFull.Functions.AddWithCarry {left(raw)} "
             f"(AddSubImm.opnd2 {flag} {coded}) (AddSubImm.cin {flag})).1")
    zero = "" if shift else ", BitVec.shiftLeft_zero"
    proof = (f"change {_extend(sf, value)} = _; "
             f"rw [IsaWitness.Release.Export.KitL1.awc_{'sub' if sub else 'add'}{w}, {extension_rule(sf, option)}{zero}]")
    return _equation(g, machine, expr, values, [rn, rm], proof)
