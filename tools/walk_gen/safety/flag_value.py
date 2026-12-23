# SPDX-License-Identifier: Apache-2.0
"""Operand reductions for arithmetic and selects reading concrete NZCV."""
from ..emit_block import _fields_ctor
from .compose import Gap
from . import scalar_value as sv


_SELECT = {"csel": ("false", "false"), "csinc": ("true", "false"),
           "csinv": ("false", "true"), "csneg": ("true", "true")}


def _reduce(i, row, g, values, flags, sp, pc, component):
    t, f = row.tag, row.fields
    if not flags:
        raise Gap(i, t, "model", "expected concrete NZCV")
    if pc is None:
        pc = f"(site img {i})"
    wide = "true" if f[0] else "false"
    ops = f"{t.capitalize()}.operands ({_fields_ctor(row)})"

    def source(r):
        if r == 31:
            return "0#64"
        if r not in values:
            raise Gap(i, t, "model", f"undeclared register {r}")
        return values[r]

    if t in ("adc", "adcs", "sbc", "sbcs"):
        _, rm, rn, _ = f
        sub = "true" if t.startswith("sbc") else "false"
        expr = f"FlagValue.carry {wide} {sub} {source(rn)} {source(rm)} {flags}"
        eq = f"FlagValue.carry_eq {g} {sub} (AddSubCarry.{ops}) {flags}"
        return f"({expr}).{component}", f"congrArg Prod.{'fst' if component == 1 else 'snd'} ({eq})"
    if t in _SELECT:
        _, rm, cond, rn, _ = f
        inc, inv = _SELECT[t]
        return (f"FlagValue.choose {wide} {inc} {inv} {cond}#4 {flags} {source(rn)} {source(rm)}",
                f"FlagValue.select_eq {g} {pc} {sp} {inc} {inv} (Conditional.{ops}) {flags}")
    raise Gap(i, t, "model", "expected carry or conditional select")


_ARITH = {"addsImm", "subsImm", "addsShift", "subsShift"}
_PRODUCERS = _ARITH | {"andsImm", "andsShift", "bicsShift", "addsExtend", "subsExtend"}


def condition(cond, flags):
    """Test the encoded condition, including the inverted encoding of aliases."""
    if not flags or not isinstance(cond, int) or not 0 <= cond < 16:
        raise ValueError("expected a 4-bit condition and concrete NZCV")
    return f"condHolds {cond}#4 {flags}"


def operation(i, row, g, values, *, flags, sp="s.regs.SP_EL0", pc=None):
    """Reduce the destination register using the same operands as nzcv."""
    if row.tag in _ARITH:
        return sv.arithmetic(row, g, values, pc or f"(site img {i})", sp)
    if row.tag in ("subsExtend", "addsExtend"):
        return sv.extended(row, g, values, sp)
    if row.tag == "andsImm":
        return sv.logical_immediate(row, g, values)
    if row.tag in ("andsShift", "bicsShift"):
        return sv.logical_shift(row, g, values)
    return _reduce(i, row, g, values, flags, sp, pc, 1)


def _left(v, rn, sf, sp):
    if rn == 31:
        return sp if sf else f"(BitVec.setWidth 32 {sp})"
    return sv._read(v, rn, sf)


def nzcv(i, row, g, values, *, flags, sp="s.regs.SP_EL0", pc=None):
    """Return the flags before widening a W result or discarding a ZR write."""
    t, f = row.tag, row.fields
    if t in ("adcs", "sbcs"):
        return _reduce(i, row, g, values, flags, sp, pc, 2)
    if t not in _PRODUCERS:
        raise Gap(i, t, "model", "expected an operation writing NZCV")
    sf = f[0]
    width = 64 if sf else 32
    sub = "true" if t.startswith("sub") else "false"
    ctor = sv._fields(f)
    if t == "andsImm":
        _, n, r, s, rn, _ = f
        mask = f"{sv.mask_value(sf, n, r, s)}#{width}"
        operand = f"((LogicalImm.masks ({ctor} : MaskImmediate.Fields)).get (by decide +kernel)).1"
        machine = f"LogicalImm.flags (KitL1.logicalImmG .LogicalOp_AND {rn} {operand} {g})"

        def expr(v):
            return f"FlagValue.logical ({sv._read(v, rn, sf)} &&& {mask})"

        proof = (f"rw [show Eq (α := BitVec {width}) {operand} {mask} by "
                 "apply BitVec.eq_of_toNat_eq; decide +kernel] <;> rfl")
        return sv._equation(g, machine, expr, values, [rn], proof)
    if t.endswith("Imm"):
        _, _, rn, imm, sh = f
        pc = pc or f"(site img {i})"
        machine = f"(KitL1.addSubImmU {sub} {ctor} (snapRegs {pc} {g} {sp} 0#4)).2"

        def expr(v):
            return f"FlagValue.arithmetic {sub} {_left(v, rn, sf, sp)} {imm << (12*sh)}#{width}"

        return sv._equation(g, machine, expr, values, [rn])
    if t in ("subsExtend", "addsExtend"):
        _, rm, option, shift, rn, _ = f
        form = "Adds" if t == "addsExtend" else "Subs"
        machine = f"(extendedValue {sub} (AddSubExtend.{form}.operands {ctor}) {g} {sp}).2"

        def expr(v):
            rhs = f"(AddSubExtend.regValue (AddSubExtend.kind {option}) {shift} {sv._read(v, rm, sf)})"
            return f"FlagValue.arithmetic {sub} {_left(v, rn, sf, sp)} {rhs}"

        return sv._equation(g, machine, expr, values, [rn, rm])

    _, kind, rm, amount, rn, _ = f
    if t in ("andsShift", "bicsShift"):
        form, inv = ("Bics", "true") if t == "bicsShift" else ("Ands", "false")
        machine = (f"(LogicalShift.result .LogicalOp_AND {inv} "
                   f"(LogicalShift.{form}.operands {ctor}) (KitL1.onGpr {g})).2")
    else:
        machine = f"(AddSubShift.result true {sub} {ctor} (KitL1.onGpr {g})).2"

    def expr(v, explicit=False):
        left = sv._read(v, rn, sf)
        right = sv._shift(sv._read(v, rm, sf), kind, amount, explicit=explicit)
        if t in ("andsShift", "bicsShift"):
            if t == "bicsShift":
                right = f"~~~{right}"
            return f"FlagValue.logical ({left} &&& {right})"
        return f"FlagValue.arithmetic {sub} {left} {right}"

    proof = "rfl"
    if not amount and kind < 3:
        raw = expr({r: f"{g}[{r}]" for r in (rn, rm)}, True)
        proof = f"change {raw} = _; rw [BitVec.{sv._ZERO[kind]}]"
    return sv._equation(g, machine, expr, values, [rn, rm], proof)
