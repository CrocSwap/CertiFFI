# SPDX-License-Identifier: Apache-2.0
"""Operand reductions for arithmetic and selects reading concrete NZCV."""
from ..emit_block import _fields_ctor
from .compose import Gap
from . import scalar_value as sv


SELECT = {"csel": ("false", "false"), "csinc": ("true", "false"),
           "csinv": ("false", "true"), "csneg": ("true", "true")}


# These leave a comparison under a condition in the flags. The kernel must not compute it: it runs out of memory.
# So prove what the state holds and read the flags from that proof.
CONDITIONAL = ("ccmpImm", "ccmnImm", "ccmpReg")


def read_back(held):
    """The flags read with getD, from a proof that the state holds them."""
    return f"(congrArg (fun o => Option.getD o 0#4) {held}).trans Option.getD_some"


def still_held(i, state, flags):
    """After a step that only reads the flags. It stores them again, read with getD."""
    return f"have held{i} : {state}.fl = some {flags} := (show {state}.fl = some _ from rfl).trans (congrArg some incoming{i})"


def stored(i, state):
    """The state holds the flags that getD reads from it."""
    return f"""  have stored{i} := (show {state}.fl = some _ from rfl)
  have flags{i} : {state}.fl = some ({state}.fl.getD 0#4) :=
    stored{i}.trans ((congrArg (fun o => some (Option.getD o 0#4)) stored{i}).trans (congrArg some Option.getD_some)).symm
"""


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
    if t in SELECT:
        _, rm, cond, rn, _ = f
        inc, inv = SELECT[t]
        return (f"FlagValue.choose {wide} {inc} {inv} {cond}#4 {flags} {source(rn)} {source(rm)}",
                f"FlagValue.select_eq {g} {pc} {sp} {inc} {inv} (Conditional.{ops}) {flags}")
    raise Gap(i, t, "model", "expected carry or conditional select")


_ARITH = {"addsImm", "subsImm", "addsShift", "subsShift"}
_PRODUCERS = _ARITH | {"andsImm", "andsShift", "bicsShift", "addsExtend", "subsExtend"}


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


def _conditional(i, row, g, values, flags, sp, pc):
    """Compare under a condition, or install the encoded flags."""
    t, (sf, rhs, cond, rn, fallback) = row.tag, row.fields
    if not flags:
        raise Gap(i, t, "model", "expected concrete NZCV")
    imm, sub = str(t != "ccmpReg").lower(), str(t != "ccmnImm").lower()
    ops = f"(Conditional.{t[0].upper() + t[1:]}.operands {sv._fields(row.fields)})"
    machine = f"compareU {imm} {sub} {ops} (snapRegs {pc} {g} {sp} {flags})"

    def expr(v):
        right = f"{rhs}#{64 if sf else 32}" if t != "ccmpReg" else sv._read(v, rhs, sf)
        return (f"(if condHolds {cond}#4 {flags} then FlagValue.arithmetic {sub} "
                f"{sv._read(v, rn, sf)} {right} else {fallback}#4)")

    sources = [rn] if t != "ccmpReg" else [rn, rhs]
    return sv._equation(g, machine, expr, values, sources,
                        f"exact CompareValue.compare_eq {g} {pc} {sp} {imm} {sub} {ops} {flags}")


def nzcv(i, row, g, values, *, flags, sp="s.regs.SP_EL0", pc=None):
    """Return the flags before widening a W result or discarding a ZR write."""
    t, f = row.tag, row.fields
    if t in ("adcs", "sbcs"):
        return _reduce(i, row, g, values, flags, sp, pc, 2)
    if t in ("ccmpImm", "ccmnImm", "ccmpReg"):
        return _conditional(i, row, g, values, flags, sp, pc or f"(site img {i})")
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
        machine = f"LogicalImm.flags (IsaWitness.Release.Export.KitL1.logicalImmG .LogicalOp_AND {rn} {operand} {g})"

        def expr(v):
            return f"FlagValue.logical ({sv._read(v, rn, sf)} &&& {mask})"

        proof = (f"rw [show Eq (α := BitVec {width}) {operand} {mask} by "
                 "apply BitVec.eq_of_toNat_eq; decide +kernel] <;> rfl")
        return sv._equation(g, machine, expr, values, [rn], proof)
    if t.endswith("Imm"):
        _, _, rn, imm, sh = f
        pc = pc or f"(site img {i})"
        machine = f"(IsaWitness.Release.Export.KitL1.addSubImmU {sub} {ctor} (snapRegs {pc} {g} {sp} 0#4)).2"

        def expr(v):
            return f"FlagValue.arithmetic {sub} {_left(v, rn, sf, sp)} {imm << (12*sh)}#{width}"

        return sv._equation(g, machine, expr, values, [rn])
    if t in ("subsExtend", "addsExtend"):
        _, rm, option, shift, rn, _ = f
        form = "Adds" if t == "addsExtend" else "Subs"
        machine = f"(extendedValue {sub} (AddSubExtend.{form}.operands {ctor}) {g} {sp}).2"

        def expr(v):
            rhs = sv.extension(sv._read(v, rm, sf), sf, option, shift)
            return f"FlagValue.arithmetic {sub} {_left(v, rn, sf, sp)} {rhs}"

        raw = {r: f"{g}[{r}]" for r in (rn, rm)}
        coded = f"(AddSubExtend.regValue (AddSubExtend.kind {option}) {shift} {sv._read(raw, rm, sf)})"
        zero = "" if shift else ", BitVec.shiftLeft_zero"
        proof = (f"change FlagValue.arithmetic {sub} {_left(raw, rn, sf, sp)} {coded} = _; "
                 f"rw [{sv.extension_rule(sf, option)}{zero}]")
        return sv._equation(g, machine, expr, values, [rn, rm], proof)

    _, kind, rm, amount, rn, _ = f
    if t in ("andsShift", "bicsShift"):
        form, inv = ("Bics", "true") if t == "bicsShift" else ("Ands", "false")
        machine = (f"(LogicalShift.result .LogicalOp_AND {inv} "
                   f"(LogicalShift.{form}.operands {ctor}) (IsaWitness.Release.Export.KitL1.onGpr {g})).2")
    else:
        machine = f"(AddSubShift.result true {sub} {ctor} (IsaWitness.Release.Export.KitL1.onGpr {g})).2"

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
