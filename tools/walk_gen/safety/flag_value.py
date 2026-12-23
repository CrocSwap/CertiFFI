# SPDX-License-Identifier: Apache-2.0
"""Operand reductions for arithmetic and selects reading concrete NZCV."""
from ..emit_block import _fields_ctor
from .compose import Gap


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


def operation(i, row, g, values, *, flags, sp="s.regs.SP_EL0", pc=None):
    """Reduce the destination register. The caller binds each operand and flags."""
    return _reduce(i, row, g, values, flags, sp, pc, 1)


def nzcv(i, row, g, values, *, flags, sp="s.regs.SP_EL0", pc=None):
    """Reduce the updated flags for the two carry operations that set them."""
    if row.tag not in ("adcs", "sbcs"):
        raise Gap(i, row.tag, "model", "expected a carry operation writing NZCV")
    return _reduce(i, row, g, values, flags, sp, pc, 2)
