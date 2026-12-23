# SPDX-License-Identifier: Apache-2.0
"""State a condition code as a relation between the compared values.

A producer of NZCV is remembered with its operands. A later select, conditional
comparison, carry input or branch then reads an ordinary proposition, for example
`x1 ≤ x0` for CMP X0, X1 followed by LS. The equalities are the lemmas of
CallSafety/CompareValue.lean. A combination without a lemma is refused.
"""
from dataclasses import dataclass
import re

from .compose import Gap
from . import scalar_value as sv

NAMES = ("eq", "ne", "hs", "lo", "mi", "pl", "vs", "vc", "hi", "ls", "ge", "lt", "gt", "le")

# Statements over the operands a and b. {r} is a - b, a + b or the tested value.
_SUB = dict(
    eq="{a} = {b}", ne="{a} ≠ {b}", hs="{b} ≤ {a}", lo="{a} < {b}",
    mi="({a} - {b}).toInt < 0", pl="0 ≤ ({a} - {b}).toInt",
    vs="BitVec.ssubOverflow {a} {b} = true", vc="¬BitVec.ssubOverflow {a} {b} = true",
    hi="{b} < {a}", ls="{a} ≤ {b}", ge="{b}.toInt ≤ {a}.toInt", lt="{a}.toInt < {b}.toInt",
    gt="{b}.toInt < {a}.toInt", le="{a}.toInt ≤ {b}.toInt")
_ADD = dict(
    eq="{a} + {b} = 0", ne="{a} + {b} ≠ 0", hs="{a} + {b} < {a}", lo="{a} ≤ {a} + {b}",
    mi="({a} + {b}).toInt < 0", pl="0 ≤ ({a} + {b}).toInt",
    vs="BitVec.saddOverflow {a} {b} = true", vc="¬BitVec.saddOverflow {a} {b} = true",
    hi="{a} + {b} < {a} ∧ {a} + {b} ≠ 0", ls="{a} ≤ {a} + {b} ∨ {a} + {b} = 0",
    ge="0 ≤ {a}.toInt + {b}.toInt", lt="{a}.toInt + {b}.toInt < 0",
    gt="0 < {a}.toInt + {b}.toInt", le="{a}.toInt + {b}.toInt ≤ 0")
_AND = dict(
    eq="{a} = 0", ne="{a} ≠ 0", hs="False", lo="True", mi="{a}.toInt < 0", pl="0 ≤ {a}.toInt",
    vs="False", vc="True", hi="False", ls="True", ge="0 ≤ {a}.toInt", lt="{a}.toInt < 0",
    gt="0 < {a}.toInt", le="{a}.toInt ≤ 0")
_ADC = dict(
    eq="{a} + {b} + {q} = 0", ne="{a} + {b} + {q} ≠ 0", hs="2^{w} ≤ {a}.toNat + {b}.toNat + {q}",
    lo="{a}.toNat + {b}.toNat + {q} < 2^{w}", mi="({a} + {b} + {q}).toInt < 0",
    pl="0 ≤ ({a} + {b} + {q}).toInt", ge="0 ≤ {a}.toInt + {b}.toInt + {q}",
    lt="{a}.toInt + {b}.toInt + {q} < 0")
_SBC = dict(
    eq="{a} - {b} - {q} = 0", ne="{a} - {b} - {q} ≠ 0", hs="{b}.toNat + {q} ≤ {a}.toNat",
    lo="{a}.toNat < {b}.toNat + {q}", mi="({a} - {b} - {q}).toInt < 0",
    pl="0 ≤ ({a} - {b} - {q}).toInt", ge="{b}.toInt + {q} ≤ {a}.toInt",
    lt="{a}.toInt < {b}.toInt + {q}")
_TABLES = {"sub": _SUB, "add": _ADD, "and": _AND, "adc": _ADC, "sbc": _SBC}


def holds(cond, nzcv):
    """Decide a condition on constant flags."""
    n, z, c, v = ((nzcv >> k) & 1 for k in (3, 2, 1, 0))
    if cond >= 14:
        return True
    base = (z, c, n, v, c and not z, n == v, not z and n == v)[cond >> 1]
    return bool(base) != bool(cond & 1)


def _state(form, **operands):
    """Fill in a statement. A literal needs parentheses before a projection."""
    return re.sub(r"\b(\d+#\d+)\.", r"(\1).", form.format(**operands))


def _width(sf):
    return "(.inr rfl)" if sf else "(.inl rfl)"


@dataclass(frozen=True)
class Flags:
    """Operands of the instruction at word that wrote NZCV."""
    word: int
    tag: str
    kind: str
    wide: bool
    a: str = ""
    b: str = ""
    carry: str = ""
    negated: str = ""
    link: str = ""

    def condition(self, cond):
        """The proposition and a proof that the condition code decides it."""
        if cond >= 14:
            return "True", f"(CompareValue.always _).{cond - 13}"
        name = NAMES[cond]
        form = _TABLES[self.kind].get(name)
        if form is None:
            raise Gap(self.word, self.tag, "condition",
                      f"no value form of condition {name.upper()} after this instruction")
        hw = _width(self.wide)
        if self.negated:
            prop = _state(_SUB[name], a=self.a, b=self.negated)
            return prop, (f"(congrArg (condHolds {cond}#4) (CompareValue.negate {hw} {self.a} {self.b} "
                          f"{self.negated} (by decide))).trans "
                          f"(CompareValue.sub_{name} {hw} {self.a} {self.negated})")
        one = "(1 : Int)" if name in ("ge", "lt") else "1"
        q = f"(if {self.carry} then {one} else 0)"
        prop = _state(form, a=self.a, b=self.b, q=q, w=64 if self.wide else 32)
        args = {"and": self.a, "adc": f"{self.a} {self.b} ({self.carry})",
                "sbc": f"{self.a} {self.b} ({self.carry})"}.get(self.kind, f"{self.a} {self.b}")
        proof = f"CompareValue.{self.kind}_{name} {hw} {args}"
        if self.link:
            proof = f"(congrArg (condHolds {cond}#4) ({self.link})).trans ({proof})"
        return prop, proof


@dataclass(frozen=True)
class Chain:
    """CCMP compares when the first condition holds and installs nzcv otherwise."""
    word: int
    tag: str
    before: object
    cond: int
    arm: Flags
    nzcv: int

    def condition(self, cond):
        if cond >= 14:
            return "True", f"(CompareValue.always _).{cond - 13}"
        if self.cond >= 14:
            raise Gap(self.word, self.tag, "condition", "conditional comparison under condition AL")
        q, second = self.arm.condition(cond)
        if holds(cond, self.nzcv):
            p, first = self.before.condition(self.cond ^ 1)
            return (f"({p}) ∨ ({q})", f"CompareValue.either (CompareValue.inverse ({first}) (by decide)) "
                    f"({second}) (by decide +kernel)")
        p, first = self.before.condition(self.cond)
        return f"({p}) ∧ ({q})", f"CompareValue.both ({first}) ({second}) (by decide +kernel)"


def _constant(value, sf):
    return f"{value % (1 << (64 if sf else 32))}#{64 if sf else 32}"


def _add_sub(i, row, sub, sf, a, b, constant=None, compare=False):
    # CMN with a constant is how compilers write a comparison with a negative one.
    negated = _constant(-constant, sf) if not sub and compare and constant else ""
    return Flags(i, row.tag, "sub" if sub else "add", bool(sf), a, b, negated=negated)


def _full(values, r):
    return "0#64" if r == 31 else values[r]


def producer(i, row, values, before=None):
    """Remember the operands of an instruction that writes NZCV."""
    t, f = row.tag, row.fields
    sf = f[0]
    if t in ("addsImm", "subsImm"):
        _, rd, rn, imm, sh = f
        value = imm << (12 * sh)
        return _add_sub(i, row, t == "subsImm", sf, sv._read(values, rn, sf), _constant(value, sf),
                        value, rd == 31)
    if t in ("addsShift", "subsShift", "andsShift", "bicsShift"):
        _, kind, rm, amount, rn, _ = f
        a, b = sv._read(values, rn, sf), sv._shift(sv._read(values, rm, sf), kind, amount)
        if t in ("andsShift", "bicsShift"):
            if t == "bicsShift":
                b = f"~~~{b}"
            return Flags(i, t, "and", bool(sf), f"({a} &&& {b})")
        return _add_sub(i, row, t == "subsShift", sf, a, b)
    if t in ("addsExtend", "subsExtend"):
        _, rm, option, shift, rn, _ = f
        return _add_sub(i, row, t == "subsExtend", sf, sv._read(values, rn, sf),
                        sv.extension(sv._read(values, rm, sf), sf, option, shift))
    if t == "andsImm":
        _, n, r, s, rn, _ = f
        return Flags(i, t, "and", bool(sf),
                     f"({sv._read(values, rn, sf)} &&& {_constant(sv.mask_value(sf, n, r, s), sf)})")
    if t in ("adcs", "sbcs"):
        _, rm, rn, _ = f
        p, ready = before.condition(3 if t == "sbcs" else 2)
        a, b = (_full(values, r) for r in (rn, rm))
        return Flags(i, t, t[:3], bool(sf), sv._read(values, rn, sf), sv._read(values, rm, sf), p,
                     link=f"congrArg Prod.snd (CompareValue.{t[:3]}{'X' if sf else 'W'} {a} {b} ({ready}))")
    if t in ("ccmpImm", "ccmnImm", "ccmpReg"):
        _, rhs, cond, rn, nzcv = f
        imm = None if t == "ccmpReg" else rhs
        b = sv._read(values, rhs, sf) if imm is None else _constant(rhs, sf)
        arm = _add_sub(i, row, t != "ccmnImm", sf, sv._read(values, rn, sf), b, imm, True)
        return Chain(i, t, before, cond, arm, nzcv)
    raise Gap(i, t, "condition", "no value form of the flags of this instruction")


_ELSE = {"csel": "{b}", "csinc": "{b} + 1", "csinv": "~~~{b}", "csneg": "-{b}"}
_ALIAS = {"csinc": "cinc", "csinv": "cinv", "csneg": "cneg"}
SELECTS = tuple(_ELSE)
CARRIES = ("adc", "adcs", "sbc", "sbcs")


@dataclass(frozen=True)
class Use:
    """An instruction that reads NZCV, over values.

    test proves `condHolds cond flags = decide prop`. rule turns the machine
    expression of the instruction into expr, given the name of that proof.
    """
    expr: str
    cond: int
    prop: str
    proof: str
    rule: str


def use(i, row, values, before):
    t, f = row.tag, row.fields
    sf = f[0]
    size = "X" if sf else "W"

    if t in CARRIES:
        _, rm, rn, _ = f
        cond, op = (3, "-") if t.startswith("sbc") else (2, "+")
        prop, proof = before.condition(cond)
        expr = f"{sv._read(values, rn, sf)} {op} {sv._read(values, rm, sf)} {op} (if {prop} then 1 else 0)"
        return Use(sv._extend(sf, expr), cond, prop, proof,
                   f"congrArg Prod.fst (CompareValue.{t[:3]}{size} {_full(values, rn)} {_full(values, rm)} {{test}})")
    if t not in _ELSE:
        raise Gap(i, t, "condition", "no value form of this use of NZCV")
    _, rm, cond, rn, _ = f
    if t in _ALIAS and rn == rm and cond < 14:
        prop, proof = before.condition(cond ^ 1)
        if rn == 31 and t != "csneg":
            one = "1#64" if t == "csinc" else _constant(-1, 1) if sf else "4294967295#64"
            name = "cset" if t == "csinc" else "csetm"
            return Use(f"if {prop} then {one} else 0#64", cond ^ 1, prop, proof,
                       f"CompareValue.{name} {{test}} (by decide) {'true' if sf else 'false'}")
        a = sv._read(values, rn, sf)
        return Use(sv._extend(sf, f"if {prop} then {_ELSE[t].format(b=a)} else {a}"),
                   cond ^ 1, prop, proof,
                   f"CompareValue.{_ALIAS[t]}{size} {{test}} (by decide) {_full(values, rn)}")
    prop, proof = before.condition(cond)
    a, b = sv._read(values, rn, sf), sv._read(values, rm, sf)
    other = _ELSE[t].format(b=b)
    if rm == 31:
        other = _constant({"csel": 0, "csinc": 1, "csinv": -1, "csneg": 0}[t], sf)
    return Use(sv._extend(sf, f"if {prop} then {a} else {other}"), cond, prop, proof,
               f"CompareValue.{t}{size} {{test}} {_full(values, rn)} {_full(values, rm)}")
