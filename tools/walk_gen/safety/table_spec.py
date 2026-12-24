# SPDX-License-Identifier: Apache-2.0
"""Fixed read-only regions and their scalar arguments, in model order."""
from dataclasses import dataclass
import re

from ..encodings import require
from .typed_spec import _IDENT, _REG, _TYPE, _MORE, _headers, _bits, declarations

_TABLE = rf"\s*\(\s*({_IDENT})\s*:\s*roTable\s+({_TYPE})\s*@\s*({_REG})\s+fixed\s+([0-9]+)\s*\)"
_HEADER = re.compile(
    rf"(?m)^[ \t]*certify\s+{_IDENT}\.(?P<symbol>{_IDENT})"
    rf"(?P<tables>(?:{_TABLE})+)(?P<scalars>(?:{_MORE})*)"
    rf"\s*returns\s+(?P<word>U32\s*@\s*)?(?P<result>{_REG})"
    rf"\s+frame\s+0\s+keeps\s+abi\s+models\s+{_IDENT}(?:\.{_IDENT})*\b")


@dataclass(frozen=True)
class Argument:
    bits: int
    reg: int
    extent: int | None = None

    @property
    def size(self):
        return self.bits // 8

    @property
    def name(self):
        return ("xs" if self.extent is not None else "x") + str(self.reg)

    @property
    def type(self):
        word = f"BitVec {self.bits}"
        return f"List ({word})" if self.extent is not None else word


@dataclass(frozen=True)
class Interface:
    tables: tuple[Argument, ...]
    scalars: tuple[Argument, ...]
    result: int
    result_bits: int

    @property
    def arguments(self):
        return self.tables + self.scalars

    @property
    def domain(self):
        return " → ".join([a.type for a in self.arguments] + [f"BitVec {self.result_bits}"])

    def shape(self):
        args = [["Arg.ro", a.bits, a.reg, ["Bound.fixed", a.extent]] for a in self.tables]
        args.extend(["Arg.scalar", a.bits, a.reg] for a in self.scalars)
        return ["ValueShape.mk", ["list", "Arg", *args], self.result, 0]


def declared(source):
    return bool(re.search(rf"(?m)^[ \t]*certify\s+{_IDENT}\.{_IDENT}\s*"
                          rf"\(\s*{_IDENT}\s*:\s*roTable\b", _headers(source)))


def interfaces(source):
    layout, symbols = declarations(source)
    matches = list(_HEADER.finditer(_headers(source)))
    require(len(matches) == 1 and symbols == (matches[0]["symbol"],),
            "expected one function with (t : roTable U8 @ x1 fixed 256) before any scalar "
            "arguments, returns x0 or returns U32 @ x0, frame 0 keeps abi models NAME")
    m, = matches
    tables = re.findall(_TABLE, m["tables"])
    scalars = re.findall(_MORE, m["scalars"])
    names = [name for name, *_ in tables + scalars]
    require(len(set(names)) == len(names), "duplicate argument name")
    args = tuple(Argument(_bits(ty, array=True), int(reg[1:]), int(n)) for _, ty, reg, n in tables)
    for a in args:
        require(0 < a.extent * a.size <= 2**55, "fixed table must fit a nonempty low address span")
    words = tuple(Argument(_bits(ty), int(reg[1:])) for _, ty, reg in scalars)
    regs = [a.reg for a in args + words]
    require(len(set(regs)) == len(regs) and max(regs) < 8,
            "roTable and scalar arguments need distinct registers x0 through x7")
    result = int(m["result"][1:])
    require(result < 18, "expected a result below x18")
    return layout, {symbols[0]: Interface(args, words, result, 32 if m["word"] else 64)}


def footprint(tables):
    """Return aligned offsets, number of bytes checked, and pages for the witness."""
    offsets = []
    end = checked = 0
    for table in tables:
        start = (end + 7) // 8 * 8
        offsets.append(start)
        length = table.size * table.extent
        end = start + length
        checked += length
    return offsets, checked, (end + 4095) // 4096


TABLE = "CertiFFI.Card.Entry.CallSafety.Table"


def grant_type(a, byte_bases):
    if a.reg in byte_bases:
        return f"InputAt {{state}} {{base}} {a.size} {a.extent} 1 {a.name}"
    return f"Input {{state}} {{base}} {a.size} {a.extent} {a.name}"


def emit(abi, steps, keep, byte_bases=frozenset()):
    """Grant reads of exactly the fixed lists. No pointer may stand for a scalar."""
    from .typed_spec import project
    args = [f".ro {a.bits} {a.reg} (.fixed {a.extent})" for a in abi.tables]
    args.extend(f".scalar {a.bits} {a.reg}" for a in abi.scalars)
    scope = " ∨\n  ".join(f"{TABLE}.scope s.regs.gpr[{a.reg}] {a.size} {a.extent} p"
                          for a in abi.tables)
    binders = " ".join(f"({a.name} : {a.type})" for a in abi.tables)
    grants = "".join(TABLE + "." + grant_type(a, byte_bases).format(
        state="s", base=f"s.regs.gpr[{a.reg}]") + " →\n    " for a in abi.tables)
    values = [a.name for a in abi.tables]
    values.extend(project(f"s.regs.gpr[{a.reg}]", a.bits) for a in abi.scalars)
    result = project(f"g[{abi.result}]", abi.result_bits)
    return f"""def abi : Certify.ValueShape := ⟨[{', '.join(args)}], {abi.result}, 0⟩
abbrev steps : Nat := {steps}

def dataScope (s : State) (p : BitVec 64) : Prop :=
  {scope}

def Same (s : State) (g : Vector (BitVec 64) 31) : Prop :=
  ∀ j (hj : j < 31), {keep} ≤ j → g[j] = s.regs.gpr[j]

def Done (s : State) (acc : BitVec {abi.result_bits}) (u : State) : Prop :=
  ∃ g : Vector (BitVec 64) 31, atState s g s.regs.SP_EL0 none (initial s).V u ∧
    Same s g ∧ {result} = acc

def Spec (img : Image) (shape : Certify.ValueShape) (f : {abi.domain}) : Prop :=
  shape = abi ∧ ∀ (plan : AccessPlan) (E : Env) (s : State) {binders},
    Loaded img plan E → E.Safe → CodeDet E.code → At E (site img 0) s →
    {grants}E.ret.toNat < 2^55 → s.regs.gpr[30] = E.ret →
    ∃ dst, Run E steps s dst ∧ Recorded plan E (dataScope s) steps s dst ∧
      dst.regs._PC = E.ret ∧ Done s (f {' '.join(values)}) dst
"""
