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
    return bool(re.search(rf"\(\s*{_IDENT}\s*:\s*roTable\b", _headers(source)))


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
