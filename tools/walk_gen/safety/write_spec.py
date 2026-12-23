# SPDX-License-Identifier: Apache-2.0
"""Choose the form of a written array: overlapping add, fixed update or element-wise write."""
from dataclasses import dataclass
import re

from ..encodings import require
from . import map_spec
from .typed_spec import _IDENT, _REG, _TYPE, _bits, _headers, declarations


def _header(view, result):
    return re.compile(
        rf"(?m)^[ \t]*certify\s+{_IDENT}\.(?P<symbol>{_IDENT})\s*"
        rf"\(\s*(?P<dst>{_IDENT})\s*:\s*{view}\s+(?P<elem>{_TYPE})\s*@\s*"
        rf"(?P<target>{_REG})\s+length\s+(?P<count>{_REG})\s*\)\s*"
        rf"\(\s*(?P<arg>{_IDENT})\s*:\s*(?P<view>roArray\s+)?(?P<ty>{_TYPE})\s*@\s*"
        rf"(?P<input>{_REG})(?:\s+length\s+(?P<bound>{_REG}))?\s*\)\s*"
        rf"returns\s+{result}"
        rf"\s+frame\s+0\s+keeps\s+abi\s+models\s+{_IDENT}(?:\.{_IDENT})*\b")


_OVERLAP = _header("rwArray", rf"void\s+overlap\s+(?P<left>{_IDENT})\s+(?P<right>{_IDENT})")


@dataclass(frozen=True)
class Overlap32:
    target: int
    argument: int
    length: int

    @property
    def shape(self):
        return "Certify.WriteShape"

    @property
    def lean_abi(self):
        bound = f"(.length {self.length})"
        return (f"⟨[.rw 32 {self.target} {bound}, .ro 32 {self.argument} {bound}], "
                ".void, .overlap 0 1, 0⟩")


def _roles(source, pattern, bits):
    layout, names = declarations(source)
    require(len(names) == 1, "expected one writable function")
    m = pattern.search(_headers(source))
    require(m and m["symbol"] == names[0], "expected a counted output and matching return clause")
    require(m["arg"] != m["dst"], "duplicate argument name")
    require(_bits(m["elem"], array=True) == bits and _bits(m["ty"], array=bool(m["view"])) == bits,
            f"expected {bits}-bit arguments")
    regs = tuple(int(m[k][1:]) for k in ("target", "input", "count"))
    require(len(set(regs)) == 3 and max(regs) < 8, "expected three distinct registers in X0 through X7")
    return layout, m, regs


def overlapping(source):
    layout, m, regs = _roles(source, _OVERLAP, 32)
    require(m["view"] and m["bound"] == m["count"], "expected a counted, shared roArray source")
    require((m["left"], m["right"]) == (m["dst"], m["arg"]),
            "expected overlap destination and source in binder order")
    return layout, {m["symbol"]: Overlap32(*regs)}


_FIXED = re.compile(
    rf"(?m)^[ \t]*certify\s+{_IDENT}\.(?P<symbol>{_IDENT})\s*"
    rf"\(\s*{_IDENT}\s*:\s*rwArray\s+(?P<elem>{_TYPE})\s*@\s*"
    rf"(?P<target>{_REG})\s+fixed\s+4\s*\)\s*"
    rf"returns\s+void\s+frame\s+0\s+keeps\s+abi\s+models\s+{_IDENT}(?:\.{_IDENT})*\b")


@dataclass(frozen=True)
class Fixed32:
    target: int

    @property
    def shape(self):
        return "Certify.WriteShape"

    @property
    def lean_abi(self):
        return f"⟨[.rw 32 {self.target} (.fixed 4)], .void, .single, 0⟩"


def fixed(source):
    layout, names = declarations(source)
    m = _FIXED.search(_headers(source))
    require(len(names) == 1 and m and m["symbol"] == names[0],
            "expected one fixed four-word read/write array and void return")
    require(_bits(m["elem"], array=True) == 32, "expected 32-bit words")
    reg = int(m["target"][1:])
    require(reg < 8, "expected X0 through X7")
    return layout, {names[0]: Fixed32(reg)}


def form(source):
    """The two special forms match in full. Every other written array is element-wise."""
    text = _headers(source)
    for pattern, kind in ((_OVERLAP, "overlap"), (_FIXED, "fixed")):
        if pattern.search(text):
            return kind
    return "map" if map_spec.written(source) else None


def interfaces(source, kind):
    return {"map": map_spec.interfaces, "overlap": overlapping, "fixed": fixed}[kind](source)
