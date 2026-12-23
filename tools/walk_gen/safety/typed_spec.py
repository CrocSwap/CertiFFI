# SPDX-License-Identifier: Apache-2.0
"""Discover page-one symbols and emit the machine side of their typed contracts.

Lean checks each declaration's argument type, registers, frame and model
against the generated Spec and prove theorem. Discovery supplies names and intent.
"""
from dataclasses import dataclass
import re

from ..encodings import decode, require
from .compose import ENCODINGS
from .transfer import memory, writes


_IDENT = r"[a-zA-Z_][a-zA-Z_0-9]*"
_LAYOUT = re.compile(rf"layout\s+({_IDENT})\s+from\s+{_IDENT}(?:\.{_IDENT})*\s+using\s+AAPCS64")
_CERTIFY = re.compile(rf"certify\s+({_IDENT})\.({_IDENT})\s*\(")


def _headers(source):
    """Blank comments and string literals without shifting source spans."""
    masked = [c if c in "\r\n" else " " for c in source]
    i = depth = 0
    while i < len(source):
        if source.startswith("/-", i):
            depth += 1
            i += 2
        elif depth and source.startswith("-/", i):
            depth -= 1
            i += 2
        elif depth:
            i += 1
        elif source.startswith("--", i):
            i = source.find("\n", i)
            if i < 0:
                break
        elif source[i] == '"':
            i += 1
            while i < len(source) and source[i] != '"':
                i += 2 if source[i] == "\\" else 1
            require(i < len(source), "unterminated string")
            i += 1
        else:
            masked[i] = source[i]
            i += 1
    require(not depth, "unterminated block comment")
    return "".join(masked)


def declarations(source: str) -> tuple[str, tuple[str, ...]]:
    """Read one AAPCS64 layout and its qualified ELF names in source order."""
    layout = None
    symbols = {}
    for line in _headers(source).splitlines():
        line = line.strip()
        if re.match(r"layout\b", line):
            header = _LAYOUT.fullmatch(line)
            require(header and layout is None, "expected one AAPCS64 layout")
            layout = header[1]
        elif re.match(r"certify\b", line):
            header = _CERTIFY.match(line)
            require(header and header[1] == layout, "expected a function of the declared layout")
            symbol = header[2]
            require(symbol not in symbols, f"duplicate certification of {symbol}")
            symbols[symbol] = None
    require(layout and symbols, "expected a layout and at least one certification")
    return layout, tuple(symbols)


_REG = r"x(?:0|[1-9][0-9]*)"
_ABI = re.compile(
    rf"(?m)^[ \t]*certify\s+{_IDENT}\.(?P<symbol>{_IDENT})\s*\(\s*{_IDENT}\s*:\s*"
    rf"(?P<view>roArray\s+)?(?P<element>{_IDENT})\s*@\s*(?P<input>{_REG})"
    rf"(?:\s+(?P<bound>length|endAt)\s+(?P<length>{_REG}))?\s*\)\s*returns\s+(?P<result>{_REG})"
    r"\s+frame\s+(?P<frame>[0-9]+)\s+keeps\s+abi\b")


@dataclass(frozen=True)
class Interface:
    """Declared calling convention. It does not establish any machine facts."""
    input: int
    result: int
    length: int | None = None
    frame: int = 0
    end: bool = False
    width: int = 8

    @property
    def shape(self):
        return "Certify.EndShape" if self.end else "Certify.Shape"

    def __post_init__(self):
        require(type(self.end) is bool and (not self.end or self.length is not None),
                "endAt requires an array")
        require(type(self.width) is int and self.width in (1, 2, 4, 8) and
                (self.length is not None or self.width == 8), "unsupported element width")
        regs = [self.input, self.result]
        if self.length is not None:
            regs.append(self.length)
            require(self.input != self.length, "pointer and bound must be distinct")
        require(all(type(j) is int and 0 <= j < 18 for j in regs),
                "expected caller registers below X18")
        require(type(self.frame) is int and self.frame == 0, "expected a frameless interface")


def interfaces(source: str) -> tuple[str, dict[str, Interface]]:
    """Recover page-one argument roles. Lean still elaborates the original file."""
    layout, symbols = declarations(source)
    result = {}
    for m in _ABI.finditer(_headers(source)):
        length = m["length"]
        require(bool(length) == bool(m["view"]), "only roArray takes a bound")
        width = 8
        if length:
            sizes = {"U8": 1, "U16": 2, "U32": 4, "U": 8, "W": 8}
            require(m["element"] in sizes,
                    f"unknown array element {m['element']!r}, expected U8, U16, U32, U or W")
            width = sizes[m["element"]]
        result[m["symbol"]] = Interface(
            int(m["input"][1:]), int(m["result"][1:]),
            None if length is None else int(length[1:]), int(m["frame"]),
            end=m["bound"] == "endAt", width=width)
    require(tuple(result) == symbols, "unsupported certification header")
    return layout, result


def preserve_from(rows):
    """First register of the preserved suffix, including platform X18 and LR."""
    changed = frozenset().union(*(writes(row) for row in rows))
    require(all(0 <= r < 18 for r in changed), "write to platform, callee-save, link or stack")
    return max(changed, default=-1) + 1


def emit_common():
    return """def initial (s : State) : StateSnap :=
  ⟨s.regs.gpr, s.regs.SP_EL0, none, Translate.el0ReadByte? (seeReset s)⟩

theorem startSnap (s : State) : atSnap s (initial s) s :=
  ⟨.refl _, rfl, rfl, trivial, fun _ _ => rfl⟩
"""


def _array_input(a):
    ptr = f"s.regs.gpr[{a.input}]"
    size = a.width
    reg = f"s.regs.gpr[{a.length}]"
    bound = (f"endEq : {reg} = addr {ptr} xs.length" if a.end else
             f"len : {reg}.toNat = xs.length")
    return f"""def scope (base : BitVec 64) (n : Nat) (p : BitVec 64) : Prop :=
  ∃ i < {size} * n, p = base + BitVec.ofNat 64 i

def addr (base : BitVec 64) (i : Nat) := base + BitVec.ofNat 64 ({size} * i)

structure Input (s : State) (xs : List (BitVec {8 * size})) : Prop where
  {bound}
  low : {ptr}.toNat + {size} * xs.length ≤ 2^55
  aligned : {ptr}.toNat % {size} = 0
  read : ∀ i (hi : i < xs.length),
    ReadOK s (initial s).V (addr {ptr} i) {size} xs[i]

theorem Input.span {{s : State}} {{xs : List (BitVec {8 * size})}} (inp : Input s xs)
    {{i : Nat}} (hi : i < xs.length) :
    SpanAt (scope {ptr} xs.length) (addr {ptr} i) {size} {size} := by
  have whole : SpanAt (scope {ptr} xs.length) {ptr} ({size} * xs.length) {size} :=
    ⟨inp.low, inp.aligned, fun j h => ⟨j,h,rfl⟩⟩
  apply whole.narrow ({size} * i) (by omega) rfl
  have := inp.low
  have := inp.aligned
  change ({ptr} + BitVec.ofNat 64 ({size} * i)).toNat % {size} = 0
  rw [BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

abbrev dataScope (s : State) (xs : List (BitVec {8 * size})) := scope {ptr} xs.length
"""


def exact_scalar(rows, interface):
    """Retain the stronger scalar snapshot whenever only the result can change."""
    return interface.length is None and all(writes(row) <= {interface.result} for row in rows)


def _check_listing(rows, interface):
    require(rows, "empty function")
    returns = 0
    for i, row in enumerate(rows):
        require(decode("listing", i, row.word, ENCODINGS) == row,
                f"decoded row mismatch at word {i}")
        if row.flow == "indirect":
            require(row.tag == "ret" and row.fields == (30,), f"expected RET X30 at word {i}")
            returns += 1
        else:
            require(row.flow != "call" and all(0 <= j < len(rows) for j in row.targets),
                    f"unsupported control edge at word {i}")
        if memory(row):
            require(interface.length is not None and row.tag.startswith("ld"),
                    f"access outside read-only interface at word {i}")
    require(returns, "missing RET X30")


@dataclass(frozen=True)
class InputCost:
    """Generated exact count including RET, with xs bound to the entire input."""
    expr: str
    prelude: str = ""


def _array_cost(steps, domain):
    by_input = isinstance(steps, InputCost)
    expr = steps.expr if by_input else steps
    require(isinstance(expr, str) and expr.strip() and len(expr.splitlines()) == 1,
            "expected array step expression including RET")
    prelude = steps.prelude.rstrip() if by_input else ""
    param = f"xs : {domain}" if by_input else "n : Nat"
    arg = "xs" if by_input else "xs.length"
    defs = f"""abbrev steps ({param}) : Nat := {expr}

abbrev costFor (xs : {domain}) := steps {arg}"""
    return (prelude + "\n\n" if prelude else "") + defs, f"(steps {arg})"


def emit(rows, interface: Interface, *, steps=None):
    """State the contract inside a linked function namespace.

    For non-linear control, the consumer provides a Lean cost expression
    including RET. Use a string over n or InputCost over xs. Every exit still has to
    prove its actual run and recorded length equal to this expression.
    """
    rows = tuple(rows)
    _check_listing(rows, interface)
    keep = preserve_from(rows)
    src, dst = interface.input, interface.result
    if interface.length is None:
        require(all(r.flow == "next" for r in rows[:-1]) and rows[-1].tag == "ret",
                "expected a straight-line scalar")
        require(steps is None or str(steps) == str(len(rows)), "stale scalar step count")
        length, inputs = "none", ""
        cost = f"abbrev steps : Nat := {len(rows)}"
        domain, binder, grant = "BitVec 64", "", ""
        cycles, scope, arg = "steps", "(fun _ => False)", f"s.regs.gpr[{src}]"
    else:
        length = f"some {interface.length}"
        inputs = _array_input(interface) + "\n"
        domain = f"List (BitVec {8 * interface.width})"
        cost, cycles = _array_cost(steps, domain)
        binder, grant = f" (xs : {domain})", "Input s xs → "
        scope, arg = "(dataScope s xs)", "xs"
    if exact_scalar(rows, interface):
        result = f"""def result (s : State) (value : BitVec 64) : StateSnap :=
  {{ initial s with g := s.regs.gpr.setIfInBounds {dst} value }}

abbrev Done (s : State) (value : BitVec 64) := atSnap s (result s value)
"""
    else:
        result = f"""def Done (s : State) (acc : BitVec 64) (u : State) : Prop :=
  ∃ g : Vector (BitVec 64) 31, atState s g s.regs.SP_EL0 none (initial s).V u ∧
    Same s g ∧ g[{dst}] = acc
"""
    return f"""def abi : {interface.shape} := ⟨{src}, {length}, {dst}, 0⟩

{cost}

{inputs}def Same (s : State) (g : Vector (BitVec 64) 31) : Prop :=
  ∀ j (hj : j < 31), {keep} ≤ j → g[j] = s.regs.gpr[j]

{result}
def Spec (img : Image) (shape : {interface.shape}) (f : {domain} → BitVec 64) : Prop :=
  shape = abi ∧ ∀ (plan : AccessPlan) (E : Env) (s : State){binder},
    Loaded img plan E → E.Safe → CodeDet E.code → At E (site img 0) s →
    {grant}E.ret.toNat < 2^55 → s.regs.gpr[30] = E.ret →
    ∃ dst, Run E {cycles} s dst ∧ Recorded plan E {scope} {cycles} s dst ∧
      dst.regs._PC = E.ret ∧ Done s (f {arg}) dst
"""
