# SPDX-License-Identifier: Apache-2.0
"""Conditional read-only record contracts for a placed listing and a word selector."""
from dataclasses import dataclass
import re

from ..encodings import require
from .typed_spec import _IDENT, _REG, _headers, InputCost, Interface, _check_listing, preserve_from


@dataclass(frozen=True)
class RecordInterface:
    input: int
    result: int
    length: int
    selector: int
    fields: tuple[tuple[int, int], ...]
    stride: int
    labels: tuple[tuple[str, str], ...] = ()
    row: str = ""

    @property
    def width(self):
        return self.stride

    @property
    def end(self):
        return False

    @property
    def lean_abi(self):
        items = ", ".join(f'⟨"{name}", "{ty}", {offset}⟩'
                          for (name, ty), (offset, _) in zip(self.labels, self.fields, strict=True))
        return (f"⟨{self.input}, {self.length}, {self.selector}, {self.result}, 0, "
                f'{self.stride}, "{self.row}", [{items}]⟩')

    def __post_init__(self):
        require(self.length is not None, "expected count")
        Interface(self.input, self.result, self.length)
        require(type(self.selector) is int and 0 <= self.selector < 18 and
                self.selector not in (self.input, self.length), "invalid selector register")
        require(self.fields and type(self.stride) is int and self.stride > 0, "empty layout")
        end = 0
        for off, size in self.fields:
            require(type(off) is int and type(size) is int and size in (1, 2, 4, 8) and
                    end <= off and off + size <= self.stride and
                    off % size == self.stride % size == 0, "invalid field layout")
            end = off + size
        if self.labels:
            require(re.fullmatch(_IDENT, self.row), "invalid record name")
            require(len(self.labels) == len(self.fields) and
                    len({name for name, _ in self.labels}) == len(self.labels),
                    "expected distinct record fields")
            for (name, ty), (_, size) in zip(self.labels, self.fields, strict=True):
                require(re.fullmatch(_IDENT, name) and name not in ("_", "recordABI") and
                        ty in (f"U{8 * size}", f"I{8 * size}"), "invalid record field")
            require(max(self.input, self.length, self.selector) < 8 and self.result == 0,
                    "expected arguments in x0 through x7 and result in x0")


_FIELD = rf"{_IDENT}\s*:\s*[UI](?:8|16|32|64)\s*@\s*[0-9]+"
_LAYOUT = re.compile(
    rf"(?m)^[ \t]*layout\s+(?P<layout>{_IDENT})\s+from\s+{_IDENT}(?:\.{_IDENT})*\s+"
    rf"using\s+AAPCS64\s+record\s+(?P<row>{_IDENT})\s+stride\s+(?P<stride>[0-9]+)\s*"
    rf"\[\s*(?P<fields>{_FIELD}(?:\s*,\s*{_FIELD})*)\s*\]")
_HEADER = re.compile(
    rf"(?m)^[ \t]*certify\s+(?P<layout>{_IDENT})\.(?P<symbol>{_IDENT})\s*"
    rf"\(\s*(?P<rows>{_IDENT})\s*:\s*roArray\s+(?P<row>{_IDENT})\s*@\s*"
    rf"(?P<input>{_REG})\s+length\s+(?P<count>{_REG})\s*\)\s*"
    rf"\(\s*(?P<key>{_IDENT})\s*:\s*U32\s*@\s*(?P<selector>{_REG})\s*\)\s*"
    rf"returns\s+x0\s+frame\s+0\s+keeps\s+abi\s+models\s+{_IDENT}(?:\.{_IDENT})*\b")


def declared(source):
    return bool(re.search(r"\busing\s+AAPCS64\s+record\b", _headers(source)))


# The same line without the third argument.
_NO_SELECTOR = re.compile(rf"(?m)^[ \t]*certify\s+{_IDENT}\.{_IDENT}\s*\(\s*{_IDENT}\s*:\s*roArray\s+{_IDENT}\s*@\s*{_REG}"
                          rf"\s+length\s+{_REG}\s*\)\s*returns\b")


def interfaces(source):
    text = _headers(source)
    layout, header = _LAYOUT.search(text), _HEADER.search(text)
    require(header or not _NO_SELECTOR.search(text),
            "a loop over records needs a selector, a U32 argument that the code compares with a field of every record, "
            "e.g. (rows : roArray Row @ x0 length x1) (key : U32 @ x2). A loop over all records without such a "
            "comparison is not supported. An argument added only for the tool does not help")
    require(layout and header and layout.end() < header.start() and
            len(re.findall(r"(?m)^[ \t]*(?:layout|certify)\b", text)) == 2 and
            layout["layout"] == header["layout"] and layout["row"] == header["row"] and
            header["rows"] != header["key"], "expected one record layout and selector fold")
    fields, labels = [], []
    for item in layout["fields"].split(","):
        name, ty, offset = re.split(r"\s*[:@]\s*", item.strip())
        labels.append((name, ty))
        fields.append((int(offset), int(ty[1:]) // 8))
    def reg(key):
        return int(header[key][1:])
    a = RecordInterface(reg("input"), 0, reg("count"), reg("selector"), tuple(fields),
                        int(layout["stride"]), tuple(labels), layout["row"])
    return layout["layout"], {header["symbol"]: a}


def emit(rows, interface: RecordInterface, *, steps: InputCost):
    """The caller supplies a generated exact cost over xs and key, including RET."""
    rows = tuple(rows)
    a = interface
    _check_listing(rows, a)
    keep = preserve_from(rows)
    require(isinstance(steps, InputCost) and isinstance(steps.expr, str) and
            steps.expr.strip() and len(steps.expr.splitlines()) == 1, "expected input cost")
    ptr = f"s.regs.gpr[{a.input}]"
    stride = a.stride
    align = max(size for _, size in a.fields)
    fields, reads, spans = [], [], []
    for off, size in a.fields:
        fields.append(f"  f{off} : BitVec {8 * size}")
        at = f"addr {ptr} i" + (f" + {off}#64" if off else "")
        offset = f"{stride} * i" + (f" + {off}" if off else "")
        start = "by unfold addr; rw [BitVec.add_assoc, BitVec.ofNat_add]" if off else "rfl"
        reads.append(f"""  read{off} : ∀ i (hi : i < xs.length),
    ReadOK s (initial s).V ({at}) {size} xs[i].f{off}""")
        spans.append(f"""
theorem Input.span{off} {{s : State}} {{xs : List Record}} {{k : BitVec 32}}
    (inp : Input s xs k) (i : Nat) (hi : i < xs.length) :
    SpanAt (scope {ptr} xs.length) ({at}) {size} {size} := by
  have whole : SpanAt (scope {ptr} xs.length) {ptr} ({stride} * xs.length) {align} :=
    ⟨inp.low, inp.aligned, fun j h => ⟨j,h,rfl⟩⟩
  have start : {at} = {ptr} + BitVec.ofNat 64 ({offset}) := {start}
  apply whole.narrow ({offset}) (by omega) start
  have := inp.low
  have := inp.aligned
  rw [start, BitVec.toNat_add, BitVec.toNat_ofNat]
  omega""")
    record = "structure Record where\n" + "\n".join(fields)
    image, shape, fit = "BitVec 64", "", ""
    if a.labels:
        # Same ordered product as the author, independent byte-based projections.
        image, shape, fit = "Image", " (shape : Certify.RecordShape)", "shape = abi ∧ "
        domain = " × ".join(f"BitVec {8 * n}" for _, n in a.fields)
        projections = []
        for i, (off, n) in enumerate(a.fields):
            proj = "r" + ".2" * i + (".1" if i + 1 < len(a.fields) else "")
            projections.append(f"abbrev Record.f{off} (r : Record) : BitVec {8 * n} := {proj}")
        record = (f"def abi : Certify.RecordShape := {a.lean_abi}\n\n"
                  f"abbrev Record := {domain}\n" + "\n".join(projections))
    return f"""{record}

def scope (base : BitVec 64) (n : Nat) (p : BitVec 64) : Prop :=
  ∃ i < {stride} * n, p = base + BitVec.ofNat 64 i

def addr (base : BitVec 64) (i : Nat) := base + BitVec.ofNat 64 ({stride} * i)

structure Input (s : State) (xs : List Record) (k : BitVec 32) : Prop where
  len : s.regs.gpr[{a.length}].toNat = xs.length
  low : {ptr}.toNat + {stride} * xs.length ≤ 2^55
  aligned : {ptr}.toNat % {align} = 0
  key : s.regs.gpr[{a.selector}].extractLsb' 0 32 = k
{chr(10).join(reads)}
{chr(10).join(spans)}

abbrev dataScope (s : State) (xs : List Record) := scope {ptr} xs.length

{steps.prelude}
abbrev steps (xs : List Record) (key : BitVec 32) : Nat := {steps.expr}

def Same (s : State) (g : Vector (BitVec 64) 31) : Prop :=
  ∀ j (hj : j < 31), {keep} ≤ j → g[j] = s.regs.gpr[j]

def Done (s : State) (acc : BitVec 64) (u : State) : Prop :=
  ∃ g : Vector (BitVec 64) 31, atState s g s.regs.SP_EL0 none (initial s).V u ∧
    Same s g ∧ g[{a.result}] = acc

def Spec (img : {image}){shape} (f : List Record → BitVec 32 → BitVec 64) : Prop :=
  {fit}∀ (plan : AccessPlan) (E : Env) (s : State) (xs : List Record) (key : BitVec 32),
    Loaded img plan E → E.Safe → CodeDet E.code → At E (site img 0) s →
    Input s xs key → E.ret.toNat < 2^55 → s.regs.gpr[30] = E.ret →
    ∃ dst, Run E (steps xs key) s dst ∧ Recorded plan E (dataScope s xs) (steps xs key) s dst ∧
      dst.regs._PC = E.ret ∧ Done s (f xs key) dst
"""
