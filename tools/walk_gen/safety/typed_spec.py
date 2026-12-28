# SPDX-License-Identifier: Apache-2.0
"""Discover page-one symbols and emit the machine side of their typed contracts.

Lean checks each declaration's argument type, registers, frame and model
against the generated Spec and prove theorem. Discovery supplies names and intent.
"""
from dataclasses import dataclass
import re

from ..encodings import decode, require
from .compose import ENCODINGS
from .frame_saved import analyze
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
            # A line break before the first bracket: the guide forbids it, so say that and not the layout (D3929).
            named = re.match(rf"certify\s+({_IDENT}\.{_IDENT})", line)
            name = named[1] if named else "Demo.f"
            require(header or "(" in line, f"the certify line has no argument. Put the first one on the same line, as "
                    f"in `certify {name} (x : U @ x0) ...`. You can break the line after its first bracket. A function "
                    "without arguments is not supported.")
            require(header and header[1] == layout, "expected a function of the declared layout")
            symbol = header[2]
            require(symbol not in symbols, f"duplicate certification of {symbol}")
            symbols[symbol] = None
    require(layout and symbols, "expected a layout and at least one certification")
    return layout, tuple(symbols)


_REG = r"x(?:0|[1-9][0-9]*)"
_TYPE = rf"(?:\(\s*BitVec\s+[0-9]+\s*\)|BitVec\s+[0-9]+|{_IDENT})"
_MORE = rf"\s*\(\s*({_IDENT})\s*:\s*({_TYPE})\s*@\s*({_REG})\s*\)"
_ABI = re.compile(
    rf"(?m)^[ \t]*certify\s+{_IDENT}\.(?P<symbol>{_IDENT})\s*\(\s*(?P<name>{_IDENT})\s*:\s*"
    rf"(?P<view>roArray\s+)?(?P<element>{_TYPE})\s*@\s*(?P<input>{_REG})"
    rf"(?:\s+(?P<bound>length|endAt)\s+(?P<length>{_REG}))?\s*\)"
    rf"(?P<more>(?:{_MORE})*)\s*returns\s+(?:(?P<ret>{_IDENT})\s*@\s*)?(?P<result>{_REG})"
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
    extra_inputs: tuple[int, ...] = ()
    input_bits: tuple[int, ...] = ()
    result_bits: int = 64
    calls: bool = False    # An array header without a loop clause and with a frame: the function hands its array on.

    @property
    def scalar_type(self):
        return " → ".join(f"BitVec {w}" for w in (*self.input_bits, self.result_bits))

    def model_args(self, args):
        return " ".join(project(x, w) for x, w in zip(args, self.input_bits, strict=True))

    @property
    def inputs(self):
        return (self.input, *self.extra_inputs)

    @property
    def scalar_inputs(self):
        require(self.length is None, "expected scalar inputs")
        return ({r: f"x{i}" for i, r in enumerate(self.inputs)} if self.extra_inputs
                else {self.input: "x"})

    @property
    def shape(self):
        if self.parameters:
            return "Certify.WordArrayShape"
        if self.extra_inputs:
            return "Certify.MultiShape"
        return "Certify.EndShape" if self.end else "Certify.Shape"

    @property
    def parameters(self):
        return self.extra_inputs if self.length is not None else ()

    @property
    def array_type(self):
        return f"List (BitVec {8 * self.width}) → " + "BitVec 64 → " * len(self.parameters) + "BitVec 64"

    def __post_init__(self):
        require(type(self.end) is bool and (not self.end or self.length is not None),
                "endAt requires an array")
        require(type(self.width) is int and self.width in (1, 2, 4, 8) and
                (self.length is not None or self.width == 8), "unsupported element width")
        require(type(self.extra_inputs) is tuple, "expected scalar register tuple")
        if self.input_bits == ():
            object.__setattr__(self, "input_bits", (64,) * len(self.inputs))
        require(type(self.input_bits) is tuple and len(self.input_bits) == len(self.inputs)
                and all(type(w) is int and w in (8, 16, 32, 64) for w in self.input_bits)
                and type(self.result_bits) is int and self.result_bits in (8, 16, 32, 64),
                "invalid scalar widths")
        if self.length is not None:
            require(self.input_bits == (64,) * len(self.inputs) and self.result_bits == 64,
                    "roArray scalar and result clauses require 64-bit words, e.g. (v : U @ x2) returns x0. For a 32-bit "
                    "argument declare the whole register, (k : U @ x2), and write k.setWidth 32 in the model. For a "
                    "32-bit result write returns x0 and let the model return a U, for example with setWidth 64")
        if self.parameters:
            regs = (*self.inputs, self.length)
            require(not self.end, "roArray with scalar arguments needs length xN instead of endAt xN")
            require(all(type(r) is int and 0 <= r < 8 for r in regs) and len(set(regs)) == len(regs),
                    "roArray pointer, length and scalar argument registers must be distinct X0 through X7")
        elif self.extra_inputs:
            require(self.length is None and all(type(r) is int and 0 <= r < 8 for r in self.inputs)
                    and len(set(self.inputs)) == len(self.inputs),
                    "multiple scalar arguments require distinct X0 through X7")
        regs = [self.input, self.result]
        if self.length is not None:
            regs.append(self.length)
            require(self.input != self.length, "pointer and bound must be distinct")
        require(all(type(j) is int and 0 <= j < 18 for j in regs),
                "expected caller registers below X18")
        require(type(self.frame) is int and self.frame >= 0 and self.frame % 16 == 0,
                "expected a frame in multiples of 16 bytes")
        require(self.frame == 0 or self.length is None or self.calls, "a stack frame needs a scalar interface")
        require(not self.calls or self.frame > 0 and self.length is not None, "a calling array function needs a frame")


NARROW = {"U8": 8, "U16": 16, "U32": 32}  # Results of a scalar function that leave upper register bits open.


def project(value, bits):
    """Keep high bits arbitrary in the machine input and observe only the declared width."""
    return value if bits == 64 else f"(({value}).extractLsb' 0 {bits})"


def narrowed(proof, bits):
    """A proof about a whole register, for its low bits."""
    return proof if bits == 64 else f"(congrArg (fun z : BitVec 64 => z.extractLsb' 0 {bits}) {proof})"


def _bits(element, array=False):
    spelling = " ".join(element.strip("() ").split())
    sizes = {"U8": 8, "U16": 16, "U32": 32, "U": 64, "W": 64}
    sizes.update({f"BitVec {w}": w for w in (8, 16, 32, 64)})
    if array:
        require(spelling in sizes,
                f"unknown array element {element!r}, expected U8, U16, U32, U, W or BitVec width")
    else:
        require(spelling in sizes, f"unknown scalar type {element!r}")
    return sizes[spelling]


def _hands_on(m, tail):
    """An array function with a frame that has no loop clause. It calls others, so its value goal has no invariant."""
    return bool(m["view"]) and int(m["frame"]) > 0 and re.match(r"\s*models\b", tail) is not None


def array_caller(source):
    """Whether the header of a source with one certify line is that of an array function that calls others."""
    masked = _headers(source)
    found = list(_ABI.finditer(masked))
    return len(found) == 1 and _hands_on(found[0], masked[found[0].end():])


def _check_model(m, tail):
    if m["view"] and not _hands_on(m, tail):
        loop = re.match(rf"\s*loop\s+{m['name']}\.prefix\s+{_IDENT}\s*=>\s*", tail)
        require(loop, f"expected loop {m['name']}.prefix before models, or no loop clause for a search "
                      "that may stop early")
        tail = tail[loop.end():]
        model = re.search(r"\bmodels\b", tail)
        require(model and tail[:model.start()].strip(), "expected an invariant and models")
        tail = tail[model.start():]
    require(re.match(rf"\s*models\s+{_IDENT}(?:\.{_IDENT})*\b", tail),
            "expected models after header (loop only for roArray)")


def header_error(text):
    """Explain a rejected declaration without reclassifying its memory grant."""
    line = re.search(r"(?ms)^[ \t]*certify\b.*?(?=\bmodels\b|\Z)", text)
    if not line:
        return "certify clause missing. Expected certify Layout.symbol (x : U @ x0) returns x0 frame 0 keeps abi"
    header = " ".join(line[0].split())
    views = re.findall(rf"\(\s*{_IDENT}\s*:\s*(?:(roArray|woArray|rwArray)\s+)?", header)
    if "woArray" in views:
        if len(views) == 1:
            return ("woArray destination has no source or value argument. The nearest fill form is "
                    "(dst : woArray U8 @ x0 length x2) (v : U8 @ x1) returns ptr dst @ x0. "
                    "It requires a byte value register and a pointer result, so cannot describe a constant word fill.")
        return ("woArray return or source clause unsupported. Expected a byte source of the same length "
                "and returns ptr dst @ x0 disjoint dst src, or a U8 value and returns ptr dst @ x0 "
                "when dst is in x0.")
    if "rwArray" in views:
        if len(views) == 1:
            return ("rwArray bound or source clause unsupported. A single destination requires "
                    "(dst : rwArray U32 @ x0 fixed 4) returns void. Variable length updates require "
                    "a second roArray U32 of the same length.")
        relation = "disjoint" if re.search(r"\bdisjoint\b", header) else "source or return"
        return (f"rwArray {relation} clause unsupported. The nearest variable update uses rwArray U32 "
                "and roArray U32 with the same length register and returns void overlap dst src. "
                "Byte updates need a different contract.")
    if "roArray" in views:
        if views[0] != "roArray":
            return ("roArray argument order unsupported. Put the array first in the header and model, "
                    "for example (xs : roArray U @ x0 length x1) (v : U @ x2) returns x0.")
        return ("roArray argument or returns clause unsupported. Expected (xs : roArray U @ x0 length x1) "
                "followed by optional word arguments, returns x0 frame 0 keeps abi and loop xs.prefix. "
                "A search that may stop early takes one or two arrays and has no loop clause. A second "
                "array uses the same length register, or sameLength xs after an endAt bound.")
    if "returns" not in header:
        return "returns clause missing. Expected returns x0, or returns U8, U16 or U32 @ x0."
    if not re.search(r"\bframe [0-9]+ keeps abi\b", header):
        return ("frame or keeps clause unsupported. Expected frame 0 keeps abi. A scalar function that "
                "stores below SP needs its size in bytes, for example frame 16 keeps abi. See Stack frames in the guide.")
    return ("scalar argument or returns clause unsupported. Expected (x : U @ x0) returns x0 "
            "or (x : U32 @ x0) returns U32 @ x0.")


def interfaces(source: str, *, strict=False) -> tuple[str, dict[str, Interface]]:
    """Recover page-one argument roles. Lean still elaborates the original file."""
    layout, symbols = declarations(source)
    result = {}
    masked = _headers(source)
    matches = list(_ABI.finditer(masked))
    for i, m in enumerate(matches):
        length = m["length"]
        require(bool(length) == bool(m["view"]), "only roArray takes a bound")
        more = re.findall(_MORE, m["more"])
        names = [m["name"], *(name for name, _, _ in more)]
        require(len(names) == len(set(names)), "duplicate argument name")
        bits = _bits(m["element"], array=bool(length))
        width = bits // 8 if length else 8
        require(m["ret"] in (None, *NARROW), "expected returns xN, or returns U8, U16 or U32 @ xN. For a signed result "
                "use the U type of the same width, for example returns U8 @ x0 for int8_t. The bits are the same, and "
                "the C caller reads them as a signed number")
        require(not length or m["ret"] in (None, "U32"), "a narrow result of 8 or 16 bits needs a scalar function. "
                "Write returns x0 and let the model return a U. The C caller of a uint8_t or uint16_t function sees only "
                "the low 8 or 16 bits of that value")
        widths = (64 if length else bits, *(_bits(ty) for _, ty, _ in more))
        result[m["symbol"]] = Interface(
            int(m["input"][1:]), int(m["result"][1:]),
            None if length is None else int(length[1:]), int(m["frame"]),
            end=m["bound"] == "endAt", width=width,
            extra_inputs=tuple(int(reg[1:]) for _, _, reg in more),
            input_bits=widths, result_bits=NARROW.get(m["ret"], 64), calls=_hands_on(m, masked[m.end():]))
        if strict:
            stop = matches[i + 1].start() if i + 1 < len(matches) else len(masked)
            _check_model(m, masked[m.end():stop])
    if tuple(result) != symbols:
        raise ValueError(header_error(masked))
    return layout, result


def words(source, symbol):
    """Widths of the scalar arguments of one declaration that leave upper register bits open."""
    m, = (m for m in _ABI.finditer(_headers(source)) if m["symbol"] == symbol)
    if m["length"]:
        return {}
    more = [(name, ty) for name, ty, _ in re.findall(_MORE, m["more"])]
    widths = {name: _bits(ty) for name, ty in [(m["name"], m["element"]), *more]}
    return {name: bits for name, bits in widths.items() if bits < 64}


def preserve_from(rows, frame=0):
    """First register of the preserved suffix, including platform X18 and LR.

    With a frame, SP and X19 through X30 may change before every return
    restores them. That is checked on the listing here and proved in Lean.
    """
    changed = frozenset().union(*(writes(row) for row in rows))
    if frame:
        analyze(rows, frame)
    for i, row in enumerate(rows):
        for r in sorted(writes(row)):
            require(r < 18 or frame and r != 18, f"word {i} ({row.tag}) writes {'SP' if r == 31 else f'X{r}'}. "
                    "A function that keeps abi must " + ("leave X18 unchanged" if frame else
                    "leave X18 to X30 and SP unchanged, or save and restore them in a declared frame"))
    if frame:
        changed = frozenset(r for r in changed if r < 18)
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
    return (interface.length is None and interface.result_bits == 64 and not interface.frame
            and all(writes(row) <= {interface.result} for row in rows))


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
        if memory(row) and not getattr(interface, "frame", 0):
            require(interface.length is not None and row.tag.startswith("ld"),
                    f"access outside read-only interface at word {i}")
    require(returns, "missing RET X30")


@dataclass(frozen=True)
class BranchCost:
    """A scalar selector and its exact step count in the initial state."""
    prelude: str
    expr: str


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


def emit(rows, interface: Interface, *, steps=None, keep=None):
    """State the contract inside a linked function namespace.

    For non-linear control, the consumer provides a Lean cost expression
    including RET. Use a string over n or InputCost over xs. Every exit still has to
    prove its actual run and recorded length equal to this expression.
    A function with calls passes `steps` and `keep`, which include its callees.
    """
    rows = tuple(rows)
    linked = keep is not None
    if not linked:
        _check_listing(rows, interface)
        keep = preserve_from(rows, interface.frame)
    src, dst = interface.input, interface.result
    if interface.length is None:
        if linked and isinstance(steps, BranchCost):
            cost, cycles = steps.prelude + f"\n\nabbrev steps (s : State) : Nat := {steps.expr}", "(steps s)"
        elif linked:
            cost, cycles = f"abbrev steps : Nat := {steps}", "steps"
        elif isinstance(steps, BranchCost):
            require(any(r.flow != "next" for r in rows[:-1]), "missing scalar branch")
            cost = steps.prelude + f"\n\nabbrev steps (s : State) : Nat := {steps.expr}"
            cycles = "(steps s)"
        else:
            require(all(r.flow == "next" for r in rows[:-1]) and rows[-1].tag == "ret",
                    "expected a straight-line scalar")
            require(steps is None or str(steps) == str(len(rows)), "stale scalar step count")
            cost, cycles = f"abbrev steps : Nat := {len(rows)}", "steps"
        length, inputs = "none", ""
        domain, binder, grant = interface.scalar_type, "", ""
        scope = "(fun _ => False)"
        arg = interface.model_args(f"s.regs.gpr[{r}]" for r in interface.inputs)
    else:
        length = f"some {interface.length}"
        inputs = _array_input(interface) + "\n"
        domain = f"List (BitVec {8 * interface.width})"
        cost, cycles = _array_cost(steps, domain)
        binder, grant = f" (xs : {domain})", "Input s xs → "
        scope, arg = "(dataScope s xs)", "xs"
    frame = ""
    if interface.frame:
        # The caller lends exactly this span. Nothing is assumed about its contents.
        frame = f"""abbrev bottom (s : State) : BitVec 64 := s.regs.SP_EL0 - BitVec.ofNat 64 abi.frame

abbrev stackScope (s : State) : BitVec 64 → Prop := IsaWitness.Release.Export.KitMem.InFootX (bottom s) abi.frame

"""
        scope = "(stackScope s)"
        grant = """ByteBudget E s (bottom s) abi.frame →
    (abi.frame ≤ s.regs.SP_EL0.toNat ∧ s.regs.SP_EL0.toNat ≤ 2^55 ∧ s.regs.SP_EL0.toNat % 16 = 0) →
    """
    abi = f"{src}, {length}, {dst}, {interface.frame}"
    if interface.parameters:
        abi = f"{src}, {interface.length}, {list(interface.parameters)}, {dst}, 0"
        arg += "".join(f" s.regs.gpr[{r}]" for r in interface.parameters)
    elif interface.extra_inputs:
        abi = f"{list(interface.inputs)}, {dst}, {interface.frame}"
    if interface.length is not None:
        domain = interface.array_type
    if not linked and exact_scalar(rows, interface):
        result = f"""def result (s : State) (value : BitVec 64) : StateSnap :=
  {{ initial s with g := s.regs.gpr.setIfInBounds {dst} value }}

abbrev Done (s : State) (value : BitVec 64) := atSnap s (result s value)
"""
    elif interface.frame:
        result = f"""/-- Outside the frame every byte is unchanged. Inside it the contents are open. -/
def Done (s : State) (acc : BitVec {interface.result_bits}) (u : State) : Prop :=
  ∃ (g : Vector (BitVec 64) 31) (V : Bytes), atState s g s.regs.SP_EL0 none V u ∧
    Same s g ∧ Versions.Effect (initial s).V V (bottom s) abi.frame ∧
    {project(f"g[{dst}]", interface.result_bits)} = acc
"""
    else:
        result = f"""def Done (s : State) (acc : BitVec {interface.result_bits}) (u : State) : Prop :=
  ∃ g : Vector (BitVec 64) 31, atState s g s.regs.SP_EL0 none (initial s).V u ∧
    Same s g ∧ {project(f"g[{dst}]", interface.result_bits)} = acc
"""
    return f"""def abi : {interface.shape} := ⟨{abi}⟩

{cost}

{inputs}{frame}def Same (s : State) (g : Vector (BitVec 64) 31) : Prop :=
  ∀ j (hj : j < 31), {keep} ≤ j → g[j] = s.regs.gpr[j]

{result}
def Spec (img : Image) (shape : {interface.shape}) (f : {domain}) : Prop :=
  shape = abi ∧ ∀ (plan : AccessPlan) (E : Env) (s : State){binder},
    {'Linked' if linked else 'Loaded'} img plan E → E.Safe → CodeDet E.code → At E (site img 0) s →
    {grant}E.ret.toNat < 2^55 → s.regs.gpr[30] = E.ret →
    ∃ dst, Run E {cycles} s dst ∧ Recorded plan E {scope} {cycles} s dst ∧
      dst.regs._PC = E.ret ∧ Done s (f {arg}) dst
"""
