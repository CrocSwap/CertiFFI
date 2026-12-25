# SPDX-License-Identifier: Apache-2.0
"""Read the header of a function that reads structs through pointers.

The layout declares each struct in bytes. Only the assertion lines for the C or Rust source use the quoted paths.
The checks are those of `Claim.headerSound`, which the kernel computes again.
"""
from dataclasses import dataclass
import re

from ..encodings import require
from .typed_spec import _IDENT, _REG, _TYPE, _bits, _headers, declarations

SIZES = {f"{sign}{8 * n}": n for sign in "UI" for n in (1, 2, 4, 8)}
RESULTS = {None: 64, "U8": 8, "U16": 16, "U32": 32}
# Words that Lean reads as its own in an author file (measured: Lean's token table, words without underscore). A field
# `end` is common in C, and Lean's own error for it does not say what to do.
WORDS = frozenset("""Prop Sort StateRefT Type abbrev allowing as at attribute axiom bif break by calc catch certify class
    coinductive continue def deriving do dsimproc elab else end example exists export extends finally for forall from fun
    generalizing have haveI hiding idbg if import in include inductive inferInstanceAs infix infixl infixr initialize
    inlining instance keep layout let letI local macro match matches meta models mut mutual namespace nofun nomatch
    noncomputable nonrec notation omit opaque open partial postfix prefix private protected public recall renaming repeat
    reprove return reusing run scoped seal section show simproc sorry structure suffices syntax take then theorem try
    universe unless unsafe unseal until using variable where while with""".split())
EXAMPLE = "certify Demo.f (t : roStruct Token @ x0) (n : U32 @ x1) returns U32 @ x0 frame 0 keeps abi models NAME"
DECLARE = "struct Token size 24 [kind : U8 @ 0, len : U32 @ 4]"

_STRUCT = r"struct\b[^\[\]]*\[(?:[^\[\]]|\[[^\[\]]*\])*\]"
_LAYOUT = re.compile(
    rf"(?m)^[ \t]*layout\s+(?P<layout>{_IDENT})\s+from\s+{_IDENT}(?:\.{_IDENT})*\s+using\s+AAPCS64"
    rf"(?P<structs>(?:\s*{_STRUCT})+)")
_HEAD = re.compile(rf"struct\s+(?P<name>{_IDENT})\s+size\s+(?P<size>[0-9]+)(?:\s+align\s+(?P<align>[0-9]+))?\s*"
                   r"\[(?P<fields>.*)\]", re.S)
_PATH = r"[a-zA-Z_0-9]+(?:\.[a-zA-Z_0-9]+)*"
_FIELD = re.compile(rf'\s*(?P<name>{_IDENT})\s*(?:"(?P<path>[^"]*)"\s*)?:\s*(?P<type>{_IDENT})\s*'
                    r"(?:\[\s*(?P<count>[0-9]+)\s*\]\s*)?@\s*(?P<offset>[0-9]+)\s*")
_ARGUMENT = re.compile(rf"\s*\(\s*(?P<name>{_IDENT})\s*:\s*(?P<view>roStruct\s+)?(?P<type>{_TYPE})\s*@\s*"
                       rf"(?P<reg>{_REG})(?P<null>\s+or\s+null)?\s*\)\s*")
_HEADER = re.compile(
    rf"(?ms)^[ \t]*certify\s+{_IDENT}\.(?P<symbol>{_IDENT})[ \t]*(?P<arguments>\((?:(?!\bmodels\b).)*?\))\s*"
    rf"returns\s+(?:(?P<ret>{_IDENT})\s*@\s*)?(?P<result>{_REG})\s+frame\s+(?P<frame>[0-9]+)\s+keeps\s+abi\s+"
    rf"models\s+{_IDENT}(?:\.{_IDENT})*\b")


@dataclass(frozen=True)
class Field:
    name: str
    path: str    # The place in the source, `from.x`. Without a quoted path it is the name.
    type: str    # The word of the header, without the count.
    offset: int
    size: int    # Bytes of one element.
    count: int

    @property
    def end(self):
        return self.offset + self.size * self.count


@dataclass(frozen=True)
class Struct:
    name: str
    size: int
    align: int
    fields: tuple[Field, ...]

    @property
    def parts(self):
        """Lean text of the `List Claim.Part`."""
        return "[" + ", ".join(f"⟨{f.offset}, {f.size}, {f.count}⟩" for f in self.fields) + "]"

    def __post_init__(self):
        s = self.name
        require(s != "_", "a struct needs a name")
        require(s not in WORDS, f"{s}: Lean uses this word itself. Choose another name for the struct")
        require(0 < self.size <= 65536, f"{s}: the size must be 1 to 65536 bytes, not {self.size}")
        require(self.align in (1, 2, 4, 8, 16), f"{s}: the alignment must be 1, 2, 4, 8 or 16, not {self.align}")
        require(self.size % self.align == 0, f"{s}: the size {self.size} is not a multiple of the alignment {self.align}. "
                f"If the struct is packed in your source, write struct {s} size {self.size} align 1")
        require(0 < len(self.fields) <= 64, f"{s}: a struct needs 1 to 64 fields, not {len(self.fields)}")
        names, end, last = set(), 0, None
        for f in self.fields:
            at = f"{s}.{f.name}"
            require(f.name not in ("_", "parts", "structABI"), f"{at}: the tool uses this name itself. Choose another one and "
                    f'give the name of your source in quotes, for example data "{f.name}" : {f.type} @ {f.offset}')
            require(f.name not in WORDS, f"{at}: Lean uses this word itself. Choose another one and give the name of your "
                    f'source in quotes, for example {f.name}_ "{f.path}" : {f.type} @ {f.offset}')
            require(f.name not in names, f"{at}: two fields have this name")
            require(SIZES.get(f.type) == f.size, f"{at}: the type {f.type} does not have {f.size} bytes")
            require(f.count > 0, f"{at}: an array needs at least one element")
            require(f.offset % f.size == 0, f"{at}: the offset {f.offset} is not a multiple of {f.size}, the size of "
                    f"{f.type}. Such a field is not supported. C usually puts padding before such a field. Compare the "
                    "offset with your compiler")
            require(end <= f.offset, f"{at} begins at byte {f.offset}, but {last} ends at byte {end - 1}. List the fields "
                    "in the order of their offsets. They must not overlap")
            require(f.end <= self.size, f"{at} ends at byte {f.end - 1}, but {s} has only {self.size} bytes "
                    f"(0 to {self.size - 1})")
            names.add(f.name)
            end, last = f.end, f.name


@dataclass(frozen=True)
class Pointer:
    name: str
    struct: Struct
    reg: int
    null: bool

    @property
    def type(self):
        """Lean text of the model's argument, without the names of the author."""
        contents = f"Claim.Contents {self.struct.parts}"
        return f"Option ({contents})" if self.null else contents


@dataclass(frozen=True)
class Number:
    name: str
    reg: int
    bits: int


@dataclass(frozen=True)
class StructInterface:
    """Declared intent. The bytes of the structs, the registers and the widths are proved, not assumed."""
    structs: tuple[Pointer, ...]
    numbers: tuple[Number, ...]
    result: int
    result_bits: int

    length = None
    frame = 0
    end = False
    extra_inputs = ()
    parameters = ()
    shape = "Certify.StructShape"

    @property
    def arguments(self):
        return (*self.structs, *self.numbers)

    @property
    def scalar_inputs(self):
        return {a.reg: f"x{k}" for k, a in enumerate(self.arguments)}

    @property
    def model_type(self):
        return " → ".join([*(a.type for a in self.structs), *(f"BitVec {a.bits}" for a in self.numbers),
                           f"BitVec {self.result_bits}"])

    @property
    def lean_abi(self):
        structs = []
        for a in self.structs:
            fields = ", ".join(f'⟨"{f.name}", "{f.type}", {f.offset}, {f.size}, {f.count}⟩' for f in a.struct.fields)
            structs.append(f'⟨"{a.struct.name}", {a.struct.size}, {a.struct.align}, [{fields}], {a.reg}, {_bool(a.null)}⟩')
        numbers = ", ".join(f"({a.reg}, {a.bits})" for a in self.numbers)
        return f"⟨[{', '.join(structs)}], [{numbers}], {self.result_bits}, {self.result}, {self.frame}⟩"

    @property
    def blocks(self):
        """Lean text of the `List Claim.Block`."""
        return "[" + ", ".join(f"⟨{a.reg}, {a.struct.size}, {a.struct.align}, {a.struct.parts}, {_bool(a.null)}⟩"
                               for a in self.structs) + "]"

    @property
    def terms(self):
        """The interface as constructor applications, for the independent checker."""
        structs = [["StructArg.mk", a.struct.name, a.struct.size, a.struct.align,
                    ["list", "StructField", *(["StructField.mk", f.name, f.type, f.offset, f.size, f.count]
                                              for f in a.struct.fields)], a.reg, a.null] for a in self.structs]
        return ["StructShape.mk", ["list", "StructArg", *structs],
                ["list", "pair", *(["pair", a.reg, a.bits] for a in self.numbers)],
                self.result_bits, self.result, self.frame]

    def __post_init__(self):
        require(self.structs, "the first argument must be a struct, for example (t : roStruct Token @ x0)")
        require(len(self.arguments) <= 8, f"{len(self.arguments)} arguments. At most 8 are supported, in x0 to x7")
        names, regs = set(), {}
        for a in self.arguments:
            require(a.name not in WORDS, f"the argument {a.name}: Lean uses this word itself. Choose another name")
            require(a.name not in names, f"two arguments have the name {a.name}")
            require(0 <= a.reg < 8, f"{a.name} is in x{a.reg}. Arguments must be in x0 to x7")
            require(a.reg not in regs, f"{regs.get(a.reg)} and {a.name} are both in x{a.reg}. Each argument needs a "
                    "register of its own")
            names.add(a.name)
            regs[a.reg] = a.name
        require(all(a.bits in (8, 16, 32, 64) for a in self.numbers), "a number must have 8, 16, 32 or 64 bits")
        require(self.result_bits in (8, 16, 32, 64), "the result must have 8, 16, 32 or 64 bits")
        require(0 <= self.result < 18, f"the result is in x{self.result}. It must be in x0 to x17")
        nulls = sum(a.null for a in self.structs)
        require(nulls <= 3, f'{nulls} arguments have "or null". At most 3 are supported, since the tool proves every '
                "combination by itself.")


def _bool(value):
    return "true" if value else "false"


def declared(text):
    masked = _headers(text)
    return bool(re.search(r"\busing\s+AAPCS64\s+struct\b", masked) or
                re.search(r"(?ms)^[ \t]*certify\b(?:(?!\bmodels\b).)*?:\s*roStruct\b", masked))


def header_text(source):
    """The text without comments, at the same positions. The quoted paths of the layout stay in it."""
    masked = _headers(source)
    layout = _LAYOUT.search(masked)
    if not layout:
        return masked
    first, last = layout.span("structs")

    def fill(gap):
        # Comments become blanks, so that a path keeps its position.
        text = re.sub(r"(?s)/-.*?-/|--[^\n]*", lambda m: re.sub(r"[^\r\n]", " ", m[0]),
                      source[first + gap.start():first + gap.end()])
        return text if '"' in text else gap[0]
    # A string is blank in `masked`, so a path is a gap between a name and its colon.
    return masked[:first] + re.sub(r"(?<=\w)\s+(?=:)", fill, masked[first:last]) + masked[last:]


def _number(at, digits):
    """Python refuses to read thousands of digits, with a message of its own."""
    require(len(digits) <= 9, f"{at}: the number {digits[:12]}{'...' if len(digits) > 12 else ''} is too large")
    return int(digits)


def _field(struct, text):
    m = _FIELD.fullmatch(text)
    require(m, f"{struct}: cannot read the field `{' '.join(text.split())}`. Expected NAME : TYPE @ OFFSET, for example "
            'len : U32 @ 4, or fromX "from.x" : I32 @ 0 if the name in your source is another one. For a pointer write U64')
    name, ty = m["name"], m["type"]
    require(ty in SIZES, f"{struct}.{name}: unknown field type {ty}. Expected U8, U16, U32, U64, I8, I16, I32 or I64, or an "
            "array such as U32[8]." + (" For a bool write U8; the model must then agree with the code for all 256 values."
                                       if ty.lower() in ("bool", "_bool") else " For a pointer write U64."))
    at = f"{struct}.{name}"
    count, offset = _number(at, m["count"] or "1"), _number(at, m["offset"])
    require(m["count"] is None or count > 1, f"{struct}.{name}: an array needs at least two elements. For one "
            f"element write {name} : {ty} @ {m['offset']}")
    require(m["path"] is None or re.fullmatch(_PATH, m["path"]), f'{struct}.{name}: cannot read the path "{m["path"]}". '
            'Expected names with dots between them, such as "from.x"')
    return Field(name, m["path"] or name, ty, offset, SIZES[ty], count)


def _structs(text):
    found = {}
    for item in re.findall(_STRUCT, text):
        m = _HEAD.fullmatch(item)
        require(m, f"cannot read `{' '.join(item.split('[')[0].split())} [`. Expected struct NAME size BYTES [FIELDS], or "
                f"struct NAME size BYTES align N [FIELDS], for example {DECLARE}")
        name = m["name"]
        require(name not in found, f"the struct {name} is declared twice")
        require(m["fields"].strip(), f"{name}: a struct needs at least one field")
        fields = tuple(_field(name, field) for field in m["fields"].split(","))
        found[name] = Struct(name, _number(name, m["size"]),
                             _number(name, m["align"]) if m["align"] else max(f.size for f in fields), fields)
    return found


def _arguments(text, declared_structs):
    structs, numbers, at = [], [], 0
    while at < len(text):
        m = _ARGUMENT.match(text, at)
        shown = " ".join(re.match(r"[^)]*\)?", text[at:])[0].split())
        require(m or not re.search(r":\s*(?:rw|wo)Struct\b", shown), f"`{shown}`: only roStruct is supported. Structs that are "
                "written are not supported yet.")
        require(not re.search(r":\s*(?:roStruct\s+)?struct\s", shown), f"cannot read the argument `{shown}`. Leave out the "
                "word struct, for example (t : roStruct Token @ x0)")
        require(m, f"cannot read the argument `{shown}`. Expected a struct, (t : roStruct Token @ x0) or "
                "(t : roStruct Token @ x0 or null), or a number, (n : U32 @ x1). Arrays and tables cannot stand beside "
                "a struct")
        at = m.end()
        name, ty, reg = m["name"], m["type"], _number(m["name"], m["reg"][1:])
        if m["view"]:
            require(not numbers, f"the struct {name} stands behind a number. Structs come first, then numbers, in the certify line "
                    "and in the model. The registers stay as they are")
            require(ty in declared_structs, f"the struct {ty} is not declared. Add it below the layout line, for example "
                    f"{DECLARE.replace('Token', ty)}")
            structs.append(Pointer(name, declared_structs[ty], reg, bool(m["null"])))
        else:
            require(not m["null"], f'{name} is a number. Only a roStruct argument can have "or null"')
            require(ty not in declared_structs, f"{name}: a struct is passed by its address. Write ({name} : roStruct {ty} "
                    f"@ x{reg})")
            numbers.append(Number(name, reg, 64 if ty == "U64" else _bits(ty)))
    return tuple(structs), tuple(numbers)


def _all_used(structs, pointers):
    """Lean takes two structs with equal field sizes for one type. accept.lean keeps only the structs of the certify line apart, so
    there may be no others."""
    for name in structs:
        # With a second certify line in the file, its structs would pass here. So this needs the limit of one line, see interfaces.
        require(name in {p.struct.name for p in pointers}, f"The struct {name} is declared, but no argument of the certify line "
                "uses it. Remove it from the layout")


def interfaces(source):
    text = header_text(source)
    layout = _LAYOUT.search(text)
    require(layout, f"expected at least one struct below the layout line, for example {DECLARE}")
    rest = text[layout.end():]
    require(re.match(r"[ \t]*(?:\r?\n|\Z)", rest) and not re.match(r"\s*struct\b", rest),
            f"cannot read the text behind the last struct. Each struct has the form {DECLARE}, without a comma behind it")
    # The other readers want the layout on a line of its own.
    a, b = layout.span("structs")
    name, symbols = declarations(text[:a] + re.sub(r"[^\r\n]", " ", text[a:b]) + text[b:])
    # Needed by _all_used: accept.lean keeps apart only the structs of the certify line that it checks. Lift both limits or none.
    require(len(symbols) == 1, "a file with a struct can have only one certify line")
    structs = _structs(layout["structs"])
    require(name not in structs, f"the struct {name} has the name of the layout. Choose another name for the layout")
    clause = re.search(r"(?ms)^[ \t]*certify\b.*?(?=\bmodels\b|\Z)", text)[0]
    require(not re.search(r"\babi\s+loop\b", clause), "a function that reads structs has no loop clause. Loops are not "
            "supported with structs yet")
    m = _HEADER.search(text)
    require(m, "cannot read the certify line. A function that reads structs returns one number, as returns xN or as "
            f"returns U8, U16 or U32 @ xN. Expected for example {EXAMPLE}")
    pointers, numbers = _arguments(m["arguments"], structs)
    require(m["ret"] in RESULTS, f"the result type {m['ret']} is not supported. Expected returns U8, U16 or U32 @ xN, or "
            "returns xN for 64 bits")
    require(_number("frame", m["frame"]) == 0, "expected frame 0. A stack frame is not supported with structs yet")
    interface = StructInterface(pointers, numbers, _number("the result", m["result"][1:]), RESULTS[m["ret"]])
    _all_used(structs, pointers)
    return name, {m["symbol"]: interface}


def _parameter_types(text):
    """The types of a definition's parameters, from the text behind its name. Empty if one is not plainly written."""
    types, at = [], 0
    while at < len(text):
        if text[at].isspace():
            at += 1
        elif m := re.compile(r"\(([^():]+):(?!=)((?:[^():]|\([^():]*\))+)\)").match(text, at):
            types += [m[2]] * len(m[1].split())
            at = m.end()
        elif m := re.compile(r":(?!=)([^:|]*)").match(text, at):
            return types + re.split("→|->", m[1])[:-1]
        else:
            return types if text.startswith(":=", at) else []
    return []


def exchanged(source):
    """If the model takes the structs of the certify line in another order, what to tell the author. Else "".

    accept.lean refuses such a model, but only after the whole proof has been built. This compares names only. It is
    silent if a type is written in another way, such as an abbreviation of the author."""
    text = _headers(source)
    (abi,) = interfaces(source)[1].values()
    passed = [a.struct.name for a in abi.structs]
    model = re.search(rf"\bmodels\s+((?:{_IDENT}\.)*{_IDENT})", text[_HEADER.search(header_text(source)).start():])[1]
    define = r"(?<![\w.])(?:def|abbrev|structure|inductive|class|notation)\s+(?:[\w'!?]+\.)*{}(?![\w.'!?])"
    found = list(re.finditer(define.format(re.escape(model.split(".")[-1])), text))
    if len(found) != 1 or any(re.search(define.format(re.escape(name)), text) for name in passed):
        return ""
    taken = [re.sub(r"^Option\s+", "", t.strip().removeprefix("(").removesuffix(")").strip())
             for t in _parameter_types(text[found[0].end():])[:len(passed)]]
    if taken == passed or sorted(taken) != sorted(passed):
        return ""
    return (f"The certify line passes {', '.join(passed)} in this order, but `{model}` takes {', '.join(taken)}. Give both "
            "the same order")


def field_hint(source, log):
    """For a name that no struct has: Lean's own error shows the product behind the struct, not its name."""
    found = re.findall(r"Invalid field `([^`]+)`: The environment does not contain `(Prod|Option)\.", log)
    if not found or not declared(source):
        return ""
    structs = _structs(_LAYOUT.search(header_text(source))["structs"]).values()
    fields = ". ".join(f"{s.name} has {', '.join(f.name for f in s.fields)}" for s in structs)
    lines = []
    for name, kind in dict.fromkeys(found):
        if kind == "Prod":
            lines.append(f"No struct of your layout has a field {name}. {fields}.")
        elif any(f.name == name for s in structs for f in s.fields):
            lines.append(f"The field {name} is read from an argument with \"or null\", which is an Option. Write the model by "
                         f"cases: | some t => ... t.{name} ... | none => ...")
    return "\n".join(lines)
