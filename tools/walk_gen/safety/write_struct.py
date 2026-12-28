# SPDX-License-Identifier: Apache-2.0
"""NOT FULLY REVIEWED, see NOTE in write_run.py. Write the Lean proof for a function that updates one struct, from the ELF file and a header with the model.

    python3 -B -m tools.walk_gen.safety.write_struct FILE.elf SOURCE.txt NS OUTDIR

It writes OUTDIR/NS/Gen/Types.lean (the struct), NS/Author.lean (only the author's text), NS/Gen/Proof.lean (all the rest) and NS/request.json
(what the header says, for the acceptance).

A field is treated like one more register: it has a current value, a store changes it, and where two ways meet a field that differs gets
one name. A block ends behind every store, so no proof sees two stores: the next block holds for ANY memory with these contents.
Nothing here is trusted. Lean checks the proof, and the statement must be compared with the header by somebody else.
"""
from dataclasses import dataclass, replace
import json
import re
import sys
from pathlib import Path

from ..encodings import require
from ..render import operand
from . import divide_value, linked, scalar_blocks, struct_spec, value_tactic, word_checks
from .compose_render import branch_check
from .compose import Gap, check_rows, scalar_imports, step_at, Program
from .loop_memory import SIGNED
from .scalar import _live, _names, definition
from .scalar_flow import Flow, _Long
from .struct_flow import Case, Loads, Structs, _Decided, _LOGIC, _lanes, span
from .terminal import emit_exit
from .typed_spec import preserve_from

from . import write_example as example

# The names that Lean and the library define without a dot in front, one in each line. Written by names.lean from the module that a model imports.
LEAN = frozenset((Path(__file__).resolve().parent / "lean_names.txt").read_text().split())
WORDS = frozenset((Path(__file__).resolve().parent / "lean_words.txt").read_text().split())      # words of Lean's grammar: no name can be one of them


class Named:
    """A struct of the header. `lean` is its full name in Lean: an opened namespace cannot shadow it."""
    def __init__(self, struct):
        self.struct, self.lean = struct, "_root_." + struct.name

    def __getattr__(self, name):
        return getattr(self.struct, name)


CELL = 100      # Field k has the key CELL + k beside the registers 0 to 30.
BASE = "(struct0.base s)"


# The header.

@dataclass(frozen=True)
class Header:
    symbol: str
    name: str       # of the struct argument
    struct: object
    reg: int
    model: str
    text: str       # the author's Lean text
    order: tuple = ()       # the names of all arguments as the header lists them
    numbers: tuple = ()
    array: object = None
    bits: int = 0           # of the result in x0; 0 is void
    requires: tuple = ("true",)     # the tree that the acceptance gets; the Lean text is written from it
    layout: str = ""
    null: bool = False      # `or null`: the model gets and gives an Option

    @property
    def scope(self):
        return f"(all s t{len(self.struct.fields)}.length)" if self.array else "(all s)"

    def variables(self):
        """A readable name for each name in the proof: the fields, the array, and xN for a number."""
        # The names that the statements and proofs around these variables use: a field may be called `count` or `back`.
        own = {"needs", "one", "low_bits", "back", "between", "wide_zero", "wide_nat", "min_is", "max_is", "count'", "requires'"}
        taken, out = set(self.order) - {self.array.name if self.array else ""} | own, {}
        for k, name in enumerate([f.name for f in self.struct.fields] + ([self.array.name] if self.array else [])):
            while name in taken or re.fullmatch(r"[tvxy]\d*|value\d+|way\d+'", name):
                name += "'"
            taken.add(name)
            out[f"t{k}"] = name
        return out | {f"x{n.reg}": f"x{n.reg}" for n in self.numbers}

    def types(self):
        out = {f"t{k}": width(f) for k, f in enumerate(self.struct.fields)}
        return out | ({f"t{len(self.struct.fields)}": "List (BitVec 8)"} if self.array else {})

    def call(self, struct, array, number):
        """The arguments of the model in the order of the header."""
        by = {self.name: struct} | {n.name: number(n) for n in self.numbers} | ({self.array.name: array} if self.array else {})
        return " ".join(by[x] for x in self.order)

    def parts(self, y):
        """The result, the struct and the array in what the model gives."""
        keys = [k for k, there in (("result", self.bits), ("struct", True), ("array", self.array)) if there]
        if len(keys) == 1:
            return {"struct": y}
        return {k: f"{y}{'.2' * i}{'.1' if i < len(keys) - 1 else ''}" for i, k in enumerate(keys)}


@dataclass(frozen=True)
class Number:
    name: str
    bits: int
    reg: int

    def word(self, text):
        return text if self.bits == 64 else f"({text}.extractLsb' 0 {self.bits})"      # as `reg` in Claim.lean: 64 bits are the register itself


@dataclass(frozen=True)
class Array:
    """`d : rwArray U8 @ b.data length b.cap`. start and length are positions in the list of fields."""
    name: str
    start: int
    length: int


_CERTIFY = re.compile(r"(?ms)^[ \t]*certify\s+(?P<layout>\w+)\.(?P<symbol>\w+)\s*(?P<args>(?:\([^()]*\)\s*)+)(?P<rest>.*?)\bmodels\s+(?P<model>[\w.]+)(?P<tail>[^\n]*)")
_ARG = re.compile(r"\(\s*(?P<name>\w+)\s*:\s*(?P<view>\w+)\s+(?P<type>\w+)\s*@\s*x(?P<reg>\d+)(?P<null>\s+or\s+null)?\s*\)")
_NUMBER = re.compile(r"\(\s*(?P<name>\w+)\s*:\s*U(?P<bits>8|16|32|64)\s*@\s*x(?P<reg>\d+)\s*\)")
_ARRAY = re.compile(r"\(\s*(?P<name>\w+)\s*:\s*rwArray\s+U(?P<bits>\d+)\s*@\s*(?P<of>\w+)\.(?P<start>\w+)\s+length\s+(?P<by>\w+)\.(?P<length>\w+)\s*\)")
_REST = re.compile(r"(?s)\s*returns\s+(?:void|U(?P<bits>8|16|32|64)\s*@\s*x0)(?P<apart>\s+disjoint(?:\s+\w+)+?)??"
                   r"(?:\s+requires\s+(?P<requires>\(.*\)))?\s+frame\s+0\s+keeps\s+abi\s*")

def condition(text, name, struct, numbers):
    """`requires`: comparisons of fields and numbers, joined by ∧. Everything is read as a natural number. Anything else is refused."""
    if not text:
        return ("true",)
    words = re.findall(r"[A-Za-z_][\w.]*|\d\w*|≤|<=|<|∧|/\\|[()]|\S", text)
    fields, by = {f.name: f for f in struct.fields}, {n.name for n in numbers}
    expected = (f"Expected comparisons such as ({name}.{struct.fields[0].name}.toNat ≤ 10), with ≤ or <, joined by ∧. A side is a field of {name}, "
                "a number argument, both followed by .toNat, or a constant")

    def refuse(what):
        raise ValueError(f"cannot read `requires {' '.join(text.split())}`: {what}. {expected}")

    def take():
        return words.pop(0) if words else refuse("it ends too early")

    def side():
        w = take()
        if re.fullmatch(r"0|[1-9]\d*", w):
            return ("const", int(w))
        x = w.split(".")
        if x[-1] == "toNat" and len(x) == 3 and x[0] == name and x[1] in fields:
            return ("field", name, x[1]) if fields[x[1]].count == 1 else refuse(f"{name}.{x[1]} is an array, not one number")
        if x[-1] == "toNat" and len(x) == 2 and x[0] in by:
            return ("number", x[0])
        return refuse(f"`{w}` is not known here")

    def compare():
        if words and words[0] == "(":
            take()
            out = joined()
            return out if take() == ")" else refuse("a `)` is missing")
        a, w = side(), take()
        if w not in ("≤", "<=", "<"):
            refuse(f"`{w}` is not ≤ or <")
        return ("lt" if w == "<" else "le", a, side())

    def joined():
        a = compare()
        if words and words[0] in ("∧", "/\\"):
            take()
            return ("and", a, joined())
        return a
    out = joined()
    return refuse(f"`{words[0]}` is left over") if words else out


def condition_text(h):
    def show(x):
        if x[0] in ("and", "le", "lt"):
            return f"({show(x[1])} { {'and': '∧', 'le': '≤', 'lt': '<'}[x[0]]} {show(x[2])})"
        if x[0] == "field":
            return f"({h.struct.lean}.{x[2]} {x[1]}).toNat"
        return f"{x[1]}.toNat" if x[0] == "number" else str(x[1])
    return show(h.requires)


def request(h, fn):
    """What the header says, as constructor applications, and the code. The acceptance builds the claim from this and from nothing else."""
    t = h.struct
    struct = dict(name=h.name, type=t.name, use="update", at=["reg", h.reg], size=t.size, align=t.align, null=h.null,
                  fields=[dict(name=f.name, type=f.type, offset=f.offset, size=f.size, count=f.count) for f in t.fields])
    arrays = []
    if h.array:
        arrays = [dict(name=h.array.name, element="U8", use="update", at=["field", h.name, t.fields[h.array.start].name],
                       length=["field", h.name, t.fields[h.array.length].name])]
    header = dict(structs=[struct], arrays=arrays, numbers=[dict(name=n.name, reg=n.reg, bits=n.bits) for n in h.numbers], order=list(h.order),
                  overlap=[["disjoint", h.name, h.array.name]] if h.array else [], requires=h.requires,
                  result=[["bits", 0, h.bits]] if h.bits else [], stack=0, ends="counted")
    return {"symbol": h.symbol, "model": h.model, "header": header, "code": [fn.pc, list(fn.words)]}


def blank(source, found):
    """The source with the header lines emptied. Every other line keeps its number, so that Lean's line n + 1 is the author's line n."""
    comments = [c.span() for c in re.finditer(r"(?s)/-.*?-/", source)]
    for m in found:
        end = max([m.end(), *(e for b, e in comments if b < m.end() < e)])       # a comment that begins in the header line ends later
        source = source[:m.start()] + re.sub(r"[^\n]", " ", source[m.start():end]) + source[end:]
    return re.sub(r"(?m)^[ \t]+$", "", source)


def header(source):
    plain = re.sub(r"(?s)/-.*?-/|--[^\n]*", lambda m: re.sub(r"[^\n]", " ", m[0]), source)
    m = _CERTIFY.search(plain)
    require(m, "no certify line found. Write for example: certify Demo.f (r : rwStruct Range @ x0) returns void frame 0 keeps abi models f")
    structs = struct_spec._structs(plain[:m.start()])
    args = re.findall(r"\([^()]*\)", m["args"])
    numbers = tuple(Number(n["name"], int(n["bits"]), int(n["reg"])) for n in map(_NUMBER.fullmatch, args) if n)
    arrays = [x for x in map(_ARRAY.fullmatch, args) if x]
    pointers = [x for x in args if not _NUMBER.fullmatch(x) and not _ARRAY.fullmatch(x)]
    order = tuple(re.match(r"\(\s*(\w*)", x)[1] for x in args)
    require(len(set(order)) == len(order), "two arguments have the same name. Give each its own")
    structs_here = [re.match(r"\(\s*(\w*)", x)[1] for x in pointers if re.search(r":\s*(?:ro|rw|wo)Struct\b", x)]
    require(len(structs_here) < 2, f"the header has {len(structs_here)} struct pointers ({', '.join(structs_here)}), and the function writes. This is not "
            "supported yet: the caller could pass the same address twice, and the check for equal pointers is not built. A function that takes "
            "one struct pointer, and the values that it needs from the others as numbers, can be certified")
    require(len(pointers) == 1 and len(arrays) <= 1, "this version supports exactly one struct that the function updates, numbers such as "
            "(c : U8 @ x1), and at most one array such as (d : rwArray U8 @ b.data length b.cap). It cannot read "
            f"{' '.join(pointers) or 'a struct in this header'}. If the function takes more, there is no certificate for it yet")
    a = _ARG.fullmatch(pointers[0])
    require(a, f"cannot read the argument `{pointers[0]}`. Expected (r : rwStruct Range @ x0)")
    name, view, ty = a["name"], a["view"], a["type"]
    require(view != "roStruct", f"{name} is roStruct: only read. This generator is for functions that write. Use the one for read-only structs, "
            f"or write rwStruct if the function changes {name}")
    require(view != "woStruct", f"{name} is woStruct: filled on every path. This is not supported yet. If the caller always passes a struct whose "
            "bytes can be read, you can write rwStruct; your model then gets the old contents and may ignore them")
    require(view == "rwStruct", f"unknown view {view}. Expected rwStruct")
    require("padding open" not in m["rest"], "`padding open` is not supported yet. Leave it out: the certificate then also says that the padding "
            "keeps its bytes, and code that writes padding is refused")
    rest = _REST.fullmatch(m["rest"])
    require(rest, f"cannot read `{' '.join(m['rest'].split())}`. Expected for example: returns void frame 0 keeps abi, or: returns U32 @ x0 "
            "disjoint b d requires (b.len.toNat ≤ b.cap.toNat) frame 0 keeps abi. A stack frame is not supported yet; another optimization level "
            "may give code without one")
    require(ty in structs, f"the struct {ty} is not declared. Add it above, for example struct {ty} size 8 [lo : U32 @ 0, hi : U32 @ 4]")
    for s in structs:
        require(s not in LEAN, f"the struct name {s}: Lean itself already has a definition with this name. Choose another name, for example {s}T. It need "
                "not be the name in your C source")
    for s, kind in [*((s, "struct") for s in structs), *((f.name, "field") for f in structs[ty].fields), *((x, "argument") for x in order)]:
        require(s not in WORDS, f"the {kind} name {s} is a word of Lean's own language, so it cannot be a name in this file. Choose another name, for example "
                f"{s}_" + (f'. Give the name of your source in quotes behind it: {s}_ "{s}" : ...' if kind == "field" else ""))
    declared = {f.name for f in structs[ty].fields}
    for f in sorted(declared):
        require(f not in ("of", "parts", "BitVec") and not (f.startswith("with_") and f[5:] in declared),
                f"the field name {f}: the tool itself uses this name for the struct. Choose another one and give the name of your "
                f'source in quotes, for example {f}_ "{f}" : ...')
    require(not _CERTIFY.search(plain, m.end()), "two certify lines. Write one file for each function")
    # Nothing in these two lines may be dropped without a word.
    tail = m["tail"]
    require(not tail or tail[0].isspace(), f"cannot read the model name `{m['model']}{(tail.split() or [''])[0]}`. Use letters, digits, _ and dots only")
    more = " ".join(tail.split()) or " ".join((re.match(r"\s*(by\b[^\n]*)", plain[m.end():]) or [""])[0].split())
    require(not more, f"`{more}` behind `models {m['model']}` is not supported for a function that writes a struct: the tool writes the whole proof "
            "itself and would not use it. Leave it out")
    first = re.search(r"(?m)^[ \t]*layout\b[^\n]*", plain[:m.start()])
    if first:
        line = " ".join(first[0].split())
        named = re.fullmatch(r"layout (\w+) from \w+ using AAPCS64", line)
        require(named, f"cannot read `{line}`. Expected for example: layout {m['layout']} from image using AAPCS64")
        require(named[1] == m["layout"], f"the layout line names {named[1]}, but the certify line names {m['layout']}. Use the same name in both")
    text = blank(source, [m, *([first] if first else []), *re.finditer(rf"(?m)^[ \t]*{struct_spec._STRUCT}", plain[:m.start()])])
    regs = [int(a["reg"]), *(n.reg for n in numbers)]
    require(len(set(regs)) == len(regs) and max(regs) < 8, "each argument needs its own register x0 to x7. Correct the numbers behind @")
    array, t = None, Named(structs[ty])
    if arrays:
        x, = arrays
        fields = {f.name: (k, f) for k, f in enumerate(t.fields)}
        require(x["bits"] == "8", f"{x['name']} is an array of U{x['bits']}. Only U8 is supported yet for an array that is written through a "
                "pointer in a struct")
        require(x["of"] == x["by"] == name, f"{x['name']} must start at a field of {name} and have a field of {name} as its length")
        for f in (x["start"], x["length"]):
            require(f in fields, f"{name}.{f} is not a field of {ty}. Its fields are {', '.join(fields)}")
        require((fields[x["start"]][1].size, fields[x["start"]][1].count) == (8, 1), f"{name}.{x['start']} is not a field of 8 bytes, so it "
                "cannot hold a pointer. Declare it as U64")
        require(fields[x["length"]][1].count == 1, f"{name}.{x['length']} is an array. The length must be one number")
        words = (rest["apart"] or "").split()
        require(sorted(words) == sorted(["disjoint", name, x["name"]]), f"the proof needs that {x['name']} does not lie inside {name}. If that is "
                f"true in your program, write: disjoint {name} {x['name']}")
        array = Array(x["name"], fields[x["start"]][0], fields[x["length"]][0])
    else:
        require(not rest["apart"], "`disjoint` needs two areas, and the header has only one. Leave it out")
    require(not (a["null"] and (array or rest["requires"])), f"{name} is `or null`. Together with " + ("an array behind it" if array else "`requires`")
            + " this is not supported yet. You can leave out `or null`: the certificate then covers only calls in which "
            f"{name} is not NULL")
    return Header(m["symbol"], name, t, int(a["reg"]), m["model"], text, order, numbers, array, int(rest["bits"] or 0),
                  condition(rest["requires"], name, t, numbers), m["layout"], bool(a["null"]))


# The blocks.

def program(rows, inputs):
    """scalar_blocks.program, with a cut behind every store."""
    rows = tuple(rows)
    check_rows(rows)
    nodes = []
    for node in scalar_blocks.order(rows):
        start, body = node.start, []
        for i in node.body:
            body.append(i)
            if rows[i].tag.startswith("st") and (i != node.body[-1] or node.last is not None):
                nodes.append(scalar_blocks.Node(start, tuple(body), None, "next", (i + 1,)))
                start, body = i + 1, []
        nodes.append(replace(node, start=start, body=tuple(body)))
    parts = tuple(s for node in nodes for s in scalar_blocks.segments(node))
    steps = {i: step_at(i, rows[i], [s for s in parts if i in s.words]) for node in nodes for i in node.words}
    scalar_blocks._bound(nodes, steps, inputs, parts)
    nodes = tuple(replace(node, steps=tuple(steps[i] for i in node.words)) for node in nodes)
    return Program(rows, None, nodes, parts, {}, frozenset().union(*(s.writes for s in steps.values())),
                   tuple(i for i, row in enumerate(rows) if row.tag == "ret"), inputs)


def program_or_advice(rows, h):
    try:
        return program(rows, {h.reg: BASE} | {n.reg: f"x{n.reg}" for n in h.numbers})
    except Gap as gap:
        m = re.search(r"unbound registers \[([\d, ]+)\]", str(gap))
        if not m:
            raise
        names = " and ".join("x" + r.strip() for r in m[1].split(","))
        raise ValueError(f"the code of {h.symbol} uses {names}, but the header does not declare an argument there. If an argument is "
                         "passed in another register, correct the number behind @. If the function has one more argument, declare it, for "
                         "example (c : U8 @ x1)") from None


def width(f):
    return f"BitVec {8 * f.size}" if f.count == 1 else f"Vector (BitVec {8 * f.size}) {f.count}"


@dataclass(frozen=True)
class OneCase(Case):
    """One struct, there or not (NULL). The fields, and the array as one more, stand beside the registers."""
    header: object = None

    @property
    def scalar_inputs(self):
        h = self.header
        fields = {CELL + k: x for k, x in enumerate(h.types())} if self.present[0] else {}
        return {h.reg: BASE if self.present[0] else "0#64"} | fields | {n.reg: f"x{n.reg}" for n in h.numbers}


class Memory(Loads):
    """The load or the store of one block."""
    def __init__(self, case, entry, rows):
        super().__init__(case)
        self.entry, self.rows = entry, rows
        self.pointers = {BASE: 0} if case.present[0] else {}
        self.held = None        # the proof about the memory behind the store
        self.header = case.header
        self.ways = []          # the conditions under which this block runs
        self.index = []         # one theorem for each store into the array: the place lies inside
        self.areas = f"(InAreas {self.header.scope})"
        self.inside = "(inside0 s _)" if self.header.array else "(inside0 s)"

    def settle(self, word, row, prop):
        p, = self.case.interface.structs
        if re.search(re.escape(BASE) + r" (=|≠) 0", prop) and not p.null:
            raise Gap(word, row.tag, "struct", f"the code tests whether {p.name} is NULL, but the header does not allow NULL. Write ({p.name} : "
                      f"rwStruct {p.struct.name} @ x{p.reg} or null). The model then gets an Option {p.struct.name} and gives one back")
        short, used = super().settle(word, row, prop)
        if BASE in short:
            raise Gap(word, row.tag, "struct", f"the code compares the address {p.name} with something. This is not supported. Compare fields "
                      "instead, or move the comparison to the caller")
        return short, used

    def seen(self, prop, short, used):
        facts = ["eq_self" if x == "eq_self" else f"(show ({BASE} = 0#64) = False from {x})" for x in used]
        return f"(show ({prop}) = ({short}) by simp only [{', '.join(facts)}, {_LOGIC}])"

    def computed(self, word, row, text, values):
        # The message of this form does not say yet what the processor does where C promises nothing.
        for mask, value, name in UNKNOWN if row.tag in ("udiv", "sdiv") else ():
            if row.word & mask == value:
                raise Gap(word, row.tag, "struct", f"the code uses {name}. For a function that writes a struct it is not supported yet")
        super().computed(word, row, text, values)

    def contents(self, values):
        p, = self.case.interface.structs
        return contents(p.struct, [values[CELL + k] for k in range(len(p.struct.fields))])

    def _reach(self, word, row, step, values):
        def gap(reason):
            return Gap(word, row.tag, "struct", reason)
        rn, size, lanes, off, wb = step.access
        p, = self.case.interface.structs
        verb = "writes" if row.tag.startswith("st") else "loads"
        text = values.get(rn, "")
        if text != BASE:
            if self.missing and text == "0#64":
                raise gap(f"the code {verb} through {p.name} also when {p.name} is NULL. The header says `or null`. Leave `or null` out if the caller "
                          "never passes NULL; otherwise the function has an error")
            if BASE in text:
                raise gap(f"the code computes an address from {p.name} and {verb} there. This is not supported yet. Compilers do this for a field "
                          "that lies far from the beginning, or for an array inside the struct with a variable index. A smaller struct can help")
            field = re.fullmatch(r"t(\d+)", text)
            if field and int(field[1]) < len(p.struct.fields):
                f = p.struct.fields[int(field[1])].name
                raise gap(f"the code {verb} through the pointer in {p.name}.{f}, and the header does not say what lies there. For an array of "
                          f"bytes whose length is a field, declare for example (d : rwArray U8 @ {p.name}.{f} length {p.name}.cap)")
            raise gap(f"the code {verb} through an address that is not {p.name}. Only {p.name} is declared. If the address comes from a field "
                      "or from another argument, there is no certificate for it yet")
        if off is None:
            raise gap(f"the place in {p.name} depends on a register. Only fixed places are supported. An array with a variable index inside a "
                      "struct has no certificate yet")
        if wb is not None:
            raise gap(f"the instruction also moves the pointer {p.name}. This is not supported yet. Another optimization level "
                      "may give code without it")
        whole, t = size * len(_lanes(lanes)), p.struct
        what = f"the code {verb} {span(off, whole)} of {p.name}"
        if off < 0 or off + whole > t.size:
            raise gap(f"{what}, but {t.name} has only {t.size} bytes (0 to {t.size - 1}). If {t.size} is the size in your source, your function "
                      "has an error. If not, correct the size in the header")
        if t.align % size:
            raise gap(f"{what} at an address that need not be a multiple of {size}, because {t.name} has align {t.align}. If your source type has "
                      "a larger alignment, write it in the header: struct NAME size N align M")
        return p, off, size, _lanes(lanes), whole, what

    def _met(self, word, row, p, low, size, what):
        """The fields that the bytes touch, and the bytes in no field."""
        touched = [(m, f) for m, f in enumerate(p.struct.fields) if f.offset < low + size and low < f.end]
        inside = {b for _, f in touched for b in range(f.offset, f.end)}
        bare = [b for b in range(low, low + size) if b not in inside]
        if bare:
            raise Gap(word, row.tag, "struct", f"{what}. Byte {bare[0]} is in no field of {p.struct.name}. If your source has a field there, declare "
                      "it in the header. If it is padding: `padding open` is not supported yet, so declare the padding as a field and say in your "
                      "model what it holds afterwards")
        return touched

    def load(self, i, word, row, step, values, snap, g, base):
        h = self.header
        if h.array and values.get(step.access[0]) == f"t{h.array.start}":
            self.texts += [""] * (i + 1 - len(self.texts))
            return self._element(i, word, row, step, values, snap, g, base), []
        p, off, size, lanes, whole, what = self._reach(word, row, step, values)
        self.texts += [""] * (i + 1 - len(self.texts))
        pre, post, store = snap(i), snap(i + 1), row.tag.startswith("st")
        address = f"(baseOf ({pre}).g ({pre}).sp {step.access[0]} + BitVec.ofInt 64 ({off}))"
        lines = [f"have base{word} : {g(i)}[{step.access[0]}] = {BASE} := {base}",
                 f"have addr{word} : {address} = {BASE} + BitVec.ofNat 64 {off} := congrArg (fun z => z + BitVec.ofInt 64 ({off})) base{word}",
                 f"have span{word} : SpanAt {self.areas} {address} {whole} {size} := by",
                 f"  rw [addr{word}]",
                 f"  exact given0.span {self.inside} (by decide) (by decide) (by decide)"]
        if store:
            return lines + self._store(i, word, row, p, off, size, lanes, whole, what, values, pre, post, g, address), []
        return self._load(i, word, row, p, off, size, lanes, whole, what, values, pre, snap, g, address, lines)

    def _load(self, i, word, row, p, off, size, lanes, whole, what, values, pre, snap, g, address, lines):
        def gap(reason):
            return Gap(word, row.tag, "struct", reason)
        if row.tag in SIGNED:
            raise gap(f"{what} and extends the sign. This is not supported yet for structs. In C this comes from a signed field that is used in a "
                      "wider computation. A signed field that is loaded without extension can be used")
        names, loaded, target = [], [], g(i)
        for j, rt in enumerate(lanes):
            low = off + size * j
            touched = self._met(word, row, p, low, size, what)
            m, f = touched[0]
            if len(touched) > 1 or f.size != size:
                raise gap(f"{what}: one register receives " + (f"a part of the field {f.name}" if len(touched) == 1 else "several fields: " +
                          ", ".join(f.name for _, f in touched)) + ". This is not supported yet. Declare the fields as wide as the code loads them, "
                          "if that is right for your source")
            e = (low - f.offset) // size
            value = values[CELL + m] if f.count == 1 else f"({values[CELL + m]}[{e}])"
            at = "mem.parts" + ".2" * m + f".1 {e} (by decide)"
            lines += [f"have field{word}_{j} : Versions.wordView V ({BASE} + BitVec.ofNat 64 {low}) {size} {value} := {at}"]
            names.append(value)
            wide = value if size == 8 else f"(BitVec.setWidth 64 {value})"
            loaded.append((rt, wide))
            target = f"({target}.setIfInBounds {rt} {wide})"
        data, view = names[0], f"field{word}_0"
        if len(lanes) == 2:
            data = f"({'IsaWitness.Release.Export.SvebM1b.pair16' if size == 8 else 'Pair32.pair8'} {names[0]} {names[1]})"
            view = f"({'two_longs' if size == 8 else 'two_words'} field{word}_0 (by rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact field{word}_1))"
        self.data += names
        self.texts[i] = "".join(" " + x for x in names)
        rule = "Transfer.loadX _" if size == 8 else "IsaWitness.Release.Export.Entry.CallSafety.Transfer.loadW _ (by decide)"
        lines += [f"have perm{word} : ReadOK s {pre}.V {address} {whole} {data} := by",
                  f"  rw [addr{word}]",
                  f"  exact given0.loadNow (Or.inr rfl) (by decide) {view}",
                  f"have write{i} : {snap(i + 1)}.g = {target} :=" + (" rfl" if len(lanes) == 2 else
                  f" congrArg (fun z => {g(i)}.setIfInBounds {lanes[0]} z) ({rule})")]
        return lines, loaded

    def _read(self, i, reg):
        rules = [f"write{n}" for n in range(i - 1, -1, -1)]
        known = [f"h{reg}"] if reg in self.entry.rules else []
        return (known[0] if not rules else "by simp (disch := decide +kernel) only [" + ", ".join(
            [*rules, "Vector.getElem_setIfInBounds_ne", "Vector.getElem_setIfInBounds_self", *known]) + "]")

    def _element(self, i, word, row, step, values, snap, g, base):
        """A store of one byte into the array whose pointer is a field."""
        h, a, cell = self.header, self.header.array, CELL + len(self.header.struct.fields)
        ys, start, length = f"t{cell - CELL}", f"t{a.start}", f"t{a.length}"

        def gap(reason):
            return Gap(word, row.tag, "array", reason)
        if not row.tag.startswith("st"):
            raise gap(f"the code loads from {a.name}. This is not supported yet for an array behind a pointer in a struct; only stores are")
        if row.tag != "strbReg":
            raise gap(f"this kind of store into {a.name} is not supported yet. Only single bytes at a variable place, {a.name}[i] = c, are")
        rm, option, shift, rn, rt = row.fields
        place, new = values.get(rm), values.get(rt) if rt != 31 else "0#64"
        if option == 6:
            raise gap(f"the store takes the index into {a.name} from a 32-bit number with a sign. This is not supported yet. An unsigned index, such as "
                      "size_t or uint32_t in C, avoids it")
        if option not in (2, 3) or shift:
            raise gap(f"the store into {a.name} uses a form of the index (SXTX, or LSL #0 written out) that is not supported")
        if place is None:
            raise gap(f"nothing is known about x{rm}, which is the index into {a.name}. If it is an argument, declare it in the header, for example "
                      f"(i : U64 @ x{rm})")
        if new is None:
            raise gap(f"nothing is known about x{rt}, which is stored in {a.name}. If it is an argument, declare it in the header, for example "
                      f"(c : U8 @ x{rt})")
        if BASE in new:
            raise gap(f"the code stores the address {h.name} in {a.name}. Models do not see addresses, so this is not supported")
        known = set(h.variables())
        if not _names(place) <= known:
            raise gap(f"the index into {a.name} is computed first ({place}). In this version it must be a field or an argument as it was at the call")
        pre, post = snap(i), snap(i + 1)
        raw, base_ = place, f"baseOf ({pre}).g ({pre}).sp {rn}"
        if option == 2:                         # UXTW: the lower 32 bits. A field of at most 32 bits is all of them.
            whole = re.fullmatch(r"\(BitVec\.setWidth 64 t\d+\)", raw)
            place = raw if whole else f"(BitVec.setWidth 64 (BitVec.setWidth 32 {raw}))"
            address = f"({base_} + regOffsetG {rm} 2 0 ({pre}).g)"
            same = "by simp (disch := decide) only [back, between]" if whole else "rfl"
            rule, index = "array_address_narrow", f"(show {g(i)}[{rm}] = {raw} from at{word}) ({same})"
        else:
            address = f"({base_} + IsaWitness.Release.Export.KitL1.rd64G {rm} ({pre}).g)"
            rule, index = "array_address", f"(show IsaWitness.Release.Export.KitL1.rd64G {rm} ({pre}).g = {place} from at{word})"
        byte = "0#8" if rt == 31 else f"(({new}).extractLsb' 0 8)"
        why = "rfl" if rt == 31 else f"data_b {g(i)} {rt} (by decide) (show {g(i)}[{rt}] = {new} from {self._read(i, rt)})"
        ways = "".join(f" way{k}" for k in range(len(self.ways)))
        variables = h.variables()
        put = lambda text: re.sub(r"\b[tx]\d+\b", lambda m: variables[m[0]], text)
        hyps = [f"(count' : {length}.toNat = {ys}.length)", *([f"(requires' : {allow(h)})"] if h.requires != ("true",) else []),
                *(f"(way{k}' : {w})" for k, w in enumerate(self.ways))]
        self.index.append(f"""/-- Word {word} writes `{a.name}` at the place on the left: it must lie inside `{a.name}`. If this fails, the code can write outside, or the
header says too little: `requires` must exclude the bad calls. -/
theorem index{word} {binders(h)}
    {put(' '.join(hyps))} :
    ({put(place)}).toNat < {put(ys)}.length := by
  write_gen_index [{', '.join([*(['needs'] if h.requires != ("true",) else []), *struct_names(h.struct)])}]""")
        field = lambda k: "(given0.holds (Or.inr rfl))" + ".2" * k + ".1 0 (by decide)"
        names = " ".join(variables)
        values_before = values[cell]
        values[cell] = f"({values_before}.set ({place}).toNat {byte})"
        self.held = f"hold{word}.1 hold{word}.2.1 hold{word}.2.2"
        after = f"(array0.place.address s + BitVec.ofNat 64 (1 * ({place}).toNat))"
        and_allow = " allow" if h.requires != ("true",) else ""
        return [f"have base{word} : {g(i)}[{rn}] = {start} := {base}",
                f"have at{word} : {g(i)}[{rm}] = {raw} := {self._read(i, rm)}",
                f"have count{word} : {length}.toNat = {ys}.length := given1.count_field given0 ({field(a.length)})",
                f"have index : ({place}).toNat < {ys}.length := index{word} {names} count{word}{and_allow}{ways}",
                f"have addr{word} : {address} = {after} :=",
                f"  {rule} (show {base_} = {start} from base{word}) (given0.pointer ({field(a.start)}))",
                f"    {index}",
                f"have span{word} : SpanAt {self.areas} {address} 1 1 := by",
                f"  rw [addr{word}]",
                "  exact given1.span (inside1 s _) index",
                f"have perm{word} : WriteNormalOK E s {address} 1 := by",
                f"  rw [addr{word}]",
                "  exact given1.store (by decide) index",
                f"have write{i} : {post}.g = {g(i)} := rfl",
                f"have data{word} : Sail.BitVec.castWidth (m := 1 * 8) (IsaWitness.Forms.Impl.LdstKit.storeData 8 {rt} (IsaWitness.Release.Export.KitL1.onGpr {g(i)})) = {byte} := {why}",
                f"have hold{word} : BlockHolds s struct0 {post}.V {self.contents(values)} ∧ OthersUnchanged s {h.scope} {post}.V ∧",
                f"    ArrayHolds s array0 {post}.V {ys}.length {values[cell]} :=",
                f"  array_store (b := struct0) (a := array0) (i := ({place}).toNat) addr{word} data{word} mem rest arr sep given0.low given1.low index",
                "    (by decide) (by decide)"]

    def _store_two(self, i, word, row, p, off, size, lanes, whole, what, values, post, g, address):
        """stp: two registers into two fields that lie side by side. For the proof it is ONE store of both, and each field takes its half."""
        def gap(reason):
            return Gap(word, row.tag, "struct", reason)
        kind, join, lib = {4: ("w", "Pair32.pair8", "IsaWitness.Release.Export.KitStp.stpLEW"), 8: ("x", "IsaWitness.Release.Export.SvebM1b.pair16", "IsaWitness.Release.Export.KitStp.stpLE")}[size]
        store = "IsaWitness.Forms.Impl.LdstKit.storeData"
        halves, why, hit = [], [], {}
        for j, rt in enumerate(lanes):
            low = off + size * j
            touched = self._met(word, row, p, low, size, what)
            m, f = touched[0]
            if len(touched) > 1 or (f.offset, f.size, f.count) != (low, size, 1):
                raise gap(f"{what} with one instruction (stp), {size} bytes from each register. Bytes {low} to {low + size - 1} are not exactly "
                          f"one field. This is not supported yet. The fields there are {', '.join(f.name for _, f in touched)}")
            hit[m] = j
            if rt == 31:
                halves.append(f"0#{8 * size}")
                why.append("rfl")
                continue
            held = values.get(rt)
            if held is None:
                raise gap(f"{what}, but nothing is known about x{rt}. The function may use a register that the caller did not set: declare the "
                          "argument in the header")
            if BASE in held:
                raise gap(f"the code stores the address {p.name} in memory. Models do not see addresses, so this is not supported")
            halves.append(held if size == 8 else f"(({held}).extractLsb' 0 32)")
            why.append(f"(half_{kind} {g(i)} {rt} (by decide) (show {g(i)}[{rt}] = {held} from {self._read(i, rt)}))")
        before, new = self.contents(values), f"({join} {halves[0]} {halves[1]})"
        up = "trivial"
        for m in reversed(range(len(p.struct.fields))):
            if m in hit:
                values[CELL + m] = halves[hit[m]]
                side = ("lo", "hi")[hit[m]]
                up = f"(Updated.hit (by decide) (by decide) (two_{kind}_{side} {halves[0]} {halves[1]}) {up})"
            else:
                up = f"(Updated.miss (by decide) {up})"
        several = self.header.array is not None
        self.held = f"hold{word}.1 hold{word}.2" + (f".1 hold{word}.2.2" if several else "")
        n = f"t{len(p.struct.fields)}"
        more = f" ∧\n    ArrayHolds s array0 {post}.V {n}.length {values[CELL + len(p.struct.fields)]}" if several else ""
        lemma = (f"struct_store_beside (b := struct0) (a := array0) (x := {before}) (off := {off}) (v := {new}) addr{word} data{word} mem rest arr sep "
                 "given0.low given1.low (by decide) (by decide)" if several else
                 f"struct_store (b := struct0) (x := {before}) (off := {off}) (v := {new}) addr{word} data{word} mem rest (inside0 s) (by decide) (by decide)")
        data = f"{lib} ({store} {8 * size} {lanes[0]} (IsaWitness.Release.Export.KitL1.onGpr {g(i)})) ({store} {8 * size} {lanes[1]} (IsaWitness.Release.Export.KitL1.onGpr {g(i)}))"
        return [f"have perm{word} : WriteNormalOK E s {address} {whole} := by",
                f"  rw [addr{word}]",
                "  exact given0.store (by decide) (by decide)",
                f"have write{i} : {post}.g = {g(i)} := rfl",
                f"have data{word} : ({data} : BitVec ({whole} * 8)) = {new} := two_{kind} {why[0]} {why[1]}",
                f"have hold{word} : BlockHolds s struct0 {post}.V {self.contents(values)} ∧ OthersUnchanged s {self.header.scope} {post}.V{more} :=",
                f"  {lemma}",
                f"    (by decide) (by decide) (fun _ => by decide) {up}"]

    def _store(self, i, word, row, p, off, size, lanes, whole, what, values, pre, post, g, address):
        def gap(reason):
            return Gap(word, row.tag, "struct", reason)
        if len(lanes) == 2:
            return self._store_two(i, word, row, p, off, size, lanes, whole, what, values, post, g, address)
        rt, = lanes
        touched = self._met(word, row, p, off, size, what)
        for _, f in touched:
            if f.count > 1:
                raise gap(f"{what}, in the array {f.name}. Stores into an array inside a struct are not supported yet. If the array is short, you "
                          "can declare each element as a field of its own")
            if not (off <= f.offset and f.end <= off + size):
                raise gap(f"{what}, which is only a part of the field {f.name}. This is not supported yet. Declare the parts as fields of their "
                          "own, if your source has them")
        kind = {1: "b", 2: "h", 4: "w", 8: "x"}[size]
        store = "IsaWitness.Forms.Impl.LdstKit.storeData"
        if rt == 31:
            new, why = f"0#{8 * size}", "rfl"
        else:
            held = values.get(rt)
            if held is None:
                raise gap(f"{what}, but nothing is known about x{rt}. The function may use a register that the caller did not set: declare the "
                          "argument in the header")
            if BASE in held:
                raise gap(f"the code stores the address {p.name} in memory. Models do not see addresses, so this is not supported")
            new = held if size == 8 else f"(({held}).extractLsb' 0 {8 * size})"
            read = self._read(i, rt)
            why = f"data_{kind} {g(i)} {rt} (by decide) (show {g(i)}[{rt}] = {held} from {read})"
        before = self.contents(values)
        up, met = "trivial", dict(touched)
        for m in reversed(range(len(p.struct.fields))):
            f = p.struct.fields[m]
            if m not in met:
                up = f"(Updated.miss (by decide) {up})"
            elif (f.offset, f.size) == (off, size):
                values[CELL + m] = new
                up = f"(Updated.field {up})"
            else:
                values[CELL + m] = f"(({new}).extractLsb' {8 * (f.offset - off)} {8 * f.size})"
                up = f"(Updated.hit (by decide) (by decide) rfl {up})"
        several = self.header.array is not None
        self.held = f"hold{word}.1 hold{word}.2" + (f".1 hold{word}.2.2" if several else "")
        n = f"t{len(p.struct.fields)}"
        more = f" ∧\n    ArrayHolds s array0 {post}.V {n}.length {values[CELL + len(p.struct.fields)]}" if several else ""
        lemma = (f"struct_store_beside (b := struct0) (a := array0) (x := {before}) (off := {off}) (v := {new}) addr{word} data{word} mem rest arr sep "
                 "given0.low given1.low (by decide) (by decide)" if several else
                 f"struct_store (b := struct0) (x := {before}) (off := {off}) (v := {new}) addr{word} data{word} mem rest (inside0 s) (by decide) (by decide)")
        return [f"have perm{word} : WriteNormalOK E s {address} {whole} := by",
                f"  rw [addr{word}]",
                "  exact given0.store (by decide) (by decide)",
                f"have write{i} : {post}.g = {g(i)} := rfl",
                f"have data{word} : Sail.BitVec.castWidth (m := {size} * 8) ({store} {8 * size} {rt} (IsaWitness.Release.Export.KitL1.onGpr {g(i)})) = {new} := {why}",
                f"have hold{word} : BlockHolds s struct0 {post}.V {self.contents(values)} ∧ OthersUnchanged s {self.header.scope} {post}.V{more} :=",
                f"  {lemma}",
                f"    (by decide) (by decide) (fun _ => by decide) {up}"]


def contents(struct, texts):
    return "(" + ", ".join([*(x if f.count > 1 else f"#v[{x}]" for f, x in zip(struct.fields, texts, strict=True)), "()"]) + ")"


def binders(h):
    """The fields, the array and the registers of the numbers, with their types."""
    types, names = h.types(), h.variables()
    return " ".join(f"({name} : {types.get(x, 'BitVec 64')})" for x, name in names.items())


def allow(h):
    fields = " ".join(f"t{k}" for k in range(len(h.struct.fields)))
    return "needs " + h.call(f"({h.struct.lean}.of {fields})", f"t{len(h.struct.fields)}", lambda n: n.word(f"x{n.reg}"))


def struct_names(t):
    return [f"{t.lean}.{x}" for f in t.fields for x in (f.name, "with_" + f.name)] + [f"{t.lean}.of"]


# The proof.

class Writes(Flow):
    structs = True

    def __init__(self, rows, header, there=True):
        self.header, self.there, self.known = header, there, {}
        pointer = struct_spec.Pointer(header.name, header.struct, header.reg, header.null)
        case = OneCase(struct_spec.StructInterface((pointer,), (), 0, 64), (there,), header)
        self.fields = header.struct.fields if there else ()
        self.fixed = list(header.types()) if there else []
        self.cells = len(self.fixed)
        self.inputs = [f"x{n.reg}" for n in header.numbers]
        self.memory, self.ways = {}, {}
        self.scope = f"(InAreas {header.scope})"
        self.final = "(Final s" + (f" {self.fixed[-1]}.length)" if header.array else ")")
        self.given = " given0" + (" given1 sep" if header.array else "") + (" allow" if header.requires != ("true",) else "")
        if not there:
            self.scope, self.final, self.given = "(InAreas (noStruct s))", "(FinalNull s)", ""
        self.shape = (f"BitVec {header.bits}" if header.bits else "Unit") if not there else " × ".join([*([f"BitVec {header.bits}"] if header.bits else []), "Contents parts0", *(["List (BitVec 8)"] if header.array else [])])
        self.whole = program_or_advice(rows, header)
        while True:
            try:
                super().__init__(rows, case, Structs._left(self))
                break
            except _Decided as found:
                self.known[found.block] = found.taken

    def _meet(self):
        self.types = self.header.types() if self.there else {}
        self.facts = {}
        super()._meet()

    def _live(self):
        self.result = 0 if self.header.bits else None
        super()._live()
        for live in self.live.values():
            live.discard(None)
            live.update(CELL + k for k in range(self.cells))

    def _loads(self, b):
        self.memory[b] = Memory(self.case_of(), self.at[b], self.rows)
        self.memory[b].ways = self.ways[b] = self._known_ways(b)
        return self.memory[b]

    def _known_ways(self, b):
        """Conditions that hold on every way to b, if they speak only of what was given at the call."""
        found = None
        for p in self.order:
            node = self.nodes[p]
            for k, j in enumerate(node.successors):
                if j != b:
                    continue
                here = list(self.ways[p])
                if node.kind == "branch":
                    prop = self.prop[p][0]
                    if _names(prop) <= {*self.fixed, *self.inputs}:
                        here.append(prop if k == 0 else f"¬ ({prop})")
                found = here if found is None else [w for w in found if w in here]
        return list(dict.fromkeys(found or []))

    def case_of(self):
        return self.interface

    def _values(self):
        super()._values()
        for fresh in self.joins.values():
            for key, y in fresh.items():
                if key >= CELL:
                    self.types[y] = self.types[self.fixed[key - CELL]]
        for b in self.order:
            if self.nodes[b].kind == "known":
                self.facts[b] = self._condition(self.nodes[b], self.out[b])

    def _condition(self, node, done):
        prop, lines = super()._condition(node, done)
        word, loads = node.last, self.memory[node.start]
        short, used = loads.settle(word, self.rows[word], prop)
        if used:
            ready = lines[-1]
            assert ready.startswith("have ready : ")
            test = ready[len("have ready : "):ready.index(" = decide (")]
            lines = [*lines[:-1], "have raw : " + ready[len("have ready : "):],
                     f"have ready : {test} = decide ({short}) := raw.trans (decide_eq_decide.mpr (iff_of_eq {loads.seen(prop, short, used)}))"]
        if short in ("True", "False") and node.start not in self.known:
            raise _Decided(node.start, short == "True")
        return short, lines

    _known = Structs._known

    def contents(self, values):
        return contents(self.header.struct, [values[CELL + k] for k in range(len(self.fields))])

    def _parameters(self):
        self.names, self.value_args, self.step_args = {}, {}, {}
        self.value_def, self.step_def = {}, {}
        for b in reversed(self.order):
            entry, node, done = self.at[b], self.nodes[b], self.out[b]
            names = {x for v in entry.values.values() for x in _names(v)} | {*self.fixed, *self.inputs}
            if entry.flags is not None:
                names |= _names(entry.flags.term) - {let.split()[1] for let in entry.flags.lets}
            names = self.names[b] = sorted(names, key=lambda x: (x not in self.fixed, x not in self.types, x[0], int(x[1:])))
            n = f"{len(node.body)} + 1" if node.body else "1"
            if node.kind == "ret":
                texts = " ".join(f"({done.values[CELL + k]})" for k in range(len(self.fields)))
                value, steps = f"{self.header.struct.lean}.of {texts}", n
                if not self.there:
                    value = (f"({done.values[0]})" + ("" if self.header.bits == 64 else f".extractLsb' 0 {self.header.bits}")) if self.header.bits else "()"
                elif self.shape != "Contents parts0":
                    parts = [*([f"({done.values[0]})" + ("" if self.header.bits == 64 else f".extractLsb' 0 {self.header.bits}")] if self.header.bits else []), value,
                             *([done.values[CELL + self.cells - 1]] if self.header.array else [])]
                    value = "(" + ", ".join(parts) + ")"
            elif node.kind in ("next", "known"):
                j, = node.successors
                value, steps = self._call("value", b, j), f"{n if node.kind == 'known' else len(node.body)} + {self._call('steps', b, j)}"
            else:
                yes, no = (self._call("steps", b, j) for j in node.successors)
                value, steps = self._branch_value(b), f"{n} + (if {self.prop[b][0]} then {yes} else {no})"
            for text, args, store, kind, ty in ((value, self.value_args, self.value_def, "value", self.shape),
                                                (steps, self.step_args, self.step_def, "steps", "Nat")):
                model, needed = _live(done.model, text)
                args[b] = [x for x in names if x in needed]
                store[b] = definition(f"{kind}{b}", args[b], needed, [*model, text], ty, self.types)

    def _text(self, b, j, stop, reg):
        items, _ = self._expression(j, stop, reg)
        if any(item[0] in self.types for item in items):
            raise _Long         # A field that is joined twice: the value follows the two ways instead.
        return super()._text(b, j, stop, reg)

    def _join(self, b):
        """In the order in which the next value takes them: `definition` puts fields before registers."""
        joined = super()._join(b)
        if joined is None:
            return None
        j, names = joined
        return j, sorted(names, key=lambda x: self.value_args[j].index(x[0]))

    def _branch_value(self, b):
        text = super()._branch_value(b)
        return re.sub(r"(?m)^let (y\d+) : BitVec 64", lambda m: f"let {m[1]} : {self.types.get(m[1], 'BitVec 64')}", text)

    def _same_value(self, b, j, take):
        text = super()._same_value(b, j, take)
        return re.sub(r"fun \(((?:y\d+ ?)+) : BitVec 64\) =>", lambda m: "fun " + " ".join(
            f"({y} : {self.types.get(y, 'BitVec 64')})" for y in m[1].split()) + " =>", text)

    def _context(self, b):
        entry = self.at[b]
        binders = "".join(f"{{{x} : {self.types.get(x, 'BitVec 64')}}} " for x in self.names[b])
        known = [f"(h{r} : g[{r}] = {v})" for r, v in sorted(entry.values.items()) if r < CELL]
        if entry.flags is not None:
            known.append(f"(flagsIn : fl = some {entry.flags.term})")
        known = "".join("\n    " + x for x in known)
        value, steps = (" ".join([f"{kind}{b}", *args[b]]) for kind, args in (("value", self.value_args), ("steps", self.step_args)))
        call = contents(self.header.struct, self.fixed[:len(self.fields)]) if self.there else ""
        more = ""
        ways = "".join(f"\n    (way{k} : {w})" for k, w in enumerate(self.ways[b]))
        held = ""
        if self.header.array:
            n = self.fixed[-1]
            more = f"\n    (given1 : ArrayGiven array0 E s {n}) (sep : ApartAll [] {self.header.scope})"
            held = f"\n    (arr : ArrayHolds s array0 V {n}.length {entry.values[CELL + self.cells - 1]})"
        if self.header.requires != ("true",):
            more += f"\n    (allow : {allow(self.header)})"
        given = f"(given0 : BlockGiven struct0 E s {call})"
        memory = f"(mem : BlockHolds s struct0 V {self.contents(entry.values)}) (rest : OthersUnchanged s {self.header.scope} V)" if self.there else ""
        if not self.there:
            given, memory = "", "(rest : OthersUnchanged s (noStruct s) V)"
        return f"""theorem block{b} {{img : BitVec 64}} {{plan : AccessPlan}} {{E : Env}} (l : Loaded img plan E)
    (good : E.Safe) (det : CodeDet E.code) {{s : State}} (low : E.ret.toNat < 2^55)
    (lr : s.regs.gpr[30] = E.ret) {binders}{given}{more}{ways}
    {{g : Vector (BitVec 64) 31}} {{fl : Option (BitVec 4)}} {{V : Bytes}} {{u : State}} (cur : At E (site img {b}) u)
    (snap : atSnap s ⟨g, s.regs.SP_EL0, fl, V⟩ u) (kept : ∀ j (hj : j < 31), {self.other} → g[j] = s.regs.gpr[j]){known}
    {memory}{held} :
    BranchValue.Ends plan E {self.scope} {self.final} ({steps}) u ({value}) := by"""

    def _data(self, node):
        return "".join(self.memory[node.start].texts)

    def _arguments(self, node):
        path = self.program.paths[self._body(node)]
        values = iter(self.memory[node.start].data)
        out = ""
        for name in self.program.arguments(path):
            out += " " + (next(values) if re.fullmatch(r"(?:d|lo|hi)\d+", name) else "rfl" if name.startswith("flags") else name)
        return out

    def _next(self, b, j, out, cur, snap):
        names = "".join(f" ({x} := {v})" for x, v in zip(self.names[j], self._passed("run", b, j)))
        facts = "".join(f" out{r}" for r in sorted(r for r in self.live[j] - {"NZCV"} if r < CELL))
        facts += " flagsOut" if "NZCV" in self.live[j] else ""
        held = self.memory[b].held or ("mem rest" if self.there else "rest") + (" arr" if self.header.array else "")
        mine = {w: f"way{k}" for k, w in enumerate(self.ways[b])}
        ways = "".join(" " + mine.get(w, "edge") for w in self.ways[j])
        return f"(block{j} l good det low lr{names}{self.given}{ways} (g := {out}.g) (fl := {out}.fl) (V := {out}.V)\n    {cur} {snap} kept1{facts} {held})"

    def _return(self, node, done, reached):
        out = reached.out
        value = " ".join([f"value{node.start}", *self.value_args[node.start]])
        held = self.memory[node.start].held
        require(held is None, "a store directly before the return was not cut off")
        first, res = [], ""
        if self.header.bits:
            read = done.read(0, self.at[node.start].rules, len(node.body))
            first = [f"have reached : {done.g}[0] = {done.values[0]} := {read}",
                     f"have answer : reg {self.header.bits} {out}.g 0 = ({value}){'.1' if self.there else ''} := " +
                     ("reached" if self.header.bits == 64 else f"congrArg (fun z : BitVec 64 => z.extractLsb' 0 {self.header.bits}) reached")]
            res = "answer, "
        arr = ", arr" if self.header.array else ""
        return [*first, f"have finish : ∀ dst, atSnap s {out} dst → {self.final[1:-1]} ({value}) dst := fun dst h =>",
                f"  ⟨{out}.g, {out}.V, ⟨h.1, h.2.1, h.2.2.1, trivial, h.2.2.2.2⟩, kept1, {res}rest{', mem.written (valid_free _ (by decide) _)' if self.there else ''}{arr}⟩",
                emit_exit(self.rows, node.last, out=out, run=reached.run, cursor=reached.cur, snap=reached.snap, log=reached.log,
                          saved="kept1 30 (by decide) (by decide)", post="finish", cost="rfl")]

    def _theorem(self, b):
        # Flow writes the memory at the call. Here every block holds for any memory V.
        text = super()._theorem(b).replace("(initial s).V", "V")
        return re.sub(r"(?m)^ *have out1\d\d : .*\n", "", text)

    def emit(self):
        self.keep, self.exact = preserve_from(self.rows), False
        stores = [i for i, row in enumerate(self.rows) if row.tag.startswith("st")]
        require(stores or not self.there, f"{self.header.symbol} never writes {self.header.name}. Use roStruct: with rwStruct the message would name bytes that never "
                "change")
        return "\n\n".join([*(self.step_def[b] for b in reversed(self.order)), *(self.value_def[b] for b in reversed(self.order)),
                            *(x for b in self.order for x in self.memory[b].index), *(self._theorem(b) for b in reversed(self.order))])


# The file.

HEAD = """import CertiFFI.Card.Walk.OpStepBranch
import CertiFFI.Card.Walk.OpStepCompare
import CertiFFI.Card.Walk.OpStepScalar
import CertiFFI.Card.Entry.CallSafety.BranchValue
import CertiFFI.Card.Entry.CallSafety.ByteAccess
import CertiFFI.Card.Entry.CallSafety.CompareValue
import CertiFFI.Card.Entry.CallSafety.Finish
import CertiFFI.Card.Entry.CallSafety.LayoutPlan
import CertiFFI.Card.Entry.CallSafety.LoopArray
import CertiFFI.Card.Entry.CallSafety.LoopBranch
import CertiFFI.Card.Entry.CallSafety.LoopEnd
import CertiFFI.Card.Entry.CallSafety.LoopJoin
import CertiFFI.Card.Entry.CallSafety.PlatformOutput
import CertiFFI.Card.Entry.CallSafety.Return
import CertiFFI.Card.Entry.CallSafety.TransferOps
import CertiFFI.Card.Entry.CallSafety.WorksWrite
open CertiFFI.Card.Entry CertiFFI.Card.Entry.CallSafety CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep
open CertiFFI.Card.Walk.CalleeFrame CertiFFI.Card.Rules.Release.Export CertiFFI.Card.Interrupt
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView
open IsaWitness.Forms.Impl IsaWitness.Forms.Impl.Forms
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.step_StepFacts
set_option autoImplicit false
set_option linter.unusedVariables false
set_option maxRecDepth 20000
set_option maxHeartbeats 2000000
noncomputable section
"""


LIB = "CertiFFI.Card.Entry.CallSafety.Claim.Memory"


def declarations(t):
    """What the author may use in the model."""
    n, count = t.name, len(t.fields)
    parts = ", ".join(f"⟨{f.offset}, {f.size}, {f.count}, []⟩" for f in t.fields)
    place = ["x" + ".2" * k + ".1" for k in range(count)]
    lines = [f"abbrev {n}.parts : List {LIB}.Part := [{parts}]", f"abbrev {n} := {LIB}.Contents {n}.parts"]
    for k, f in enumerate(t.fields):
        lines.append(f"abbrev {n}.{f.name} (x : {n}) : {width(f)} := {place[k]}" + ("[0]" if f.count == 1 else ""))
        new = [("#v[v]" if f.count == 1 else "v") if j == k else place[j] for j in range(count)]
        lines.append(f"abbrev {n}.with_{f.name} (x : {n}) (v : {width(f)}) : {n} := ({', '.join([*new, '()'])})")
    binders = " ".join(f"({f.name} : {width(f)})" for f in t.fields)
    lines.append(f"abbrev {n}.of {binders} : {n} := {contents(t, [f.name for f in t.fields])}")
    return "\n".join(["abbrev U8 := BitVec 8", "abbrev U16 := BitVec 16", "abbrev U32 := BitVec 32", "abbrev U64 := BitVec 64", *lines])


def close(flow, h, unfold, names):
    """How one part of the value is proved. For code that may divide by a constant first the steps of the released tool, with a limit."""
    # A signed comparison: the steps of the code say `toInt`, the model may say `slt` or `sle`.
    signed = ", BitVec.slt_iff_toInt_lt, BitVec.sle_iff_toInt_le" if re.search(r"\bs(?:lt|le)\b", h.text) else ""
    cell = f"write_gen_cell [{unfold}] [{names}{signed}]"
    if not divide_value.divides(flow.rows):
        return cell
    shown = divide_value.steps("f", "_root_." + h.model, f"{unfold}, {names}, low_bits, back, between, wide_zero, wide_nat, min_is, max_is, one", {})
    shown = shown[shown.index("(try simp (disch := decide +kernel)"):]
    closing = divide_value.closing(flow.rows, sum(len(b.successors) > 1 for b in flow.nodes.values()) + 1)
    # No short names for the narrow arguments: `generalize` compares them with the product and then counts up to the factor.
    # Without simprocs: they would compute with the large factor before the rule for the product has seen it.
    first = f"(try set_option simprocs false in simp only [{unfold}, {names}, low_bits, one])"
    return f"first\n  | within 200000 do ({first}; {shown}; ({closing}))\n  | {cell}"


def with_condition(proof, h):
    """First the proof without `requires`: that is quicker and mostly enough. Then once more with what `requires` says about the fields and numbers."""
    if h.requires == ("true",):
        return proof
    told = ", ".join(["needs", *struct_names(h.struct), "one, low_bits, back, between, wide_zero, wide_nat, BitVec.setWidth_eq, BitVec.reduceSetWidth"])
    inner = proof.replace("\n", "\n    ")
    return f"first\n  | (({inner})\n     done)\n  | (try simp (disch := decide) only [{told}] at requires'\n     {inner})"


def without(h, absent, author):
    """The same for NULL: the result, and that the model gives `none` back."""
    first = absent.order[0]
    names = [f"x{n.reg}" for n in h.numbers]
    bound = f"({' '.join(names)} : BitVec 64)" if names else ""
    unfold = ", ".join([*(f"Null.value{b}" for b in absent.order), *("_root_." + x for x in author), "Option.getD_none", "Option.isSome_none"])
    call = " ".join(["_root_." + h.model, h.call("none", "", lambda n: n.word(f"x{n.reg}"))])
    model = h.parts(f"({call})")
    out = [f"""/-- When `{h.name}` is NULL, your model gives `none` back: there is no struct. -/
theorem null_{h.name} {bound} : none = {model['struct']} := by
  {close(absent, h, unfold, unfold)}"""]
    if h.bits:
        value = " ".join([f"Null.value{first}", *absent.value_args[first]])
        out.append(f"""/-- The result when `{h.name}` is NULL: what the code computes is what your model says. -/
theorem null_result' {bound} : {value} = {model['result']} := by
  {close(absent, h, unfold, unfold)}""")
    return out


MASKED = """/-- Compilers often cut an argument of one byte with `and` first. Inside a list that detour must go by a rule. -/
theorem masked_w (x : BitVec 64) : (x.setWidth 32 &&& 255#32).setWidth 8 = x.setWidth 8 := by write_gen_bits
theorem masked_x (x : BitVec 64) : (x &&& 255#64).setWidth 8 = x.setWidth 8 := by write_gen_bits"""


def agreement(flow, h, absent=None):
    """The value of the code and the author's model, one theorem for each field, the result and the array."""
    t, first = h.struct, flow.order[0]
    author = list(value_tactic.definitions(h.text))
    for x in author:
        require(x not in LEAN, f"the name {x}: Lean itself already has a definition with this name. Choose another name for your definition")
    require(h.model in author, f"the model {h.model} is not defined in the text. Write def {h.model} (r : {t.name}) : {t.name} := ...")
    unfold = ", ".join([*(f"value{b}" for b in flow.order), *("_root_." + x for x in author)])
    names, bound = h.variables(), binders(h)
    fields = [names[f"t{k}"] for k in range(len(t.fields))]
    call = " ".join(["_root_." + h.model, h.call(f"({t.lean}.of {' '.join(fields)})", names[flow.fixed[-1]], lambda n: n.word(f"x{n.reg}"))])
    value = " ".join([f"value{first}", *(names[x] for x in flow.value_args[first])])
    old = f"({t.lean}.of {' '.join(fields)})"
    if h.null:
        call = " ".join(["_root_." + h.model, h.call(f"(some {old})", "", lambda n: n.word(f"x{n.reg}"))])
    code, model = h.parts(f"({value})"), h.parts(f"({call})")
    given_back, more = model["struct"], ""
    if h.null:
        model["struct"], more = f"({given_back}.getD {old})", ", Option.getD_some, Option.isSome_some"
    told = "".join(f" `{n.name}` is the lowest {n.bits} bits of x{n.reg}." for n in h.numbers if n.bits < 64)

    # The model may be right only for the calls that `requires` allows.
    permit = "" if h.requires == ("true",) else "\n    (requires' : needs " + h.call(old, names[flow.fixed[-1]], lambda n: n.word(f"x{n.reg}")) + ")"

    def theorem(name, what, left, right):
        return f"""/-- {what}: what the code computes is what your model says.{told} -/
theorem same_{name} {bound}{permit} : {left} = {right} := by
  {with_condition(close(flow, h, unfold + more, ', '.join(struct_names(t)) + more), h)}"""
    out = [theorem("result'", "The result", code["result"], model["result"])] if h.bits else []
    out += [theorem(f.name, f"The field `{f.name}` afterwards", f"{t.lean}.{f.name} {code['struct']}", f"{t.lean}.{f.name} {model['struct']}")
            for f in t.fields]
    if h.array:
        out.insert(0, MASKED)
        unfold += ", masked_w, masked_x"
        out.append(theorem(f"{h.array.name}'", f"The array `{h.array.name}` afterwards", code["array"], model["array"]))
    every = " ".join([*names.values(), *(["requires'"] if permit else [])])
    general = "rfl"
    for f in reversed(t.fields):
        general = f"Prod.ext ({f'one_ext same_{f.name}' if f.count == 1 else f'same_{f.name}'}) ({general})"
    out.append(f"/-- Two structs with the same fields are equal. For any two, so that the kernel never computes the code or your model here. -/\n"
               f"theorem all_fields (u v : {t.lean}) " + " ".join(f"(same_{f.name} : {t.lean}.{f.name} u = {t.lean}.{f.name} v)" for f in t.fields)
               + f" : u = v :=\n  {general}")
    proof = "all_fields _ _ " + " ".join(f"(same_{f.name} {every})" for f in t.fields)
    if h.null:
        out.append(theorem("there", f"When `{h.name}` is not NULL, your model gives a struct back", f"{given_back}.isSome", "true"))
        proof = f"some_of (same_there {every}) ({proof})"
        value = f"(({value}).1, some ({value}).2)" if h.bits else f"some ({value})"
    if h.array:
        proof = f"Prod.ext ({proof}) (same_{h.array.name}' {every})"
    if h.bits:
        proof = f"Prod.ext (same_result' {every}) ({proof})"
    out.append(f"theorem same {bound}{permit} : {value} = {call} :=\n  {proof}")
    if h.null:
        out += without(h, absent, author)
    return "\n".join(out)


def given_run(h, x):
    """What a name of the first block is in the state at the call."""
    if x[0] == "x":
        return f"(s.regs.gpr[{x[1:]}])"
    return "ys.1" if h.array and x == f"t{len(h.struct.fields)}" else x


def works_or_null(h, flow, absent, answer, own, explicit):
    """`works` for a struct that may be NULL: the two runs of the code, put together."""
    first, k0 = flow.order[0], absent.order[0]
    same = " ".join(["same", *own, *(given_run(h, x) for x in flow.inputs)])
    pick = lambda e, side: f"(congrArg Prod.{side} ({e}))" if h.bits else f"({e})"
    nulls = " ".join(given_run(h, x) for x in flow.inputs)
    no = "".join(f" ({x} := {given_run(h, x)})" for x in absent.names[k0])
    facts = "".join(" zero" if r == h.reg else " rfl" for r in sorted(absent.at[k0].values) if r < CELL)
    res, res_some, res_none = ("res, ", f"res.trans {pick(same, 'fst')}", f"res.trans (null_result' {nulls})") if h.bits else ("", "trivial", "trivial")
    return f"""theorem after_some {{s : State}} {{V : Bytes}} {{x y : Contents parts0}} {{m : Option (Contents parts0)}} (e : some y = m)
    (h : WrittenBlock s struct0 V y) : BlocksAfter s V [struct0] (some x, ()) (m, ()) := by
  subst e
  exact ⟨h, trivial⟩
theorem after_none {{s : State}} {{V : Bytes}} {{m : Option (Contents parts0)}} (e : none = m) : BlocksAfter s V [struct0] (none, ()) (m, ()) := by
  subst e
  exact ⟨rfl, trivial⟩
theorem works : Works code [] [struct0] [] [] [] false {flow.keep} {answer} [] allowed (fun _ _ _ => 0) (some steps) value := by
  unfold Works Called Ended
  intro plan E s loaded good det start _ xs given ys supply allow n areas' _ sep low link
  obtain ⟨_ | x, ⟨⟩⟩ := xs
  · have zero : s.regs.gpr[{h.reg}] = 0#64 := given.1
    have h := Null.block{k0} (img := code.pc) loaded good det low link{no} start (startSnap s)
      (fun _ _ _ => rfl){facts} (OthersUnchanged.start s _)
    obtain ⟨t, r, log, stop, g, V, st, kept, {res}rest⟩ := h
    exact ⟨t, r, log, stop, g, V, st, kept, {res_none}, (fun _ h => nomatch h), rest, after_none (null_{h.name} {nulls}), trivial⟩
  · obtain ⟨{', '.join(own)}, rfl⟩ := opened x
    have h := block{first} (img := code.pc) loaded good det low link{explicit} given.1 start (startSnap s)
      (fun _ _ _ => rfl){' rfl' * sum(1 for r in flow.at[first].values if r < CELL)} (BlockHolds.start given.1 (Or.inr rfl)) (OthersUnchanged.start s _)
    obtain ⟨t, r, log, stop, g, V, st, kept, {res}rest, block⟩ := h
    exact ⟨t, r, log, stop, g, V, st, kept, {res_some}, (fun _ h => nomatch h), rest, after_some {pick(same, 'snd')} block, trivial⟩"""


def emit(fn, source, ns):
    try:
        return _emit(fn, source, ns)
    except Gap as reason:
        clear = vector_advice(str(reason))
        if clear == str(reason):
            raise
        raise ValueError(clear) from reason


def _emit(fn, source, ns):
    h = header(source)
    namespace = f"{ns}.{h.layout}.{h.symbol}"
    flow = Writes(fn.rows, h)
    body = flow.emit()
    absent, missing = None, ""
    if h.null:
        absent = Writes(fn.rows, h, False)
        missing = f"""

/-! ## The same code when `{h.name}` is NULL: it touches no memory -/
abbrev noStruct (s : State) : List Area := [⟨true, below s 0, 0⟩, ⟨true, struct0.base s, 0⟩]
abbrev FinalNull (s : State) (y : {absent.shape}) (u : State) : Prop :=
  ∃ g V, atState s g s.regs.SP_EL0 none V u ∧ (∀ j (hj : j < 31), {flow.keep} ≤ j → g[j] = s.regs.gpr[j]) ∧
    {f"reg {h.bits} g 0 = y ∧ " if h.bits else ""}OthersUnchanged s (noStruct s) V
namespace Null
{absent.emit()}
end Null"""
    t, first = h.struct, flow.order[0]
    arms = "\n".join(f"  | {i} => {operand(row)}" for i, row in enumerate(fn.rows))      # the last one need not be a return
    words = ", ".join(f"{w:#010x}" for w in fn.words)
    paths = "\n".join([*(branch_check(i, row) for i, row in enumerate(fn.rows) if row.tag in ("condBranch", "cbz")),
                       *(flow.whole.render(path) for path in flow.whole.paths)])
    fields = [f"xs.1{'.2' * k}.1" + ("[0]" if f.count == 1 else "") for k, f in enumerate(t.fields)]
    given = {f"t{k}": x for k, x in enumerate(fields)} | ({flow.fixed[-1]: "ys.1"} if h.array else {}) | {
        f"x{n.reg}": f"s.regs.gpr[{n.reg}]" for n in h.numbers}
    steps = " ".join([f"steps{first}", *(given[x] for x in flow.step_args[first])])
    steps_text = steps
    if h.null:
        k0 = absent.order[0]
        none = " ".join([f"Null.steps{k0}", *(given[x] for x in absent.step_args[k0])])
        steps_text = f"match (xs.1 : Option (Contents parts0)) with\n  | some x => {steps.replace('xs.1', 'x')}\n  | none => {none}"
    own = flow.fixed[:len(t.fields)]
    ts = " ".join(own)
    size = t.size
    arrays = "[array0]" if h.array else "[]"
    n = " n" if h.array else ""
    answer = f"(.bits 0 0 {h.bits} : Answer)" if h.bits else "(.void : Answer)"
    called = f"_root_.{h.model} " + h.call("xs.1", "ys.1", lambda n: f"(arg {n.bits} s {n.reg})")
    parts = h.parts("y")
    outs = f"({parts.get('result', '()')}, ({parts['struct']}, ()), {'(' + parts['array'] + ', ())' if h.array else '()'})"
    needs = ""
    if h.requires != ("true",):
        ty = {h.name: t.lean} | {x.name: f"BitVec {x.bits}" for x in h.numbers} | ({h.array.name: "List (BitVec 8)"} if h.array else {})
        needs = f"/-- `requires` in the header. -/\ndef needs {' '.join(f'({x} : {ty[x]})' for x in h.order)} : Prop := {condition_text(h)}\n"
    allowed = "needs " + h.call("xs.1", "ys.1", lambda n: f"(arg {n.bits} s {n.reg})") if h.requires != ("true",) else "True"
    if h.array:
        s, l = t.fields[h.array.start], t.fields[h.array.length]
        areas = f"""/-- `{h.array.name}`: it starts where the field `{s.name}` pointed at the call, and has as many bytes as the field `{l.name}` said. -/
abbrev array0 : ArrayArg := ⟨1, .stored (.reg {h.reg}) {s.offset}, .stored (.reg {h.reg}) {l.offset} {l.size}, .update⟩
abbrev all (s : State) (n : Nat) : List Area := areas2 s struct0 array0 n
theorem inside0 (s : State) (n : Nat) : (⟨true, struct0.base s, struct0.size⟩ : Area) ∈ all s n := inside_struct s struct0 array0 n
theorem inside1 (s : State) (n : Nat) : (⟨true, array0.place.address s, array0.size * n⟩ : Area) ∈ all s n := inside_array s struct0 array0 n"""
    else:
        areas = f"""abbrev all (s : State) : List Area := [⟨true, below s 0, 0⟩, ⟨true, struct0.base s, {t.size}⟩]
theorem inside0 (s : State) : (⟨true, struct0.base s, struct0.size⟩ : Area) ∈ all s := List.Mem.tail _ (List.Mem.head _)"""
    y = h.parts("y")
    more = (f"reg {h.bits} g 0 = {y['result']} ∧ " if h.bits else ""), (f" ∧ ArrayHolds s array0 V n {y['array']}" if h.array else "")
    run = " ".join(given_run(h, x) for x in [*flow.fixed, *flow.inputs])
    explicit = "".join(f" ({x} := {given_run(h, x)})" for x in flow.names[first])
    named = "fun _ _ _ => ⟨rfl, rfl, rfl, rfl⟩"
    if h.numbers:
        rules = ", ".join(f"arg_same same {x.reg} (by decide), same {x.reg} (by decide)" for x in h.numbers)
        named = "by\n    intro s t same\n    refine ⟨?_, ?_, rfl, ?_⟩\n" + "\n".join(
            f"    · first | within 20000 do rfl | (funext xs ys; simp only [{x}, {rules}])" if x != "steps" else
            f"    · first | within 20000 do rfl | exact congrArg some (by funext xs ys; simp only [steps, {rules}])" for x in ("value", "allowed", "steps"))
    eta = "rfl"
    for f in reversed(t.fields):
        eta = f"Prod.ext ({'(one_eta _).symm' if f.count == 1 else 'rfl'}) ({eta})"
    works = f"""theorem works : Works code [] [struct0] {arrays} [] [] false {flow.keep} {answer} [] allowed (fun _ _ _ => 0) (some steps) value := by
  unfold Works Called Ended
  intro plan E s loaded good det start _ xs given ys supply allow n areas' _ sep low link
  obtain ⟨x, ⟨⟩⟩ := xs
  obtain ⟨{', '.join(own)}, rfl⟩ := opened x
  have h := reword rfl (same {run}{' allow' if h.requires != ("true",) else ''}) (block{first} (img := code.pc) loaded good det low link{explicit} given.1{' supply.1 sep' if h.array else ''}{' allow' if h.requires != ("true",) else ''} start (startSnap s)
    (fun _ _ _ => rfl){' rfl' * sum(1 for r in flow.at[first].values if r < CELL)} (BlockHolds.start given.1 (Or.inr rfl)) (OthersUnchanged.start s _){' (ArrayHolds.start supply.1 (Or.inr rfl))' if h.array else ''})
  obtain ⟨t, r, log, stop, g, V, st, kept, {'res, ' if h.bits else ''}rest, block{', arr' if h.array else ''}⟩ := h
  exact ⟨t, r, log, stop, g, V, st, kept, {'res' if h.bits else 'trivial'}, (fun _ h => nomatch h), rest, ⟨block, trivial⟩, {'⟨⟨arr.length, arr.words⟩, trivial⟩' if h.array else 'trivial'}⟩"""
    if h.null:
        works = works_or_null(h, flow, absent, answer, own, explicit)
    imports = "".join(f"import {x}\n" for x in scalar_imports(flow.whole) if f"import {x}\n" not in HEAD)
    types = f"""/- Written by write_struct.py from the header: what a model may use. Do not edit. -/
import CertiFFI.Card.Entry.CallSafety.Works
set_option autoImplicit false
{declarations(t)}
"""
    # The author's words and one line in front: line n of the author is line n + 1 here.
    author = f"""import {ns}.Gen.Types
{h.text}
"""
    proof = f"""/- Written by write_struct.py from the program file and the header. Do not edit. -/
{imports}{HEAD.replace("import CertiFFI.Card.Entry.CallSafety.WorksWrite", f"import CertiFFI.Card.Entry.CallSafety.WorksWrite{chr(10)}import {ns}.Author")}namespace {namespace}
open CertiFFI CertiFFI.Card CertiFFI.Card.Entry.CallSafety.Claim CertiFFI.Card.Entry.CallSafety.Claim.Memory CertiFFI.Card.Entry.CallSafety.Claim.Memory.WriteGen

abbrev parts0 : List Part := {t.lean}.parts

/-! ## The code -/
def ops : Nat → Listing.Op
{arms}
  | _ => .ret ⟨30⟩
def listing : Listing.Text where
  entry := 0
  count := {len(fn.rows)}
  words i := (ops i).encode
  op := ops
  flow i := (ops i).indices i
def width : Nat → Nat := fun i => align (ops i)
def code : Code := ⟨{fn.pc:#x}#64, listing, width⟩
theorem decoded : (List.range {len(fn.rows)}).map listing.words = [{words}] := by decide +kernel
theorem rows : Layout.rowsOK listing width = true := by decide +kernel
abbrev site (img : BitVec 64) (i : Nat) : BitVec 64 := Layout.pc img listing i
abbrev Loaded (img : BitVec 64) (plan : AccessPlan) (E : Env) := Layout.Placed plan E img listing width

{paths}

/-! ## The claim -/
abbrev struct0 : Block := ⟨.reg {h.reg}, {t.size}, {t.align}, parts0, .update, {str(h.null).lower()}, false⟩
{areas}
{needs}abbrev Final (s : State){' (n : Nat)' if h.array else ''} (y : {flow.shape}) (u : State) : Prop :=
  ∃ g V, atState s g s.regs.SP_EL0 none V u ∧ (∀ j (hj : j < 31), {flow.keep} ≤ j → g[j] = s.regs.gpr[j]) ∧
    {more[0]}OthersUnchanged s (all s{n}) V ∧ WrittenBlock s struct0 V {y['struct']}{more[1]}

{body}{missing}

/-! ## The author's model -/
{agreement(flow, h, absent)}

def value : State → Ins [struct0] → Rows {arrays} → {answer}.Value × Outs [struct0] × Results {arrays} := fun s xs ys =>
  let y := {called}
  {outs}
def allowed : State → Ins [struct0] → Rows {arrays} → Prop := fun s xs ys => {allowed}
def steps : State → Ins [struct0] → Rows {arrays} → Nat := fun s xs ys => {steps_text}
theorem opened (x : Contents parts0) : ∃ {ts}, x = {contents(t, own)} :=
  ⟨{', '.join(x.replace('xs.1', 'x', 1) for x in fields)}, {eta}⟩
{works}

{example.emit(fn, h, contents)}

theorem certified : Certified code [] [struct0] {arrays} [] [] false {flow.keep} {answer} [] [] [] allowed (fun _ _ _ => 0) 0 (some steps) value where
  sound := by decide +kernel
  aligned := by decide +kernel
  bounded := fun _ _ _ _ _ _ _ _ => ⟨Nat.le_refl 0, rfl⟩
  named := {named}
  told := rfl
  shiftsTold := by decide +kernel
  satisfiable := satisfiable
  works := works
end {namespace}
end
#print axioms {namespace}.certified
"""
    return {"Gen/Types.lean": types, "Author.lean": author, "Gen/Proof.lean": once(proof), "request.json": json.dumps(request(h, fn)) + "\n"}


_GOES = re.compile(r"((?:code (\d+) \(by decide\)\)(?:\s*\(\(?l\)?\.code \d+ \(by decide\)\))?|planAt (\d+) \(by decide\)\))\s*\(continues_of_ok )"
                   r"\(by decide \+kernel\)\)")
_CHECKED = re.compile(r"\bword_(?:continues|noRaise) (\d+) \(by decide\)")
_EDGE = re.compile(r"(theorem edge\w+ : Loop\.edgeOK listing (\d+) .* = true := )by\n  decide \+kernel")


def once(proof):
    """That an instruction lets the run go on is checked for all instructions together: the kernel needs as long for one as for all of them.
    A place that these patterns do not find keeps its own check. It is then slower, not wrong."""
    used = set()

    def use(m):
        i = int(m[2] or m[3])
        used.add(i)
        return f"{m[1]}(goes {i} (by decide)))"

    def edge(m):
        used.add(int(m[2]))
        return f"{m[1]}\n  edge_of (by decide +kernel) (goes {m[2]} (by decide)) (by decide +kernel)"
    proof = _EDGE.sub(edge, _GOES.sub(use, proof))
    every = str(sorted(used))
    rows = "theorem rows : Layout.rowsOK listing width = true := by decide +kernel\n"
    require(proof.count(rows) == 1, "the generated proof has no place for the word checks")
    # The steps of the shared renderer take their two facts from one check, see `word_checks`.
    proof = proof.replace(rows, rows + word_checks.lemmas(sorted({int(i) for i in _CHECKED.findall(proof)})))
    return proof.replace(rows, rows + f"""theorem goes (i : Nat) (h : i ∈ {every}) : wordContinuesOk (listing.words i) = true :=
  List.all_eq_true.mp (show ({every} : List Nat).all (fun i => wordContinuesOk (listing.words i)) = true by decide +kernel) i h
""", 1) if used else proof


UNKNOWN = ((0x7FE0FC00, 0x1AC00800, "an unsigned division (udiv). Division by a constant that is written in the source needs no such instruction"),
           (0x7FE0FC00, 0x1AC00C00, "a signed division (sdiv). Division by a constant that is written in the source needs no such instruction"),
           (0x7FFFFC00, 0x5AC00400, "rev16, which swaps the bytes in each half of a word. Compilers use it for a 16-bit byte swap"),
           (0x3F000000, 0x08000000, "an atomic or exclusive access to memory (such as ldxr, stlr, cas)"),
           (0x3B200C00, 0x38200000, "an atomic change of memory (such as ldadd, swp)"))


_CALLS = ((r", which has no certify line in this file and cannot have one, because of its name", ""), (r", which has no certify line in this file", ""),
          (r" This version cannot use one for this library routine\.", ""), (r" Then `\w+` needs a certify line before the caller\.", ""),
          (r" If you wrote this function, add one before the caller\. If it comes from a library .*$", ""))


def vector_advice(text):
    """Refusals that come from the shared parts of the tool, in words that help somebody who writes only the header and the model."""
    if text.endswith("a loop needs a loop clause"):
        return ("the code of the function has a loop. For a function that writes a struct this is not supported yet. If your source has no loop, "
                "the compiler made one, for example to clear or copy memory")
    m = re.fullmatch(r"word (\d+) (\w+) \[control\]: unsupported control transfer", text)
    if m:
        return (f"instruction {m[1]} of the function ({m[2]}) calls another function or jumps to an address from a register. For a function that writes a "
                "struct this is not supported yet. If the called function is small and in the same file, the compiler can put its code in place: "
                "static inline in C, #[inline] in Rust")
    m = re.match(r"word (\d+) (\w+) \[call\]: in \w+: ", text)
    if m:
        # The words of the forms that can call, without their advice to add a certify line: this form takes no second one.
        why = text[m.end():]
        routine = re.match(r"calls ((?:mem|str|wcs|b)(?:set|cpy|move|cmp|len|zero))\b", why)
        if routine:
            return (f"instruction {m[1]} of the function ({m[2]}) calls {routine[1]}. The source can ask for this call, or the compiler makes it, for example from an "
                    "initializer, from the copy or comparison of a large struct or array, or from a loop. For a function that writes a struct, neither calls nor "
                    "loops are supported yet. Single assignments to the fields often need no call")
        for old, new in _CALLS:
            why = re.sub(old, new, why)
        return (f"instruction {m[1]} of the function ({m[2]}): {why.rstrip('. ')}. For a function that writes a struct, calls are not supported yet, also not with "
                "a second certify line. If the called function is small and in the same file, the compiler can put its code in place: static inline in C, "
                "#[inline] in Rust")
    m = re.match(r"word (\d+) (\w+(?:Pre|Post)) \[step\]: ", text)
    if m:
        return (f"instruction {m[1]} of the function ({m[2]}) also moves the register that holds the address. This is not supported yet. If that register "
                "is sp, the function uses the stack. Otherwise the compiler joined an access with a step of the pointer. Another optimization level or "
                "another compiler may give code without it")
    m = re.match(r"word (\d+) (adrp?) \[model\]: ", text)
    if m:
        return (f"instruction {m[1]} of the function ({m[2]}) takes the address of data in the program file, such as a global variable, a constant table or "
                "a text. For a function that writes a struct this is not supported yet. If it is one value, pass it as a number")
    stack = ("the function uses the stack (sp). For a function that writes a struct this is not supported yet. Another optimization level may give code "
             "that needs no stack")
    if re.match(r"the code of \w+ uses (?:x\d+ and )*x31\b", text):
        return stack
    m = re.match(r"word \d+ (\w+) \[step\]: \1 needs an ordinary base and data register\b", text)
    if m:       # sp as the address, or xzr as the data where the tool has no step for it
        if m[1] in ("strU", "strhU", "strbU", "strPost", "strbPost"):
            return stack
        other = "reads a value that it does not use, as a volatile read does" if m[1].startswith("ld") else "stores zero"
        return (f"the function uses the stack (sp), or it {other}, with an instruction ({m[1]}) for which the tool cannot do this yet. Another optimization "
                "level or another compiler may give code without it")
    m = re.fullmatch(r"unsupported or ambiguous walker form at (\w+)\[(\d+)\] (0x[0-9a-f]{8})", text)
    if not m:
        return text
    word, where = int(m[3], 16), f"{m[1]}, instruction {m[2]} ({m[3]})"
    if word >> 25 & 5 == 4 and word >> 26 & 1:
        return (f"{where}: the code copies memory through a vector register (d or q). This is not supported. The compiler "
                "option -mgeneral-regs-only gives code without such registers; it must then also be used for the program that you ship")
    for mask, value, name in UNKNOWN:
        if word & mask == value:
            return f"{where}: the code uses {name}. This instruction is not supported yet"
    return (f"{where}: the tool does not support this instruction yet. A disassembler shows its name, for example "
            f"llvm-objdump -d --disassemble-symbols={m[1]} FILE")


def main():
    _, elf, source, ns, out = sys.argv
    text = Path(source).read_text()
    symbol = header(text).symbol
    fn = linked.load_image(elf, [symbol])[symbol]
    for name, content in emit(fn, text, ns).items():
        file = Path(out) / ns / name
        file.parent.mkdir(parents=True, exist_ok=True)
        file.write_text(content)


if __name__ == "__main__":
    try:
        main()
    except (Gap, ValueError) as reason:
        sys.exit(f"REFUSED: {vector_advice(str(reason))}")
