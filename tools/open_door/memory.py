# SPDX-License-Identifier: Apache-2.0
"""The memory of one function as named values, for a proof by hand.

    python3 -m tools.open_door.memory --function NAME --memory FILE --out DIR

FILE holds the layout of the structs and one `memory` line, in the words of a certify line:

    struct Log size 32 align 8 [full : U64 @ 0, buf : U64 @ 8, next : U64 @ 16, cap : U32 @ 24]
    struct Count size 8 align 4 [n : U32 @ 0, last : U32 @ 4]
    memory (l : rwStruct Log @ x0) (c : rwStruct Count @ l.full or null) (d : rwArray U64 @ l.buf length l.cap) (v : U64 @ x1)
      returns U32 @ x0 position l.next in d

`position l.next in d`: the field holds the address of an element of d, or the address right behind the last one. In the model it is
the number of that element. It writes DIR/OpenDoor/NAME/Memory.lean: the structures, the claim for a model, and one theorem for every load and
store. It proves nothing about the program: what the function does stays to be proved with them.
"""
import argparse
import pathlib
import re
from dataclasses import dataclass, field

BITS = {"U8": 8, "I8": 8, "U16": 16, "I16": 16, "U32": 32, "I32": 32, "U64": 64, "I64": 64}
NAME = r"[A-Za-z][A-Za-z0-9_]*"
RULES = "CertiFFI.Card.Entry.CallSafety.MemoryValues"
KEYWORDS = {"def", "end", "from", "in", "then", "else", "if", "match", "with", "fun", "let", "do", "at", "by", "have", "show", "open", "where",
            "theorem", "structure", "class", "instance", "variable", "section", "namespace", "import", "Type", "Prop", "Sort", "example", "deriving",
            "s", "m", "m0", "E", "V", "p", "i", "k", "data", "now", "call", "given", "out"}
# Words that Lean reads itself. As a name of a field they are written in «».
LEAN = {"abbrev", "add_decl_doc", "at", "attribute", "axiom", "break", "by", "calc", "catch", "class", "continue", "def", "deriving", "do", "else", "end",
        "example", "exists", "export", "extends", "finally", "for", "forall", "from", "fun", "have", "if", "import", "in", "include", "inductive", "infix",
        "infixl", "infixr", "initialize", "instance", "let", "local", "macro", "match", "matches", "mut", "mutual", "namespace", "nomatch", "nofun",
        "noncomputable", "notation", "omit", "opaque", "open", "partial", "postfix", "prefix", "private", "protected", "public", "return", "scoped",
        "section", "set_option", "show", "structure", "suffices", "syntax", "then", "theorem", "this", "try", "universe", "unless", "unsafe", "using",
        "variable", "where", "while", "with", "nonrec", "meta", "module", "elab", "rec", "mk", "Type", "Prop", "Sort"}
# Names of the library that a struct of the same name would hide in the file.
TAKEN = {"State", "Mem", "After", "Call", "Env", "Area", "Obj", "Now", "Here", "Claim", "Within", "Ends", "Block", "Part", "Place", "ArrayArg", "Length", "Use",
         "Contents", "Ins", "Outs", "Rows", "Results", "Works", "Works", "All", "Supply", "Bytes", "List", "Option", "Nat", "BitVec", "Vector", "Ctx", "Ended",
         "Run", "At", "Kept", "StateSnap", "AccessPlan", "Loaded", "Recorded", "Steps", "Updated", "Holds", "Amount", "Vec", "Bool", "Int", "String", "Unit"}


def name(f):
    """A field as Lean reads it."""
    return f"«{f}»" if f in LEAN else f


def tuple_(x, things):
    """The pattern for one value of each thing; for no thing it is the empty one."""
    return "⟨" + "".join(f"{x}{i}, " for i in range(len(things))) + "⟨⟩⟩" if things else "⟨⟩"


def stop(text):
    raise SystemExit(f"ERROR: {text}")

_REQ_SYMS = ["\u2227", "\u2228", "\u00ac", "\u2192", "\u2194", "\u2260", "\u2264", "\u2265",
             "=", "<", ">", "+", "-", "*", "/", "%", ",", ".", ":", "(", ")", "[", "]"]
_REQ_QUANT = {"\u2200", "\u2203"}
_REQ_WORDS = {"toNat", "toInt", "length"}
_REQ_TYPES = {"Nat", "BitVec"}
_REQ_RESERVED = {"by", "open", "notation", "option", "let", "fun", "match", "do", "have", "show",
                 "from", "end", "namespace", "section", "example", "theorem", "def", "local", "macro",
                 "syntax", "instance", "class", "structure", "inductive", "if", "then", "else", "set_option",
                 "deriving", "where", "with", "attribute", "mutual", "import", "universe", "variable", "in"}


def clean_requires(text, things):
    """`requires` is the only free text of a description that reaches the Lean file (the names of
    structs, fields and arguments reach it too, but not as free text). Take it apart into
    tokens, allow a closed list only, and WRITE IT OUT ANEW from the tokens so that no bracket,
    comment or notation of the user's can close the generated code or change its meaning. Refuse
    anything else, with its place. The rules:
      * at the front of a term only `m`, a bound variable, or a number;
      * a field, an argument name, toNat / toInt / length only directly after a dot;
      * a bound variable is in scope only inside the bracket its quantifier stands in, and the
        generated file's own names (s, x, ys, E, model, ...) may not be bound;
      * ASCII only.
    """
    gen = {"s", "x", "ys", "E", "m0", "model", "V", "plan", "u", "out", "code", "listing",
           "blocks", "arrays", "call", "given", "supply", "ok", "apart", "r", "w"}
    args = set(things)
    fields = {n for t in things.values() if t.struct for n, _, _ in t.struct.fields}
    dot_ok = args | fields | _REQ_WORDS              # only directly after a dot
    ornull = {nm for nm, t in things.items() if getattr(t, "null", False)}   # m.ARG.isSome / isNone
    DIGITS, HEX = "0123456789", "0123456789abcdefABCDEF"
    bad = {'"': "a quote", "`": "a backtick", "\u00ab": "\u00ab", "\u00bb": "\u00bb", ";": "a semicolon"}
    toks, i, n = [], 0, len(text)
    while i < n:
        c = text[i]
        if c in " \t\r\n\f\v":
            i += 1; continue
        if text[i:i + 2] in ("--", "/-", "-/"):
            stop(f"requires: a comment ({text[i:i+2]}) at character {i + 1} is not allowed")
        if c in bad:
            stop(f"requires: {bad[c]} at character {i + 1} is not allowed")
        if c in DIGITS:
            j = i + 1
            if text[i:i + 2].lower() == "0x":
                j = i + 2
                while j < n and text[j] in HEX: j += 1
            else:
                while j < n and text[j] in DIGITS: j += 1
            if j + 1 < n and text[j] == "#" and text[j + 1] in DIGITS:   # BitVec literal value#width, no blanks
                j += 2
                while j < n and text[j] in DIGITS: j += 1
            toks.append(("num", text[i:j], i)); i = j; continue
        if (c.isascii() and c.isalpha()) or c == "_":
            j = i + 1
            while j < n and ((text[j].isascii() and text[j].isalnum()) or text[j] in "_'"): j += 1
            toks.append(("id", text[i:j], i)); i = j; continue
        if c in _REQ_QUANT:
            toks.append(("quant", c, i)); i += 1; continue
        if c in _REQ_SYMS:
            toks.append(("sym", c, i)); i += 1; continue
        stop(f"requires: the character {c!r} at character {i + 1} is not allowed")
    if not toks:
        stop("requires: nothing to require")

    # one left-to-right pass: brackets nest; a quantifier binds inside the bracket it stands in; a
    # name is allowed only where the rules permit.
    frames = [set()]                                 # in-scope binders per open bracket; frames[0] = top level

    def fresh(nm, np):
        if (nm == "m" or nm in args or nm in fields or nm in _REQ_WORDS or nm in {"isSome", "isNone"} or nm in gen
                or nm in _REQ_RESERVED or nm in LEAN or nm == "sorry" or nm in _REQ_TYPES
                or nm[0].isupper() or any(nm in f for f in frames)):
            stop(f"requires: the bound variable {nm!r} at character {np + 1} must be a new lowercase "
                 f"name, not m, a field, an argument, a generated name (s, x, ys, E, model, ...), a "
                 f"type or a name already in scope")

    k = 0
    while k < len(toks):
        kind, val, pos = toks[k]
        if val in ("(", "["):
            frames.append(set()); k += 1; continue
        if val in (")", "]"):
            if len(frames) == 1:
                stop(f"requires: a closing bracket at character {pos + 1} matches nothing")
            frames.pop(); k += 1; continue
        if kind == "quant":
            k += 1
            groups = 0
            while k < len(toks) and toks[k][1] == "(":          # one or more (names : type) groups
                k += 1
                names = []
                while k < len(toks) and toks[k][0] == "id":
                    names.append(toks[k]); k += 1
                if not names:
                    stop(f"requires: a quantifier at character {pos + 1} binds no variable")
                for _, nm, np in names:
                    fresh(nm, np); frames[-1].add(nm)
                if not (k < len(toks) and toks[k][1] == ":"):
                    stop(f"requires: a binder in ( ) needs a type, at character {pos + 1}")
                k += 1
                if not (k < len(toks) and toks[k][1] in _REQ_TYPES):
                    stop(f"requires: a bound variable needs type Nat or BitVec NUMBER, at character {pos + 1}")
                if toks[k][1] == "BitVec":
                    k += 1
                    if not (k < len(toks) and toks[k][0] == "num"):
                        stop(f"requires: BitVec needs a number, at character {pos + 1}")
                k += 1
                if not (k < len(toks) and toks[k][1] == ")"):
                    stop(f"requires: a bracket behind the quantifier at character {pos + 1} is not closed")
                k += 1
                groups += 1
            if not groups:                                      # a bare binder: names : type, or name < bound
                names = []
                while k < len(toks) and toks[k][0] == "id":
                    names.append(toks[k]); k += 1
                if not names:
                    stop(f"requires: a quantifier at character {pos + 1} binds no variable")
                for _, nm, np in names:
                    fresh(nm, np); frames[-1].add(nm)
                if k < len(toks) and toks[k][1] == ":":
                    k += 1
                    if not (k < len(toks) and toks[k][1] in _REQ_TYPES):
                        stop(f"requires: a bound variable needs type Nat or BitVec NUMBER, at character {pos + 1}")
                    if toks[k][1] == "BitVec":
                        k += 1
                        if not (k < len(toks) and toks[k][0] == "num"):
                            stop(f"requires: BitVec needs a number, at character {pos + 1}")
                    k += 1
                elif not (k < len(toks) and toks[k][1] == "<"):
                    stop(f"requires: the bound variable at character {pos + 1} needs a type "
                         f"(Nat or BitVec NUMBER) or a bound such as i < ...; an untyped binder is refused")
            continue
        if kind == "id":
            after_dot = k > 0 and toks[k - 1][1] == "."
            if after_dot:
                if val in ("isSome", "isNone"):
                    if not (k >= 2 and toks[k - 2][0] == "id" and toks[k - 2][1] in ornull):
                        stop(f"requires: {val!r} at character {pos + 1} is allowed only directly after "
                             f"an argument declared `or null`, as in m.c.{val}")
                elif val not in dot_ok:
                    stop(f"requires: {val!r} at character {pos + 1} may not follow a dot "
                         f"(only a field, an argument, or one of {', '.join(sorted(_REQ_WORDS))})")
            elif val != "m" and not any(val in f for f in frames):
                stop(f"requires: the name {val!r} at character {pos + 1} is not allowed at the front "
                     f"of a term (only m, a bound variable, or a number; a field or an argument must "
                     f"follow a dot)")
        k += 1
    if len(frames) != 1:
        stop("requires: the brackets do not match")

    # write it out anew from the tokens (never the user's own text)
    out, prev = [], None
    for kind, val, pos in toks:
        sp = out != []
        if val in (")", "]", ",", "."):
            sp = False
        elif prev is not None and prev[1] in ("(", "[", "."):
            sp = False
        elif val == "[" and prev is not None and (prev[0] in ("id", "num") or prev[1] in (")", "]")):
            sp = False
        if sp:
            out.append(" ")
        out.append(val)
        prev = (kind, val, pos)
    return "".join(out)


@dataclass
class Struct:
    name: str
    size: int
    align: int
    fields: list          # (name, bytes, offset), in the order of the offsets
    signed: list          # the names of the I fields


@dataclass
class Thing:
    name: str
    writes: bool
    struct: Struct = None      # a struct, or
    size: int = 0              # the bytes of an element
    reg: int = None            # its address: in this register, or
    of: tuple = None           # in this field (thing, field)
    null: bool = False
    length: tuple = None       # (factor, thing, field) or (n,) or ("x", register)
    positions: list = field(default_factory=list)


@dataclass
class Memory:
    structs: list
    arrays: list
    numbers: list         # (name, bits, register)
    returns: tuple        # (bits, register) or None
    position: dict        # (thing, field) -> array
    requires: str = None


def read_struct(line):
    m = re.fullmatch(rf"struct ({NAME}) size (\d+) align (\d+) \[(.*)\]", line)
    if not m:
        stop(f"not a struct line: {line}\n  It looks like: struct Log size 32 align 8 [full : U64 @ 0, cap : U32 @ 24]")
    name, size, align, body = m[1], int(m[2]), int(m[3]), m[4]
    if name in TAKEN or name in LEAN or re.fullmatch(r"From\d+", name):
        stop(f"struct {name}: this file uses the name itself. Give the struct another name here; the name does not matter for the claim")
    fields, signed = [], []
    for part in body.split(","):
        f = re.fullmatch(rf"\s*({NAME}) : ([UI]\d+) @ (\d+)\s*", part)
        if not f or f[2] not in BITS:
            stop(f"struct {name}: not a field: {part.strip()}. It looks like: cap : U32 @ 24")
        fields.append((f[1], BITS[f[2]] // 8, int(f[3])))
        signed += [f[1]] if f[2][0] == "I" else []
    if len({f[0] for f in fields}) != len(fields):
        stop(f"struct {name}: two fields have one name")
    fields.sort(key=lambda f: f[2])
    end = 0
    for n, b, o in fields:
        if o < end:
            stop(f"struct {name}: field {n} at {o} overlaps the field before it")
        if o % b:
            stop(f"struct {name}: field {n} at {o} is not at a multiple of its size {b}")
        end = o + b
    if end > size:
        stop(f"struct {name}: the last field ends at {end}, but the size is {size}")
    if align not in (1, 2, 4, 8, 16) or size % align or any(b > align for _, b, _ in fields):
        stop(f"struct {name}: align {align} does not fit the size or a field")
    return Struct(name, size, align, fields, signed)


def read(text):
    # The description stands in a comment at the head of Memory.lean, and `compared` looks for marks in that file.
    if "/-" in text or "-/" in text:
        stop("the description holds /- or -/. Leave them out, in comments too")
    lines, layouts = [], {}
    for line in text.splitlines():
        line = line.split("--")[0].rstrip()
        if line.strip():
            if line[0].isspace() and lines:
                lines[-1] += " " + line.strip()
            else:
                lines.append(line.strip())
    line = None
    for one in lines:
        if one.startswith("struct "):
            t = read_struct(re.sub(r"\s+", " ", one))
            if t.name in layouts:
                stop(f"struct {t.name} is declared twice")
            layouts[t.name] = t
        elif one.startswith("memory ") and line is None:
            line = re.sub(r"\s+", " ", one)
        else:
            stop(f"not a struct line and not the one memory line: {one}")
    if line is None:
        stop("no memory line")
    rest, structs, arrays, numbers, things, signs = line[len("memory "):], [], [], [], {}, {}
    while rest.startswith("("):
        body, _, rest = rest[1:].partition(")")
        rest = rest.strip()
        m = re.fullmatch(rf"({NAME}) : (.*)", body)
        if not m:
            stop(f"not an argument: ({body})")
        name, what = m[1], m[2]
        if name in things or name in KEYWORDS or name in [n for n, *_ in numbers]:
            stop(f"the name {name} is taken. Choose another one")
        if s := re.fullmatch(rf"(ro|rw)Struct ({NAME}) @ (x[0-7]|{NAME}\.{NAME})( or null)?", what):
            if s[2] not in layouts:
                stop(f"{name}: no struct line for {s[2]}")
            t = Thing(name, s[1] == "rw", struct=layouts[s[2]], null=bool(s[4]))
            structs.append(t)
        elif s := re.fullmatch(rf"(ro|rw)Array ([UI]\d+) @ (x[0-7]|{NAME}\.{NAME}) length (?:(\d+) \* )?({NAME}\.{NAME}|\d+|{NAME})", what):
            t = Thing(name, s[1] == "rw", size=BITS[s[2]] // 8)
            t.length = (int(s[4] or 1), s[5])
            arrays.append(t)
        elif s := re.fullmatch(r"([UI]\d+) @ x([0-7])", what):
            numbers.append((name, BITS[s[1]], int(s[2])))
            signs[name] = s[1][0] == "I"
            continue
        else:
            stop(f"not an argument: ({body})\n  It looks like: (l : rwStruct Log @ x0), (c : roStruct Count @ l.full or null), (d : rwArray U64 @ l.buf length l.cap), (v : U64 @ x1)")
        place = s[3]
        if "." in place:
            t.of = tuple(place.split("."))
            find(things, t.of, 8, f"{name}: its address")
        else:
            t.reg = int(place[1:])
        things[name] = t
    for t in arrays:
        factor, what = t.length
        if what.isdigit():
            t.length = (factor * int(what),)
        elif "." in what:
            t.length = (factor, *what.split("."))
            find(things, t.length[1:], None, f"{t.name}: its length")
            if t.length[2] in things[t.length[1]].struct.signed:
                stop(f"{t.name}: its length {what} is a number with a sign. The library reads a length without one: -1 would be read as the largest number of its size. "
                     "If the function treats a negative number as 'no elements', this memory line cannot say it. If the number is never negative, "
                     "write U32 or U64 and tell the reader that calls with a negative number are left out")
        else:
            reg = [r for n, _, r in numbers if n == what]
            if not reg:
                stop(f"{t.name}: no number {what} for its length")
            if factor != 1 or [b for n, b, _ in numbers if n == what] != [64]:
                stop(f"{t.name}: a length in a register must be a U64, without a factor")
            if signs[what]:
                stop(f"{t.name}: its length {what} is a number with a sign. The library reads a length without one")
            t.length = ("x", reg[0], what)
        if t.of and things[t.of[0]].null:
            stop(f"{t.name}: an array behind {t.of[0]}, which may be NULL, is not supported yet")
        if len(t.length) == 3 and t.length[0] != "x" and things[t.length[1]].null:
            stop(f"{t.name}: a length in {t.length[1]}, which may be NULL, is not supported yet")
    for t in structs:
        if t.of and things[t.of[0]].null:
            stop(f"{t.name}: a struct behind {t.of[0]}, which may be NULL, is not supported yet")
    m = re.fullmatch(rf"returns (?:void|([UI]\d+) @ x([0-7]))((?: position {NAME}\.{NAME} in {NAME})*)(?: requires (.+))?", rest)
    if not m:
        stop(f"after the arguments: {rest}\n  It looks like: returns U32 @ x0 position l.next in d")
    position = {}
    for f, a in re.findall(rf"position ({NAME}\.{NAME}) in ({NAME})", m[3]):
        f = tuple(f.split("."))
        find(things, f, 8, "position")
        if a not in [t.name for t in arrays]:
            stop(f"position {'.'.join(f)}: {a} is no array")
        if things[f[0]].null or f in position or f in [t.of for t in things.values()]:
            stop(f"position {'.'.join(f)}: not for a field of a struct that may be NULL, not twice, and not for a field that is the address of something")
        position[f] = a
    held = [t.reg for t in things.values() if t.reg is not None]
    if len(set(held)) != len(held) or len({r for *_, r in numbers}) != len(numbers):
        stop("two arguments have one register")
    for n, b, r in numbers:
        if r in held and b != 64:
            stop(f"{n}: x{r} holds an address. As a number for the model it is a U64")
    # Small mistakes that would make the claim empty, or that Lean would only find much later (ct2, 26 December).
    places = [t.of for t in things.values() if t.of]
    if two := [f for f in places if places.count(f) > 1]:
        stop(f"{'.'.join(two[0])} is the address of two things. They would have to lie apart, so the claim would say nothing about any call")
    for t in arrays:
        if t.length[0] in (0,):
            stop(f"{t.name}: a length of 0 elements. The array would have no element")
        if len(t.length) == 3 and t.length[0] != "x" and (t.length[1:] in places or t.length[1:] in position):
            stop(f"{t.name}: its length {'.'.join(t.length[1:])} is an address")
    requires = clean_requires(m[4], things) if m[4] else None
    if not things:
        stop("no struct and no array")
    return Memory(structs, arrays, numbers, (BITS[m[1]], int(m[2])) if m[1] else None, position, requires)


def find(things, place, size, what):
    t = things.get(place[0])
    if t is None or t.struct is None:
        stop(f"{what}: {place[0]} is no struct named before")
    f = [f for f in t.struct.fields if f[0] == place[1]]
    if not f or (size and f[0][1] != size):
        stop(f"{what}: struct {t.struct.name} has no field {place[1]}" + (f" of {size} bytes" if size else ""))
    if not t.struct:
        stop(what)
    return f[0]


HEAD = """/- Written by tools/open_door/memory.py from this description. Do not edit.
{source}
`Mem` is this memory in values. `Claim` is the statement for a model: the library's `Works`. The rest are theorems for its proof.
They say nothing about the program. -/
import OpenDoor.{name}
import {rules}{more}

noncomputable section
namespace OpenDoor.{name}
open CertiFFI.Card.Entry CertiFFI.Card.Entry.CallSafety CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep
open CertiFFI.Card.Walk.CalleeFrame CertiFFI.Card.Rules.Release.Export
open CertiFFI.Card.Interrupt (SpanAt)
open IsaWitness.Std IsaWitness.Std.Cycle
open CertiFFI.Card.Entry.CallSafety.Claim (memory reg arg Kept)
open CertiFFI.Card.Entry.CallSafety.Claim.Memory
set_option autoImplicit false
set_option linter.unusedVariables false
"""


BEGIN, END, THEN = HEAD.split("{source}")[0], "\n`Mem` is this memory in values.", "/-! ## 3."


def declared(text):
    """The names that this text of `memory` declares, for a structure also `mk` and its fields."""
    names, struct = [], None
    for line in text.splitlines():
        if m := re.match(r"(abbrev|def|structure|theorem) ([\w.«»]+)", line):
            struct = m[2] if m[1] == "structure" else None
            names += [m[2]] + ([f"{struct}.mk"] if struct else [])
        elif struct and (m := re.match(r"  ([\w«»]+) : ", line)):
            names.append(f"{struct}.{m[1]}")
    return names


def compared(name, text):
    """For `check`. Is this Memory.lean what `memory` writes for the description in its head? What the claim says stands in front of section 3;
    behind it are theorems, which the kernel checks. Returns the lines of the description without comments, and the names declared up to there."""
    if not text.startswith(BEGIN) or END not in text:
        stop("Memory.lean does not begin with a description. The command `memory` writes this file")
    source = text[len(BEGIN):text.index(END)]
    rules = re.search(r"^import (CertiFFI\.\S+)$", text, re.M)
    for ways in (None, lambda writer: ""):
        if rules is None or rules[1] != RULES:
            break
        fresh = Writer(name, read(source), source, RULES).text(ways)
        if text.split(THEN)[0] == fresh.split(THEN)[0] and THEN in text:
            lines = [re.sub(r"\s+", " ", x.split("--")[0]).strip() for x in source.splitlines()]
            return [x for x in lines if x], declared(fresh.split(THEN)[0].split(END)[1])
    stop("Memory.lean is not what `memory` writes for the description in its head. Do not edit it: change the description and run `memory` again")


class Writer:
    def __init__(self, name, m, source, rules):
        self.name, self.m, self.source, self.rules = name, m, source, rules
        self.all = m.structs + m.arrays
        self.out = []

    def put(self, *lines):
        self.out += lines

    # --- small pieces of Lean text
    def lean(self, t):
        return f"{t.name}Block" if t.struct else f"{t.name}Array"

    def base(self, t):
        return f"{self.lean(t)}.base s" if t.struct else f"itemAt s {self.lean(t)} 0"

    def place(self, t):
        return f".reg {t.reg}" if t.reg is not None else f".stored (.reg {self.root(t)}) {self.offset(t)}" if self.flat(t) else \
            f".stored ({self.place(self.thing(t.of[0]))}) {self.offset(t)}"

    def thing(self, n):
        return next(t for t in self.all if t.name == n)

    def flat(self, t):
        return t.of and self.thing(t.of[0]).reg is not None

    def root(self, t):
        return self.thing(t.of[0]).reg

    def offset(self, t):
        return next(o for n, _, o in self.thing(t.of[0]).struct.fields if n == t.of[1])

    def valtype(self, t):
        """The Lean type of what a thing holds."""
        return (f"Option {t.struct.name}" if t.null else t.struct.name) if t.struct else f"List (BitVec {8 * t.size})"

    def cell(self, t, f, x):
        """What a field holds, for a proof."""
        a = self.m.position.get((t.name, f))
        return f"itemAt s {a}Array {x}.{name(f)}" if a else f"{x}.{name(f)}"

    def told(self, t, f, x):
        """The same in the claim."""
        a = self.m.position.get((t.name, f))
        return f"{a}0 + BitVec.ofNat 64 ({self.thing(a).size} * {x}.{name(f)})" if a else f"{x}.{name(f)}"

    def bases(self, t):
        """The arrays into which fields of struct t point."""
        return list(dict.fromkeys(a for (s, _), a in self.m.position.items() if s == t.name))

    def cells(self, t, now=True, what="Cells"):
        """`lCells` with the starts of these arrays: as the machine finds them (`now`), or as the caller's structs say."""
        return " ".join([t.name + what] + [f"({a}Array.place.address s)" if now else f"({a}Start s x)" for a in self.bases(t)])

    def update(self, t, change):
        """`m` with a change in thing t; for a struct `change` is one or more fields."""
        if not t.struct:
            return f"{{ m with {t.name} := {change} }}"
        if t.null:
            return f"{{ m with {t.name} := some {{ y with {change} }} }}"
        return f"{{ m with {t.name} := {{ m.{t.name} with {change} }} }}"

    # --- the file
    def text(self, ways=None):
        """`ways`: makes section 6 from this writer (memory_ways.py)."""
        m = self.m
        self.put(HEAD.format(source=self.source.strip().replace("-/", "- /"), name=self.name, rules=self.rules,
                             more="".join(f"\nimport {x}" for x in (f"OpenDoor.{self.name}.Paths", "CertiFFI.Card.Entry.CallSafety.TransferOps")) if ways else ""))
        self.values()
        self.claim()
        self.objects()
        self.call()
        for t in self.all:
            self.struct_steps(t) if t.struct else self.array_steps(t)
        self.finish()
        self.guarantee()
        if ways:
            self.put(ways(self))
        self.put(f"end OpenDoor.{self.name}", "end", "")
        return "\n".join(self.out)

    def values(self):
        m = self.m
        self.put("/-! ## 1. The memory in values -/")
        done = set()
        for t in m.structs:
            if t.struct.name in done:
                if any(k[0] == t.name for k in m.position):
                    stop(f"{t.name}: two structs of one type, one of them with a position, are not supported yet")
                continue
            done.add(t.struct.name)
            self.put(f"structure {t.struct.name} where")
            for f, b, o in t.struct.fields:
                a = m.position.get((t.name, f))
                of = [x for x in self.all if x.of == (t.name, f)]
                note = f"a position in `{a}`: 0 is the first element, {a}.length the place right behind the last one" if a else \
                    f"the address of `{of[0].name}`" + (", 0 for none" if of[0].null else "") if of else f"{b} bytes at {o}"
                self.put(f"  /-- {note} -/", f"  {name(f)} : " + ("Nat" if a else f"BitVec {8 * b}"))
        self.put("/-- What the function can reach. -/", "structure Mem where")
        for t in self.all:
            self.put(f"  {t.name} : {self.valtype(t)}")
        writes = [t for t in self.all if t.writes]
        self.kind = "all" if len(writes) == len(self.all) else "some" if writes else "none"
        if self.kind == "some":
            self.put("/-- What the function writes: the model gives these. All others stay as they are. -/", "structure After where")
            for t in writes:
                self.put(f"  {t.name} : {self.valtype(t)}")
            self.put("/-- The whole memory afterwards. -/",
                     f"def After.on (r : After) (m : Mem) : Mem := {{ m with {', '.join(f'{t.name} := r.{t.name}' for t in writes)} }}")

    def claim(self):
        m = self.m
        self.put("", "/-! ## 2. The claim -/")
        for t in m.structs:
            parts = ", ".join(f"⟨{o}, {b}, 1, []⟩" for _, b, o in t.struct.fields)
            self.put(f"abbrev {t.name}Block : Block := ⟨{self.place(t)}, {t.struct.size}, {t.struct.align}, [{parts}], "
                     f"{'.update' if t.writes else '.read'}, {str(t.null).lower()}, false⟩")
        for t in m.arrays:
            if len(t.length) == 1:
                length = f".fixed {t.length[0]}"
            elif t.length[0] == "x":
                length = f".reg {t.length[1]}"
            else:
                k, s, f = t.length
                src = self.thing(s)
                _, b, o = find({s: src}, (s, f), None, t.name)
                length = f".stored ({self.place(src)}) {o} {b}" if k == 1 else f".computed (.stored ({self.place(src)}) {o} {b} false) 0 1 {k}"
            self.put(f"abbrev {t.name}Array : ArrayArg := ⟨{t.size}, {self.place(t)}, {length}, {'.update' if t.writes else '.read'}⟩")
        bs, as_ = ", ".join(self.lean(t) for t in m.structs), ", ".join(self.lean(t) for t in m.arrays)
        self.put(f"abbrev blocks : List Block := [{bs}]", f"abbrev arrays : List ArrayArg := [{as_}]")
        for t in m.structs:
            fs = t.struct.fields
            y = t.struct.name
            starts = "".join(f"({a}0 : BitVec 64) " for a in self.bases(t))
            self.put(f"/-- `{t.name}` as it stands in memory, and back." + "".join(f" `{a}0`: the address of element 0 of `{a}`." for a in self.bases(t)) + " -/",
                     f"def {t.name}Cells {starts}(y : {y}) : Contents {t.name}Block.parts :=",
                     "  (" + ", ".join(f"#v[{self.told(t, f, 'y')}]" for f, *_ in fs) + ", ())",
                     f"def {t.name}Of {starts}(c : Contents {t.name}Block.parts) : {y} :=", "  { " + ", ".join(
                         f"{name(f)} := " + self.back(t, f, "c" + ".2" * i + ".1[0]") for i, (f, *_) in enumerate(fs)) + " }")
        xs = {t.name: "x" + ".2" * i + ".1" for i, t in enumerate(m.structs)} | {t.name: "ys" + ".2" * i + ".1" for i, t in enumerate(m.arrays)}
        self.xs = xs
        self.starts = list(dict.fromkeys(m.position.values()))
        for a in self.starts:
            t = self.thing(a)
            where = f"{xs[t.of[0]]}{'.2' * self.index(*t.of)}.1[0]" if t.of else f"arg 64 s {t.reg}"
            self.put(f"/-- The address of element 0 of `{a}`, as the {'caller wrote it in `' + '.'.join(t.of) + '`' if t.of else 'register holds it'}. -/",
                     f"def {a}Start ({'_' if t.of else 's'} : State) ({'x' if t.of else '_'} : Ins blocks) : BitVec 64 := {where}")
        get = []
        for t in self.all:
            x = xs[t.name]
            get.append(f"{t.name} := " + (x if not t.struct else f"({x} : Option (Contents {t.name}Block.parts)).map ({t.name}Of)" if t.null else f"{self.cells(t, False, 'Of')} {x}"))
        self.put("/-- The values of what the caller gives. -/", "def view (s : State) (x : Ins blocks) (ys : Rows arrays) : Mem :=", "  { " + ", ".join(get) + " }")
        r = "r" if self.kind != "none" else "()"
        self.result = {"all": "Mem", "some": "After", "none": "Unit"}[self.kind]

        def give(t):
            if not t.writes:
                return "()"
            if not t.struct:
                return f"r.{t.name}"
            return f"r.{t.name}.map {t.name}Cells" if t.null else f"{self.cells(t, False)} r.{t.name}"
        self.put("/-- What the model gives, as it stands in memory. -/",
                 f"def back (s : State) (x : Ins blocks) ({'r' if self.kind != 'none' else '_r'} : {self.result}) : Outs blocks × Results arrays :=",
                 "  ((" + ", ".join([give(t) for t in m.structs] + ["()"]) + "), (" + ", ".join([give(t) for t in m.arrays] + ["()"]) + "))")
        conds = [f"{xs[s]}{'.2' * self.index(s, f)}.1[0] = {a}Start s x + BitVec.ofNat 64 ({self.thing(a).size} * (view s x ys).{s}.{name(f)}) ∧ (view s x ys).{s}.{name(f)} ≤ (view s x ys).{a}.length"
                 for (s, f), a in m.position.items()]
        if m.requires:
            conds.append(f"(let m := view s x ys; {m.requires})")
        cond = " ∧ ".join(conds) or "True"
        self.put("/-- The conditions on the call beside those of `Works`" + (": each position is one in its array" if m.position else "") + ". -/",
                 f"def allowed ({'s' if conds else '_'} : State) ({'x' if conds else '_'} : Ins blocks) ({'ys' if conds else '_'} : Rows arrays) : Prop := {cond}")
        args = "".join(f"BitVec {b} → " for _, b, _ in m.numbers)
        gives = "" if self.kind == "none" else self.result
        ret = f"BitVec {m.returns[0]}" if m.returns else ""
        if not ret and not gives:
            stop("the function returns nothing and writes nothing: there is nothing to prove")
        self.model = f"Mem → {args}{' × '.join(x for x in (ret, gives) if x)}"
        call = "model (view s x ys)" + "".join(f" (arg {b} s {r})" for _, b, r in m.numbers)
        self.callm = "model m0" + "".join(f" (arg {b} s {r})" for _, b, r in m.numbers)
        val = f"({call}).1" if ret and gives else call if ret else "()"
        aft = f"({call}).2" if ret and gives else f"({call})" if gives else "()"
        self.val = f"({self.callm}).1" if ret and gives else self.callm if ret else None
        self.aft = f"({self.callm}).2" if ret and gives else f"({self.callm})" if gives else "()"
        answer = f".bits {m.returns[1]} 0 {m.returns[0]}" if m.returns else ".void"
        self.answer_type = " × ".join(x for x in (ret, gives) if x)
        self.put(f"/-- Result and memory afterwards, in the words of `Works`. -/",
                 f"def value (model : {self.model}) (s : State) (x : Ins blocks) (ys : Rows arrays) : {ret or 'Unit'} × Outs blocks × Results arrays :=",
                 f"  ({val}, back s x {aft if gives else '()'})")
        self.statement = f"Works code [] blocks arrays [] [] false 18 ({answer}) [] allowed (fun _ _ _ => 0) none (value model)"
        self.put("/-- **The statement.** `model` gets the memory and the numbers" + (f" {', '.join(n for n, *_ in m.numbers)}" if m.numbers else "") + " and gives " +
                 " and ".join(x for x in ("the result" if ret else "", "the memory afterwards" if gives else "") if x) + ". -/",
                 f"def Claim (model : {self.model}) : Prop :=",
                 f"  {self.statement}")

        self.within = [(s, f, a) for (s, f), a in m.position.items() if self.thing(s).writes]
        if self.within:
            now = f"(let r := {aft if self.kind == 'all' else f'({aft}.on (view s x ys))'}; " if gives else None
            self.put("/-- **The second statement.** `itemAt` counts modulo 2^64, so `Claim` alone also accepts a position that is 2^64 / size too large. This one says",
                     "that each position that the model gives is one in its array, or right behind its end. The conditions are those of `Works`. -/",
                     f"def Within (model : {self.model}) : Prop :=",
                     "  ∀ {E : Env} {s : State} {x : Ins blocks} {ys : Rows arrays}, All E s blocks x → Supply E s arrays ys → allowed s x ys →",
                     f"    ApartAll [] (⟨true, below s 0, 0⟩ :: (areas s blocks x ++ arrayAreas s arrays ys)) →",
                     "    " + now + " ∧ ".join(f"r.{s}.{name(f)} ≤ r.{a}.length" for s, f, a in self.within) + ")")

    def index(self, s, f):
        return [n for n, *_ in self.thing(s).struct.fields].index(f)

    def back(self, t, f, x):
        a = self.m.position.get((t.name, f))
        return f"({x} - {a}0).toNat / {self.thing(a).size}" if a else x

    def objects(self):
        m = self.m
        self.put("", "/-! ## 3. The memory at one moment of the run -/")
        objs = ["stackObj s 0"]
        for t in m.structs:
            cells = f"m.{t.name}.map {t.name}Cells" if t.null else f"{self.cells(t)} m.{t.name}"
            objs.append(f"{'maybeObj' if t.null else 'blockObj'} s {t.name}Block (by decide) ({cells})")
        for t in m.arrays:
            objs.append(f"arrayObj s {t.name}Array m0.{t.name}.length m.{t.name}")
        self.at = {t.name: i + 1 for i, t in enumerate(self.all)}
        used = "m0" if m.arrays else "_m0"
        self.put(f"def objects (s : State) ({used} m : Mem) : List Obj :=", "  [" + ",\n    ".join(objs) + "]",
                 "/-- The areas that the function may touch, for a call with the memory `m0`. -/",
                 "def touched (s : State) (m0 : Mem) : List Area := (objects s m0 m0).map Obj.area",
                 "/-- `Here s m0 m V`: the call began with the values `m0`, the memory `V` of this moment holds the values `m`, and nothing else has changed. -/",
                 "abbrev Here (s : State) (m0 m : Mem) (V : Bytes) : Prop := Now s (touched s m0) (objects s m0 m) V")

    def call(self):
        m = self.m
        self.put("", "/-! ## 4. What a proof may use about the call -/", "structure Call (E : Env) (s : State) (m0 : Mem) : Prop where")
        starts = []
        for t in self.all:
            n = t.name
            if t.struct and t.null:
                self.put(f"  {n}_given : ∀ y, m0.{n} = some y → BlockGiven {n}Block E s ({n}Cells y)")
                self.put(f"  {n}_null : m0.{n} = none → {n}Block.base s = 0")
            elif t.struct:
                self.put(f"  {n}_given : BlockGiven {n}Block E s ({self.cells(t)} m0.{n})")
            else:
                self.put(f"  {n}_given : ArrayGiven {n}Array E s m0.{n}")
        self.put("  apart : ApartAll [] (touched s m0)")
        for (s, f), a in m.position.items():
            self.put(f"  /-- The position is one in the array, or right behind its end. -/", f"  {s}_{f}_in : m0.{s}.{name(f)} ≤ m0.{a}.length")
        if m.requires:
            self.put(f"  required : (let m := m0; {m.requires})")
        self.put("variable {E : Env} {s : State} {m0 m : Mem} {V : Bytes}")
        for t in self.all:
            n = t.name
            if t.of:
                own = self.thing(t.of[0])
                off, i = self.offset(t), self.index(*t.of)
                proof = f"call.{own.name}_given.pointer ((call.{own.name}_given.holds (.in{'r' if own.writes else 'l'} rfl)){'.2' * i}.1 0 (by decide))"
                self.put(f"/-- The field `{own.name}.{t.of[1]}` is the address of `{n}`. -/",
                         f"theorem Call.{n}_at (call : Call E s m0) : m0.{own.name}.{name(t.of[1])} = " +
                         (f"{n}Block.base s := ({proof}).symm" if t.struct else f"itemAt s {n}Array 0 :=\n  Eq.trans (Eq.symm ({proof})) (itemAt_zero s {n}Array)"))
            elif t.struct:
                self.put(f"theorem {n}_at (s : State) : s.regs.gpr[{t.reg}] = {n}Block.base s := rfl")
            else:
                self.put(f"theorem {n}_at (s : State) : s.regs.gpr[{t.reg}] = itemAt s {n}Array 0 := itemAt_zero s {n}Array")
            if t.struct and t.null:
                self.put(f"theorem Call.{n}_some (call : Call E s m0) {{y : {t.struct.name}}} (there : m0.{n} = some y) : {n}Block.base s ≠ 0 := (call.{n}_given y there).some")
            if not t.struct:
                self.length(t)
                low = f"call.{n}_given.low"
                self.put(f"/-- Two positions have the same address only if they are the same. -/",
                         f"theorem Call.{n}_same (call : Call E s m0) {{i j : Nat}} (hi : i ≤ m0.{n}.length) (hj : j ≤ m0.{n}.length) :",
                         f"    itemAt s {n}Array i = itemAt s {n}Array j ↔ i = j := itemAt_inj {low} (by decide) hi hj",
                         f"theorem Call.{n}_less (call : Call E s m0) {{i j : Nat}} (hi : i ≤ m0.{n}.length) (hj : j ≤ m0.{n}.length) :",
                         f"    itemAt s {n}Array i < itemAt s {n}Array j ↔ i < j := itemAt_lt {low} (by decide) hi hj",
                         f"theorem Call.{n}_le (call : Call E s m0) {{i j : Nat}} (hi : i ≤ m0.{n}.length) (hj : j ≤ m0.{n}.length) :",
                         f"    itemAt s {n}Array i ≤ itemAt s {n}Array j ↔ i ≤ j := itemAt_le {low} (by decide) hi hj",
                         f"/-- An array never changes its length. -/",
                         f"theorem {n}_length (now : Here s m0 m V) : m.{n}.length = m0.{n}.length :=",
                         f"  ArrayHolds.length (now.holds _ (List.mem_of_getElem? (i := {self.at[n]}) rfl))")
        self.begin()

    def length(self, t):
        n = t.name
        if len(t.length) == 1:
            self.put(f"theorem Call.{n}_count (call : Call E s m0) : m0.{n}.length = {t.length[0]} := call.{n}_given.count")
        elif t.length[0] == "x":
            self.put(f"theorem Call.{n}_count (call : Call E s m0) : m0.{n}.length = (arg 64 s {t.length[1]}).toNat := (call.{n}_given.count).symm")
        else:
            k, sn, f = t.length
            own = self.thing(sn)
            use, i = "r" if own.writes else "l", self.index(sn, f)
            holds = f"((call.{sn}_given.holds (.in{use} rfl)){'.2' * i}.1 0 (by decide))"
            self.put(f"/-- The length of `{n}` stands in `{sn}.{f}`. -/",
                     f"theorem Call.{n}_count (call : Call E s m0) : m0.{n}.length = {'' if k == 1 else f'{k} * '}m0.{sn}.{name(f)}.toNat :=")
            if k == 1:
                self.put(f"  (call.{n}_given.count_field call.{sn}_given {holds}).symm")
            else:
                self.put(f"  computed_count call.{n}_given call.{sn}_given {holds}")

    def begin(self):
        """From the premises of `Works` to `Call`, and the first `Here`."""
        m = self.m
        pat_x, pat_y = tuple_("x", m.structs), tuple_("y", m.arrays)
        for a in self.starts:
            t = self.thing(a)
            self.put(f"theorem {a}_start {{x : Ins blocks}} (given : All E s blocks x) : {a}Start s x = {a}Array.place.address s := " + ("rfl" if not t.of else "by"))
            if t.of:
                own = self.thing(t.of[0])
                g = "given" + ".2" * m.structs.index(own) + ".1"
                self.put(f"  obtain {pat_x} := x", f"  have g : BlockGiven {own.name}Block E s x{m.structs.index(own)} := {g}",
                         f"  exact (g.pointer ((g.holds (.in{'r' if own.writes else 'l'} rfl)){'.2' * self.index(*t.of)}.1 0 (by decide))).symm")
        self.put("/-- `Works` speaks of blocks and rows; this is the same in values. -/",
                 "theorem begin_ {x : Ins blocks} {ys : Rows arrays} (given : All E s blocks x) (supply : Supply E s arrays ys) (ok : allowed s x ys)",
                 "    (apart : ApartAll [] (⟨true, below s 0, 0⟩ :: (areas s blocks x ++ arrayAreas s arrays ys))) :",
                 "    touched s (view s x ys) = ⟨true, below s 0, 0⟩ :: (areas s blocks x ++ arrayAreas s arrays ys) ∧ Call E s (view s x ys) := by",
                 f"  obtain {pat_x} := x", f"  obtain {pat_y} := ys")
        nulls = [i for i, t in enumerate(m.structs) if t.null]
        for i in nulls:
            self.put(f"  change Option (Contents {m.structs[i].name}Block.parts) at x{i}")
        px, py = pat_x.replace("⟨⟩", "()"), pat_y.replace("⟨⟩", "()")
        for a in self.starts:
            self.put(f"  have p_{a} : {a}Start s {px} = {a}Array.place.address s := {a}_start given")
        # the cells of what was read are what was read
        for i, t in enumerate(m.structs):
            pos = [(k, f) for k, (f, *_) in enumerate(t.struct.fields) if (t.name, f) in m.position]
            if t.null:
                self.put(f"  have e{i} : ∀ z, {t.name}Cells ({t.name}Of z) = z := fun z => by simp only [{t.name}Cells, {t.name}Of, WriteGen.one_eta]; rfl")
            else:
                self.put(f"  have e{i} : {self.cells(t)} ({self.cells(t, False, 'Of').replace(' x)', ' ' + px + ')')} x{i}) = x{i} := by")
                if self.bases(t):
                    self.put(f"    rw [{', '.join(f'← p_{a}' for a in self.bases(t))}]")
                for j, ((sn, f), a) in enumerate(m.position.items()):
                    if sn == t.name:
                        self.put(f"    have h{j} := (ok{'.2.2' * j}).1.symm", f"    simp only [view] at h{j}")
                names = [f"h{j}" for j, (sn, f) in enumerate(m.position) if sn == t.name]
                if names:
                    self.put(f"    simp only [{t.name}Of] at {' '.join(names)}")
                self.put(f"    simp only [{t.name}Cells, {t.name}Of, {''.join(n + ', ' for n in names)}WriteGen.one_eta]", "    rfl")
        cases = " <;> ".join(f"cases x{i}" for i in nulls)
        self.put(f"  have same : touched s (view s {px} {py}) = ⟨true, below s 0, 0⟩ :: (areas s blocks {px} ++ arrayAreas s arrays {py}) := by",
                 f"    {cases + ' <;> ' if cases else ''}rfl",
                 "  refine ⟨same, ?_⟩",
                 "  constructor")
        for i, t in enumerate(self.all):
            if not t.struct:
                self.put(f"  · exact supply{'.2' * (i - len(m.structs))}.1")
            elif t.null:
                path = "given" + ".2" * i + ".1"
                self.put("  · intro y h", f"    cases x{i} with", "    | none => exact nomatch h",
                         f"    | some z => cases h; rw [e{i}]; exact {path}",
                         "  · intro h", f"    cases x{i} with", f"    | none => exact {path}", "    | some z => exact nomatch h")
            else:
                self.put(f"  · show BlockGiven {t.name}Block E s ({self.cells(t)} ({self.cells(t, False, 'Of').replace(' x)', ' ' + px + ')')} x{i}))", f"    rw [e{i}]; exact given{'.2' * i}.1")
        self.put("  · rw [same]; exact apart")
        n = len(m.position)
        for j in range(n):
            self.put(f"  · exact (ok{'.2.2' * j}).2" + ("" if j == n - 1 and not m.requires else ".1"))
        if m.requires:
            self.put("  · exact ok" + ".2.2" * n)
        self.put("/-- At the first instruction. -/", "theorem Call.start (call : Call E s m0) : Here s m0 m0 (memory s) := by",
                 "  refine ⟨rfl, call.apart, ?_, ?_, OthersUnchanged.start s _⟩")
        lows, holds = ["  · exact .inl rfl"], ["  · trivial"]
        for t in self.all:
            use = ".inr rfl" if t.writes else ".inl rfl"
            n = t.name
            if t.struct and t.null:
                lows += [f"  · show (maybeObj s {n}Block _ (m0.{n}.map {n}Cells)).area.size = 0 ∨ _",
                         f"    cases h : m0.{n} with", "    | none => exact .inl rfl", f"    | some y => exact .inr (call.{n}_given y h).low"]
                holds += [f"  · show (maybeObj s {n}Block _ (m0.{n}.map {n}Cells)).holds _", f"    cases h : m0.{n} with", "    | none => trivial",
                          f"    | some y => exact BlockHolds.start (call.{n}_given y h) ({use})"]
            elif t.struct:
                lows.append(f"  · exact .inr call.{n}_given.low")
                holds.append(f"  · exact BlockHolds.start call.{n}_given ({use})")
            else:
                lows.append(f"  · exact .inr call.{n}_given.low")
                holds.append(f"  · exact ArrayHolds.start call.{n}_given ({use})")
        k = len(self.all) + 1
        pat = "rfl | " * k + "h"
        for part in (lows, holds):
            var = "a" if part is lows else "o"
            self.put(f"  · intro {var} h",
                     f"    simp only [touched, objects, List.map, List.mem_cons] at h" if var == "a" else "    simp only [objects, List.mem_cons] at h",
                     f"    rcases h with {pat}", *["  " + x for x in part], "    · exact nomatch h")

    def struct_steps(self, t):
        n, S, k = t.name, t.struct, self.at[t.name]
        use = ".inr rfl" if t.writes else ".inl rfl"
        self.put("", f"/-! ### `{n}`: loads" + (" and stores" if t.writes else "") + " -/")
        hyp, gives = "", f"m.{n}"
        given = f"call.{n}_given"
        there = f"(List.mem_of_getElem? (i := {k}) rfl)"
        slot = "rfl"
        if t.null:
            self.put(f"/-- A pointer that was not NULL at the call is not NULL now. -/",
                     f"theorem {n}_there (now : Here s m0 m V) {{y : {S.name}}} (h : m.{n} = some y) : ∃ y0, m0.{n} = some y0 := by",
                     f"  have e : (objects s m0 m)[{k}]?.map Obj.area = (objects s m0 m0)[{k}]?.map Obj.area := by",
                     f"    rw [← List.getElem?_map, ← List.getElem?_map]; exact congrArg (fun l => l[{k}]?) now.areas",
                     f"  cases h0 : m0.{n} with", "  | some y0 => exact ⟨y0, rfl⟩",
                     f"  | none => simp [objects, h, h0, maybeObj, blockObj] at e",
                     f"theorem {n}_none (now : Here s m0 m V) : m.{n} = none ↔ m0.{n} = none := by",
                     f"  cases h : m.{n} with",
                     f"  | some y => obtain ⟨y0, h0⟩ := {n}_there now h; simp [h0]",
                     f"  | none =>",
                     f"    have e : (objects s m0 m)[{k}]?.map Obj.area = (objects s m0 m0)[{k}]?.map Obj.area := by",
                     f"      rw [← List.getElem?_map, ← List.getElem?_map]; exact congrArg (fun l => l[{k}]?) now.areas",
                     f"    cases h0 : m0.{n} with | none => simp | some y0 => simp [objects, h, h0, maybeObj, blockObj] at e",
                     f"/-- The test for NULL in the program is the question whether there is a `{n}`. -/",
                     f"theorem {n}_is (call : Call E s m0) (now : Here s m0 m V) : {n}Block.base s = 0 ↔ m.{n} = none := by",
                     f"  rw [{n}_none now]",
                     f"  refine ⟨fun z => ?_, call.{n}_null⟩",
                     f"  cases h : m0.{n} with | none => rfl | some y => exact absurd z (call.{n}_some h)",
                     f"theorem {n}_slot {{y : {S.name}}} (h : m.{n} = some y) :",
                     f"    (objects s m0 m)[{k}]? = some (blockObj s {n}Block (by decide) ({self.cells(t)} y)) := by simp [objects, h, maybeObj]")
            hyp, gives = f" {{y : {S.name}}} (h : m.{n} = some y)", "y"
            there = f"(List.mem_of_getElem? ({n}_slot (m0 := m0) (s := s) h))"
            slot = f"({n}_slot (m0 := m0) (s := s) h)"
            given = f"(call.{n}_given y0 h0)"
        pre = [f"  obtain ⟨y0, h0⟩ := {n}_there now h"] if t.null else []
        for i, (f, b, o) in enumerate(S.fields):
            v = self.cell(t, f, gives)
            self.put(f"theorem load_{n}_{f} (call : Call E s m0) (now : Here s m0 m V){hyp} {{p : BitVec 64}} (at_ : p = {n}Block.base s + BitVec.ofNat 64 {o}) :",
                     f"    SpanAt (InAreas (touched s m0)) p {b} {b} ∧ ReadOK s V p {b} ({v}) := by", *pre,
                     f"  exact now.loadField {given} ({use}) {there} at_ (by decide) (by decide) (by decide) (fun q => q{'.2' * i}.1 0 (by decide))")
        pairs = [(i, a, c) for i, (a, c) in enumerate(zip(S.fields, S.fields[1:])) if a[1] == c[1] and a[1] in (4, 8) and a[2] + a[1] == c[2]]
        for i, (f, b, o), (g, _, _) in pairs:
            pair, join = ("Pair32.pair8", "two_words") if b == 4 else ("IsaWitness.Release.Export.SvebM1b.pair16", "WriteGen.two_longs")
            self.put(f"/-- `ldp`: two fields at once. -/",
                     f"theorem load_{n}_{f}_{g} (call : Call E s m0) (now : Here s m0 m V){hyp} {{p : BitVec 64}} (at_ : p = {n}Block.base s + BitVec.ofNat 64 {o}) :",
                     f"    SpanAt (InAreas (touched s m0)) p {2 * b} {b} ∧ ReadOK s V p {2 * b} ({pair} ({self.cell(t, f, gives)}) ({self.cell(t, g, gives)})) := by", *pre,
                     f"  exact now.loadField {given} ({use}) {there} at_ (by decide) (by decide) (by decide)",
                     f"    (fun q => {join} (q{'.2' * i}.1 0 (by decide)) (by rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact q{'.2' * (i + 1)}.1 0 (by decide)))")
        if not t.writes:
            return
        for i, (f, b, o) in enumerate(S.fields):
            a = self.m.position.get((n, f))
            var, val = ("{k : Nat}", f"itemAt s {a}Array k") if a else (f"{{v : BitVec {8 * b}}}", "v")
            new = "k" if a else "v"
            rest = len(S.fields) - i - 1
            miss = "(Updated.miss (by decide) " * i + "(Updated.field " + "(Updated.miss (by decide) " * rest + "trivial" + ")" * (rest + i + 1)
            to = self.update(t, f"{name(f)} := {new}")
            self.put(f"theorem store_{n}_{f} (call : Call E s m0) (now : Here s m0 m V){hyp} {{p : BitVec 64}} (at_ : p = {n}Block.base s + BitVec.ofNat 64 {o})",
                     f"    {{d : BitVec ({b} * 8)}} {var} (data : d = {val}) : SpanAt (InAreas (touched s m0)) p {b} {b} ∧ WriteNormalOK E s p {b} ∧",
                     f"      Here s m0 {to} (patch V p {b} (fun j => d.extractLsb' (8 * j) 8)) := by", *pre,
                     f"  exact now.storeField (y' := {self.cells(t)} {{ {gives} with {name(f)} := {new} }}) {given} rfl (i := {k}) {slot} at_ data (by decide) (by decide) (by decide) (by decide) (by decide)",
                     f"    (fun _ => by decide) {miss}")
        for i, (f, b, o), (g, _, o2) in pairs:
            fa, ga = self.m.position.get((n, f)), self.m.position.get((n, g))
            v1, x1 = ("{j1 : Nat}", f"itemAt s {fa}Array j1") if fa else (f"{{v1 : BitVec {8 * b}}}", "v1")
            v2, x2 = ("{j2 : Nat}", f"itemAt s {ga}Array j2") if ga else (f"{{v2 : BitVec {8 * b}}}", "v2")
            n1, n2 = "j1" if fa else "v1", "j2" if ga else "v2"
            pair, split = ("Pair32.pair8", "patch_two_w") if b == 4 else ("IsaWitness.Release.Export.SvebM1b.pair16", "patch_two_x")
            hs = "(y := y) h " if t.null else ""
            use2 = f"{given}.store (by decide) (by decide)"
            self.put(f"/-- `stp`: two fields at once. -/",
                     f"theorem store_{n}_{f}_{g} (call : Call E s m0) (now : Here s m0 m V){hyp} {{p : BitVec 64}} (at_ : p = {n}Block.base s + BitVec.ofNat 64 {o})",
                     f"    {{d : BitVec ({2 * b} * 8)}} {v1} {v2} (data : d = {pair} ({x1}) ({x2})) : SpanAt (InAreas (touched s m0)) p {2 * b} {b} ∧ WriteNormalOK E s p {2 * b} ∧",
                     f"      Here s m0 {self.update(t, f'{name(f)} := {n1}, {name(g)} := {n2}')} (patch V p {2 * b} (fun j => d.extractLsb' (8 * j) 8)) := by",
                     f"  have one := store_{n}_{f} call now {'h ' if t.null else ''}at_ (d := {x1}) rfl",
                     f"  have two := store_{n}_{g} call one.2.2 {'rfl ' if t.null else ''}(p := p + BitVec.ofNat 64 {b}) (by rw [at_, BitVec.add_assoc, ← BitVec.ofNat_add]) (d := {x2}) rfl",
                     f"  rw [{split} V p data]", *pre,
                     f"  have g := {given}", "  subst at_",
                     f"  exact ⟨g.span (now.mem {there}) (by decide) (by decide) (by decide), g.store (by decide) (by decide), two.2.2⟩")

    def array_steps(self, t):
        n, k, z = t.name, self.at[t.name], t.size
        use = ".inr rfl" if t.writes else ".inl rfl"
        A = f"{n}Array"
        there = f"(List.mem_of_getElem? (i := {k}) rfl)"
        self.put("", f"/-! ### `{n}`: loads" + (" and stores" if t.writes else "") + ". The question about the program is `i < m." + n + ".length`. -/",
                 f"theorem load_{n} (call : Call E s m0) (now : Here s m0 m V) {{p : BitVec 64}} {{i : Nat}} (at_ : p = itemAt s {A} i) (hi : i < m.{n}.length) :",
                 f"    SpanAt (InAreas (touched s m0)) p {z} {z} ∧ ReadOK s V p {z} m.{n}[i] :=",
                 f"  now.loadItem (a := {A}) call.{n}_given ({use}) {there} at_ hi")
        if t.writes:
            self.put(f"theorem store_{n} (call : Call E s m0) (now : Here s m0 m V) {{p : BitVec 64}} {{i : Nat}} (at_ : p = itemAt s {A} i) (hi : i < m.{n}.length)",
                     f"    {{d : BitVec ({z} * 8)}} {{v : BitVec {8 * z}}} (data : d = v) : SpanAt (InAreas (touched s m0)) p {z} {z} ∧ WriteNormalOK E s p {z} ∧",
                     f"      Here s m0 {{ m with {n} := m.{n}.set i v }} (patch V p {z} (fun j => d.extractLsb' (8 * j) 8)) :=",
                     f"  now.storeItem (a := {A}) call.{n}_given rfl (k := {k}) rfl at_ hi data (by decide)")
        if z not in (4, 8):
            return
        pair, join, split = ("Pair32.pair8", "two_words", "patch_two_w") if z == 4 else ("IsaWitness.Release.Export.SvebM1b.pair16", "WriteGen.two_longs", "patch_two_x")
        self.put(f"/-- `ldp`: two elements at once. -/",
                 f"theorem load_{n}_two (call : Call E s m0) (now : Here s m0 m V) {{p : BitVec 64}} {{i : Nat}} (at_ : p = itemAt s {A} i) (hi : i + 1 < m.{n}.length) :",
                 f"    SpanAt (InAreas (touched s m0)) p {2 * z} {z} ∧ ReadOK s V p {2 * z} ({pair} m.{n}[i] m.{n}[i + 1]) := by",
                 f"  have one := load_{n} call now at_ (Nat.lt_of_succ_lt hi)",
                 f"  have two := load_{n} call now (i := i + 1) (p := p + BitVec.ofNat 64 {z}) (by rw [at_]; exact itemAt_add s {A} i 1) hi",
                 f"  have len := {n}_length now",
                 f"  have span := item_span call.{n}_given (now.mem {there}) (i := i) (k := 2) (by omega)",
                 f"  have grant := (call.{n}_given.read ({use})).1.sub _ _ (items_fit (size := {z}) (i := i) (k := 2) (n := m0.{n}.length) (by omega))",
                 f"  have view := {join} (Versions.wordView.ofReadOK one.2) (Versions.wordView.ofReadOK two.2)",
                 "  subst at_", "  exact ⟨span, grant.readOK view⟩")
        if t.writes:
            self.put(f"/-- `stp`: two elements at once. -/",
                     f"theorem store_{n}_two (call : Call E s m0) (now : Here s m0 m V) {{p : BitVec 64}} {{i : Nat}} (at_ : p = itemAt s {A} i) (hi : i + 1 < m.{n}.length)",
                     f"    {{d : BitVec ({2 * z} * 8)}} {{v w : BitVec {8 * z}}} (data : d = {pair} v w) : SpanAt (InAreas (touched s m0)) p {2 * z} {z} ∧ WriteNormalOK E s p {2 * z} ∧",
                     f"      Here s m0 {{ m with {n} := (m.{n}.set i v).set (i + 1) w }} (patch V p {2 * z} (fun j => d.extractLsb' (8 * j) 8)) := by",
                     f"  have one := store_{n} call now at_ (Nat.lt_of_succ_lt hi) (d := v) rfl",
                     f"  have two := store_{n} call one.2.2 (i := i + 1) (p := p + BitVec.ofNat 64 {z}) (by rw [at_]; exact itemAt_add s {A} i 1) (by simpa using hi) (d := w) rfl",
                     f"  have len := {n}_length now",
                     f"  have span := item_span call.{n}_given (now.mem {there}) (i := i) (k := 2) (by omega)",
                     f"  have grant := (call.{n}_given.write (by decide)).sub _ _ (items_fit (size := {z}) (i := i) (k := 2) (n := m0.{n}.length) (by omega))",
                     f"  rw [{split} V p data]", "  subst at_", "  exact ⟨span, grant.writeNormalOK, two.2.2⟩")

    def guarantee(self):
        """For each struct the function writes, reading back what is written gives the model's value again;
        for an array it only repeats the length, which is a premise (`after`). read_back is a second guard against a
        fault of our own generator -- a read-back `Of` that is not the inverse of the write `Cells`. It is
        not a trick an author can reach: the closed token list guards the `requires` text and the judge
        guards the model in Proof.lean."""
        m = self.m
        if self.kind == "none":
            return
        written = [t for t in self.all if t.writes]
        if not written:
            return
        callv = "model (view s x ys)" + "".join(f" (arg {b} s {r})" for _, b, r in m.numbers)
        rmem = f"({callv}).2" if m.returns else callv
        for z in sorted({self.thing(a).size for t in m.structs if t.writes for a in self.bases(t)}):
            self.put(f"/-- a position below 2 ^ 64 / {z} comes back from its address -/",
                     f"theorem position_back{z} (d0 : BitVec 64) {{n : Nat}} (h : {z} * n < 2 ^ 64) :",
                     f"    (d0 + BitVec.ofNat 64 ({z} * n) - d0).toNat / {z} = n := by",
                     "  rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]; omega")
        arr_idx = {t.name: j for j, t in enumerate(m.arrays)}
        positions = list(m.position.items())
        parts = []
        for t in written:
            rt = f"r.{t.name}"
            if not t.struct:
                parts.append(f"{rt}.length = {self.xs[t.name]}.length")
            elif t.null:
                parts.append(f"({rt}.map {t.name}Cells).map {t.name}Of = {rt}")
            else:
                parts.append(f"{self.cells(t, False, 'Of')} ({self.cells(t, False)} {rt}) = {rt}")
        wprem = "(w : Within model) " if self.within else ""
        has_written_arr = any(t.writes for t in m.arrays)
        vprem = "{V : CertiFFI.Card.Walk.Bytes} " if has_written_arr else ""
        aftprem = "(after : ArraysAfter s V arrays ys (value model s x ys).2.2) " if has_written_arr else ""
        targets = list(dict.fromkeys(a for (s, f), a in positions))
        pr = ["  intro r", "  have call := (begin_ given supply ok apart).2"]
        if self.within:
            pr.append("  have w' := w given supply ok apart")
        for a in [t.name for t in m.arrays if t.writes]:
            j = arr_idx[a]
            pr.append(f"  have len_{a} : r.{a}.length = {self.xs[a]}.length := after{'.2' * j}.1.1")
        for a in targets:
            z = self.thing(a).size
            alen = f"{self.xs[a]}.length" if self.thing(a).writes else f"(view s x ys).{a}.length"
            pr.append(f"  have low_{a} : ({a}Array.place.address s).toNat + {z} * {alen} ≤ 2 ^ 55 := call.{a}_given.low")
        wl = self.within
        for i, (s, f, a) in enumerate(wl):
            path = "w'" if len(wl) == 1 else "w'" + ".2" * i + (".1" if i < len(wl) - 1 else "")
            z = self.thing(a).size
            alen = f"r.{a}.length" if self.thing(a).writes else f"(view s x ys).{a}.length"
            pr.append(f"  have p_{s}_{f} : r.{s}.{name(f)} \u2264 {alen} := {path}")
            pr.append(f"  have e_{s}_{f} := position_back{z} ({a}Start s x) (n := r.{s}.{name(f)}) (by omega)")
        bul = len(parts) > 1
        if bul:
            pr.append("  refine \u27e8" + ", ".join("?_" for _ in parts) + "\u27e9")
        for t in written:
            lead = "  \u00b7 " if bul else "  "
            cont = "    " if bul else "  "
            if not t.struct:
                pr.append(f"{lead}exact len_{t.name}")
            elif t.null:
                pr.append(f"{lead}cases r.{t.name} <;> rfl")
            else:
                es = [f"e_{t.name}_{f}" for (s, f), a in positions if s == t.name]
                pr.append(f"{lead}simp only [{t.name}Of, {t.name}Cells]")
                if es:
                    pr.append(f"{cont}cases h : r.{t.name}")
                    pr += [f"{cont}rw [h] at {e}" for e in es]
                    pr.append(f"{cont}simp_all")
                else:
                    pr.append(f"{cont}cases h : r.{t.name} <;> simp_all")
        within_doc = "It holds if the model keeps every position within its array. " if self.within else ""
        array_doc = ("For an array this only repeats the length, which is a premise here (`after`). "
                     if any(not t.struct for t in written) else "")
        self.put("/-- For each struct that the function writes: the value that the model gives, written to memory and",
                 "read back (`Of` of `Cells`), is the same value again, so no field is lost. " + within_doc + array_doc + "It",
                 "says nothing about what the program does. It is there to find a mistake in the command that wrote this file. -/",
                 f"theorem read_back {{model : {self.model}}} {wprem}{{E : Env}} {{s : State}} {{x : Ins blocks}} {{ys : Rows arrays}} {vprem}",
                 "    (given : All E s blocks x) (supply : Supply E s arrays ys) (ok : allowed s x ys)",
                 "    (apart : ApartAll [] (\u27e8true, below s 0, 0\u27e9 :: (areas s blocks x ++ arrayAreas s arrays ys))) " + aftprem + ":",
                 f"    let r := {rmem}",
                 "    " + " \u2227 ".join(parts) + " := by",
                 *pr)

    def finish(self):
        m = self.m
        on = {"all": self.aft, "some": f"({self.aft}.on m0)", "none": "m0"}[self.kind]
        val = f"reg {m.returns[0]} out.g {m.returns[1]} = {self.val} ∧ " if m.returns else ""
        self.put("", "/-! ## 5. The end -/",
                 "/-- What a proof has to show for each call: a run to a return, with the result and the memory that the model gives. -/",
                 f"def Ends (model : {self.model}) (plan : AccessPlan) (E : Env) (s : State) (m0 : Mem) : Prop :=",
                 "  ∃ (i k : Nat) (u : State) (out : StateSnap), Run E k s u ∧ At E (Layout.pc code.pc listing i) u ∧ Layout.retOK listing i = true ∧ atSnap s out u ∧",
                 f"    Recorded plan E (InAreas (touched s m0)) k s u ∧ out.sp = s.regs.SP_EL0 ∧ Kept 18 s out.g ∧ {val}Here s m0 {on} out.V")
        self.put(f"theorem claim {{model : {self.model}}} (h : ∀ {{plan : AccessPlan}} {{E : Env}} {{s : State}} {{m0 : Mem}}, Layout.Placed plan E code.pc listing code.width → E.Safe →",
                 "    CodeDet E.code → At E (Layout.pc code.pc listing 0) s → Call E s m0 → Ends model plan E s m0) : Claim model := by",
                 "  intro plan E s l good det start _ x given ys supply ok _ _ _ apart",
                 "  obtain ⟨same, call⟩ := begin_ given supply ok apart",
                 "  obtain ⟨i, k, u, out, run1, here, ret, snap, log, sp, kept, " + ("value, " if m.returns else "") + "now⟩ := h l good det start call",
                 *(f"  have p_{a} := {a}_start given" for a in self.starts),
                 "  rw [same] at log",
                 "  refine ofRun l good det run1 here ret snap log kept fun t end_ => ⟨out.g, out.V, ⟨end_.1, end_.2.1, end_.2.2.1.trans sp, trivial, end_.2.2.2.2⟩, kept, " +
                 ("?_, " if m.returns else "trivial, ") + "(fun _ no => nomatch no), by have r := now.rest; rw [same] at r; exact r, ?_, ?_⟩")
        if m.returns:
            self.put(f"  · exact (slice_reg _ {m.returns[1]} _ (by decide)).trans value")
        pat_x, pat_y = tuple_("x", m.structs), tuple_("y", m.arrays)
        blocks, arrays, later = [], [], []
        if self.within:
            later = ["/-- To prove `Within`: for each call, the positions that the model gives. -/",
                     f"theorem within {{model : {self.model}}} (h : ∀ {{E : Env}} {{s : State}} {{m0 : Mem}}, Call E s m0 → let r := {on}; "
                     + " ∧ ".join(f"r.{s}.{name(f)} ≤ r.{a}.length" for s, f, a in self.within) + ") : Within model :=",
                     "  fun given supply ok apart => h (begin_ given supply ok apart).2"]
        for i, t in enumerate(m.structs):
            k = self.at[t.name]
            if t.null or t.writes and self.bases(t):
                blocks.append("?_")
            elif t.writes:
                blocks.append(f"now.block (List.mem_of_getElem? (i := {k}) rfl) (by decide)")
            else:
                blocks.append(".inl rfl")
        for t in m.arrays:
            k = self.at[t.name]
            arrays.append(f"⟨(now.holds _ (List.mem_of_getElem? (i := {k}) rfl)).length, (now.holds _ (List.mem_of_getElem? (i := {k}) rfl)).words⟩" if t.writes else "trivial")
        self.put(f"  · obtain {pat_x} := x", f"    refine {f"⟨{', '.join(blocks)}, trivial⟩" if blocks else 'trivial'}")
        for i, t in enumerate(m.structs):
            k = self.at[t.name]
            if t.writes and self.bases(t):
                term = f"(now.block (List.mem_of_getElem? (i := {k}) rfl) (by decide))"
                bs = self.bases(t)
                for j, a in enumerate(bs):          # from the address that the machine finds to the one that the caller wrote
                    args = " ".join([*(f"({b}Start s _)" for b in bs[:len(bs) - 1 - j]), "z", *(f"({b}Array.place.address s)" for b in bs[len(bs) - j:])])
                    term = f"((congrArg (fun z => WrittenBlock s {t.name}Block out.V ({t.name}Cells {args} _)) p_{bs[len(bs) - 1 - j]}).mpr {term})"
                self.put(f"    · exact {term}")
            if t.null:
                self.put(f"    · change Option (Contents {t.name}Block.parts) at x{i}",
                         f"      cases x{i} with\n      | none => exact maybe_after (x := none) (i := {k}) now rfl rfl (by decide)\n      | some z => exact maybe_after (x := some z) (i := {k}) now rfl rfl (by decide)" if t.writes else
                         f"      cases x{i} with | none => rfl | some _ => exact .inl rfl")
        self.put(f"  · obtain {pat_y} := ys", f"    exact {f"⟨{', '.join(arrays)}, trivial⟩" if arrays else 'trivial'}", *later)
        used = sorted({(r, b) for _, b, r in m.numbers} | {(self.thing(a).reg, 64) for a in self.starts if not self.thing(a).of})
        self.put("/-- The statement looks at the argument registers and at what the caller gives, not at other registers or at memory. -/",
                 f"theorem named (model : {self.model}) {{s t : State}} (h : ∀ r (_ : r < 8), s.regs.gpr[r] = t.regs.gpr[r]) :",
                 "    value model s = value model t ∧ allowed s = allowed t := by",
                 *(f"  have a{r}_{b} : arg {b} s {r} = arg {b} t {r} := by rw [arg_low s {r} (by decide) (by decide), arg_low t {r} (by decide) (by decide), h {r} (by decide)]"
                   for r, b in used),
                 f"  constructor <;> funext x ys <;> simp only [{', '.join(['value', 'allowed', 'view', 'back', *(a + 'Start' for a in self.starts), *(f'a{r}_{b}' for r, b in used)])}]")


def example(opts, source):
    from tools.open_door import memory_example, paths  # noqa: F401  (paths sets the search path)
    from walk_gen.safety import linked
    asked = {}
    for v in opts.value:
        if not (x := re.fullmatch(r"([\w.]+)=(\d+|0x[0-9a-fA-F]+)", v)):
            stop(f"--value {v}: write it like l.cap=5")
        asked[x[1]] = int(x[2], 0)
    writer = Writer(opts.function, read(source), source, opts.rules)
    writer.text()
    fn = linked.load_image(opts.elf, [opts.function], frozenset())[opts.function]
    target = opts.out / "OpenDoor" / opts.function / "Example.lean"
    target.write_text(memory_example.write(writer, fn, asked), encoding="utf-8")
    print(f"wrote {target}\nIt expects your `model` and `theorem result : Claim model` in Proof.lean, in the namespace OpenDoor.{opts.function}.")


def no_vectors(elf, function):
    """The ways and the example call know no vector registers."""
    from tools.open_door import check
    if used := check.uses_vectors(elf.read_bytes(), function):
        stop(f"{function} uses vector registers, first at instruction {used[0]}. With --elf this command can't handle them yet. "
             "Without --elf it writes the statement and the rules for the memory. In Proof.lean write `WorksVector` in place of `Works` "
             "and leave the rest of the printed statement as it is. Then prove the ways and the example by hand, see docs/by-hand/vector-registers.md. "
             "A field with `position` can't be checked together with vector registers yet")


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("--function", required=True)
    parser.add_argument("--memory", required=True, type=pathlib.Path)
    parser.add_argument("--out", required=True, type=pathlib.Path)
    parser.add_argument("--elf", type=pathlib.Path, help="the program: write its ways as theorems about values, too. The file then needs Paths.lean")
    parser.add_argument("--cut", type=int, action="append", default=[], help="the same cuts as for paths")
    parser.add_argument("--example", action="store_true", help="with --elf: write Example.lean, one call that meets every condition, instead")
    parser.add_argument("--value", action="append", default=[], metavar="l.cap=5", help="with --example: a number in this call")
    parser.add_argument("--rules", default=RULES, help=argparse.SUPPRESS)
    opts = parser.parse_args()
    source = opts.memory.read_text(encoding="utf-8")
    if opts.cut and not opts.elf:
        parser.error("--cut needs --elf")
    if opts.elf:
        no_vectors(opts.elf, opts.function)
    if opts.example:
        if not opts.elf:
            parser.error("--example needs --elf")
        example(opts, source)
        return
    ways = None
    if opts.elf:
        from tools.open_door import memory_ways
        ways = memory_ways.maker(opts.elf, opts.function, opts.cut)
    try:
        writer = Writer(opts.function, read(source), source, opts.rules)
        text = writer.text(ways)
    except Exception as e:
        if type(e).__name__ != "Gap":
            raise
        stop(f"the ways through the function: {e}\nWithout --elf the same command writes the claim and the memory rules alone. They need no ways")
    target = opts.out / "OpenDoor" / opts.function / "Memory.lean"
    target.parent.mkdir(parents=True, exist_ok=True)
    target.write_text(text, encoding="utf-8")
    print(f"wrote {target}\nIt holds the statement `Claim` and rules for its proof. The statement itself is not proved yet.\n"
          f"In Proof.lean write the statement in full, because `check` wants to see the code in it (it is `Claim model`):\n"
          f"  theorem result : {writer.statement} := ..." +
          (f"\nand beside it, for the positions that the function writes:\n  theorem position : Within model := within ..." if writer.within else ""))


if __name__ == "__main__":
    main()
