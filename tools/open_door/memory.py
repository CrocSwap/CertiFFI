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

A function that uses its own stack or calls others says so behind the result: `returns U64 @ x0 stack 32 calls other`. `stack 32` are the bytes
that its caller lends it, for its own frame and for the functions that it calls. Each called function needs its own Memory.lean first.

`returns U64 @ x0 stack 32 calls other assumes third`: `third` has no proof. The theorem then says something only if `third` does what its
description and its model say. Its file is written with --assumed and holds no code, for nobody has looked at its instructions.
"""
import argparse
import pathlib
import re
from dataclasses import dataclass, field

from tools.open_door import memory_until


class _Bits(dict):
    def __missing__(self, ty):
        stop(f"unknown type {ty} (expected U8, U16, U32, U64 or I8, I16, I32, I64)")


BITS = _Bits({"U8": 8, "I8": 8, "U16": 16, "I16": 16, "U32": 32, "I32": 32, "U64": 64, "I64": 64})
NAME = r"[A-Za-z][A-Za-z0-9_]*"
CALLEE = r"(?:[A-Za-z]|_[A-Za-z0-9_])[A-Za-z0-9_]*"
TABLE = rf"{NAME}(?: = [\w.$]+)? : [UI](?:8|16|32|64) length \d+"
OWN = {"blocks", "arrays", "inputs", "view", "back", "value", "allowed", "objects", "touched", "model", "result", "works", "claim", "named", "listing", "code", "image",
       "img", "tables", "way", "prove", "arg", "reg", "memory", "number", "below", "areas", "bytes"}      # what Memory.lean and its proof call things themselves
RULES = "CertiFFI.Card.Entry.CallSafety.MemoryValues"
CALLS = "CertiFFI.Card.Entry.CallSafety.MemoryCall"
WITH = "CertiFFI.Card.Entry.CallSafety.NowAssumed"           # a called function is only assumed
TABLES = "CertiFFI.Card.Entry.CallSafety.MemoryConstants"      # the function reads constants of the program file
JUMP = "CertiFFI.Card.Entry.CallSafety.MemoryJump"
TABLE_CALLS = "CertiFFI.Card.Entry.CallSafety.MemoryConstantsCall"  # the function calls another one that reads constants
ROWS = "CertiFFI.Card.Entry.CallSafety.MemoryCallRows"       # a called function gets arrays
AMOUNTS = "CertiFFI.Card.Entry.CallSafety.MemoryAmounts"     # computed array lengths
STACK_ARGS = "CertiFFI.Card.Entry.CallSafety.MemoryStackArgs"  # arguments nine and later
ITEMS = "CertiFFI.Card.Entry.CallSafety.MemoryItems"         # shifted array items
ANYWHERE = "CertiFFI.Card.Entry.CallSafety.Anywhere"
SIGNED_CALLS = "CertiFFI.Card.Entry.CallSafety.MemorySignedCall"
SIGNED_ROWS = "CertiFFI.Card.Entry.CallSafety.MemorySignedRows"
SIGNED_LOCAL = "CertiFFI.Card.Entry.CallSafety.MemorySignedLocal"
SIGNED_JUMP = "CertiFFI.Card.Entry.CallSafety.MemorySignedJump"
SIGNED_ANYWHERE = "CertiFFI.Card.Entry.CallSafety.MemorySignedAnywhere"
KEYWORDS = {"def", "end", "from", "in", "then", "else", "if", "match", "with", "fun", "let", "do", "at", "by", "have", "show", "open", "where",
            "theorem", "structure", "class", "instance", "variable", "section", "namespace", "import", "Type", "Prop", "Sort", "example", "deriving",
            "s", "m", "m0", "E", "V", "p", "i", "k", "data", "now", "call", "given", "out"}
INNER = ("s", "m", "m0", "E", "V", "p", "i", "k", "data", "now", "call", "given", "out")     # those of them that are no words of Lean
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


def after_store(size):
    """What stands in memory after `size` bytes of `d` were stored at `p`. V is what stood there before."""
    return f"(patch V p {size} (fun j => d.extractLsb' (8 * j) 8))"


def why_taken(n):
    """By what a name is taken that no argument of the description has."""
    return (f"the file that this command writes uses it itself, as it does {', '.join(x for x in INNER if x != n)}" if n in INNER else
            "Lean reads it as a word of its own" if n in LEAN or n in KEYWORDS else "the file that this command writes defines it itself")


def name(f):
    """A field as Lean reads it."""
    return f"«{f}»" if f in LEAN else f


def source_in(text):
    """The description in the head of a Memory.lean that `compared` has accepted, as the author wrote it."""
    begin = next(b for b in (BEGIN, ASSUMED.partition("{source}")[0]) if text.startswith(b))
    return text[len(begin):text.index(END)]


def behind_null(m):
    """For the reader of a claim: what it says about each array behind a struct that may be NULL, one sentence or two for each."""
    things, out = {t.name: t for t in (*m.structs, *m.arrays)}, []
    for t in m.arrays:
        chain, at = [], t
        while at.of:
            at = things[at.of[0]]
            if at.null:
                chain.append(at.name)
        if chain:
            none = f"If {chain[0]} is NULL" if len(chain) == 1 else f"If one of {', '.join(reversed(chain))} is NULL"
            out.append(f"{none}, {t.name} has no elements. If {t.of[0]} is there and the address in {t.of[0]}.{t.of[1]} is 0, rely on the statement only for a call in which {t.name} has no elements.")
    return out


def signed_lengths(m):
    """For the reader of a claim: what a length with a sign and what an end pointer means, one sentence for each array that has one."""
    out = []
    for t in m.arrays:
        if t.length[-1] is True:
            number = t.length[2] if t.length[0] == "x" else ".".join(t.length[1:3])
            out.append(f"{number} is a number with a sign here. If it is negative, {t.name} has no elements.")
        if t.length[0] == "end":
            out.append(f"x{t.length[1]} is the address right behind the last element of {t.name}. The statement says nothing about a call where it lies in front of {t.name}, "
                       f"or not a whole number of elements behind its start, or above 2^55 (so an address with a tag in its top byte is not covered). If both addresses are equal, {t.name} has no elements.")
    return out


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


def clean_requires(text, things, numbers=()):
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
    fills = {nm for nm, t in things.items() if getattr(t, "fill", False)}
    args = set(things) - fills
    fields = {n for t in things.values() if t.struct and not getattr(t, "fill", False) for n, _, _ in t.struct.fields}
    num_names = {nm for nm, _, _ in numbers}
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
        if (nm == "m" or nm in things or nm in num_names or nm in fields or nm in _REQ_WORDS or nm in {"isSome", "isNone"} or nm in gen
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
                elif val in fills and (k >= 2 and toks[k - 2][1] == "m" or val not in dot_ok):
                    kind_s = "outStruct" if things[val].struct else "outArray"
                    stop(f"requires: {val!r} at character {pos + 1} is an {kind_s} and has no initial value to require")
                elif val not in dot_ok:
                    stop(f"requires: {val!r} at character {pos + 1} may not follow a dot "
                         f"(only a field, an argument, or one of {', '.join(sorted(_REQ_WORDS))})")
            elif val != "m" and val not in num_names and not any(val in f for f in frames):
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
    counts: dict = field(default_factory=dict)  # repeated fields, including explicit count 1


@dataclass
class Thing:
    name: str
    writes: bool
    struct: Struct = None      # a struct, or
    size: int = 0              # the bytes of an element
    reg: int = None            # its address: in this register, or
    of: tuple = None           # in this field (thing, field)
    null: bool = False
    fill: bool = False
    length: tuple = None       # (factor, thing, field, signed) or (n,) or ("x", register, name, factor, bits, signed)
    positions: list = field(default_factory=list)
    var: bool = False
    var_symbol: str = None
    var_addr: int = None
    var_scalar: bool = False
    incoming: bool = False     # a read block at entry SP


@dataclass
class Indexed:
    table: str
    target: str
    index: str
    count: int
    reg: int


@dataclass
class Memory:
    structs: list
    arrays: list
    numbers: list         # (name, bits, register)
    returns: tuple        # (bits, register) or None
    position: dict        # (thing, field) -> array
    requires: str = None
    stack: int = 0        # the bytes below the stack pointer that the caller lends
    calls: list = field(default_factory=list)       # the functions of the program that it calls
    assumes: list = field(default_factory=list)     # and those of which only something is assumed
    constants: list = field(default_factory=list)   # the tables and texts of the program file that it reads
    signed: bool = False                            # the function (or a callee) signs its return address (WorksSigned)
    anywhere: bool = False                          # the program can be loaded at any address (Claim.Anywhere)
    variables: list = field(default_factory=list)   # the fixed-address program variables that it reads or writes
    indexed: Indexed = None


@dataclass
class Table:
    """A constant of the program file: `count` entries of `size` bytes. `source`: its name in the file, or its address there."""
    name: str
    size: int
    count: int
    source: object
    signed: bool = False
    writes = null = False
    struct = reg = of = None


def read_struct(line):
    m = re.fullmatch(rf"struct ({NAME}) size (\d+) align (\d+) \[(.*)\]", line)
    if not m:
        stop(f"not a struct line: {line}\n  It looks like: struct Log size 32 align 8 [full : U64 @ 0, cap : U32 @ 24]")
    name, size, align, body = m[1], int(m[2]), int(m[3]), m[4]
    if name in TAKEN or name in LEAN or re.fullmatch(r"From\d+", name):
        stop(f"struct {name}: this file uses the name itself. Give the struct another name here; the name does not matter for the claim")
    fields, signed, counts = [], [], {}
    for part in body.split(","):
        if re.search(r" @ -[1-9]\d*\s*$", part):
            stop(f"struct {name}: field offsets cannot be negative. A caller's slot cannot be below entry sp")
        f = re.fullmatch(rf"\s*({NAME}) : ([UI]\d+) @ (\d+)(?: count (\d+))?\s*", part)
        if not f or f[2] not in BITS:
            stop(f"struct {name}: not a field: {part.strip()}. It looks like: cap : U32 @ 24")
        if f[4]:
            counts[f[1]] = int(f[4])
            if not counts[f[1]]:
                stop(f"struct {name}: count for {f[1]} must be positive")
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
        if n + "_count" in (g for g, _, _ in fields) and n in counts:
            stop(f"struct {name}: {n}_count is used for the length of {n}")
        end = o + b * counts.get(n, 1)
    if end > size:
        stop(f"struct {name}: the last field ends at {end}, but the size is {size}")
    if size > 65536:
        stop(f"struct {name}: size {size} is larger than 65536, the limit of the library")
    if align not in (1, 2, 4, 8, 16) or size % align or any(b > align for _, b, _ in fields):
        stop(f"struct {name}: align {align} does not fit the size or a field")
    return Struct(name, size, align, fields, signed, counts)


def indexed_table(m, target, table, index, signs):
    """Place.stored needs a block. Keep every pointer, and follow just the selected one."""
    tab = next((a for a in m.arrays if a.name == table), None)
    if tab and tab.writes:
        stop(f"{table}: an indexed pointer must come from a read-only table. A write could change its target")
    if (not tab or tab.reg is None or tab.size != 8 or len(tab.length) != 1
            or tab.length[0] > 16 or signs[table]):
        stop(f"{table}: use a roArray U64 in a register with a fixed length from 1 to 16")
    reg = next((r for n, b, r in m.numbers if n == index and b == 64 and not signs[n]), None)
    if reg is None or reg == tab.reg:
        stop(f"{index}: use a U64 argument in its own register for the index")
    if (len(m.structs) != 1 or len(m.arrays) != 1 or target.writes or m.position or m.stack or m.calls
            or m.signed or m.anywhere or m.constants or m.variables or target.struct.name in ("Selection", "Slots")):
        stop("an indexed target needs one roStruct and one table, without calls, stack, constants, variables, position, signed or anywhere. Slots and Selection are reserved")
    count = tab.length[0]
    bound = f"{index}.toNat < {count}"
    if m.requires != bound:
        stop(f"{table}[{index}]: give the index a bound. Write requires {bound}")
    m.indexed = Indexed(table, target.name, index, count, reg)
    m.requires += f" ∧ {index}.toNat = Selection.ix.val"
    tab.struct = Struct("Slots", 8 * count, 8, [(f"slot{i}", 8, 8*i) for i in range(count)], [])
    m.arrays.remove(tab)
    m.structs.insert(0, tab)
    target.of = (table, "selected")


def incoming_block(t, structs):
    if t.writes or t.null:
        stop(f"{t.name}: only a roStruct without `or null` may stand at sp")
    if any(u.incoming for u in structs if u is not t):
        stop("put all arguments at sp in one roStruct")
    if t.struct.align != 16:
        stop(f"{t.name}: give the caller's argument area align 16 and round its size up to a multiple of 16")
    for f, _, off in t.struct.fields:
        if off % 8:
            stop(f"{t.name}.{f}: the offset from sp must be a multiple of 8")
    t.incoming = True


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
    indexed = None
    while rest.startswith("("):
        body, _, rest = rest[1:].partition(")")
        rest = rest.strip()
        m = re.fullmatch(rf"({NAME}) : (.*)", body)
        if not m:
            stop(f"not an argument: ({body})")
        name, what = m[1], m[2]
        if name in things or name in [n for n, *_ in numbers]:
            stop(f"the name {name} is taken: another argument has it already. Choose another one")
        if name in KEYWORDS:
            stop(f"the name {name} is taken: {why_taken(name)}. Choose another one; it need not be the name in the C code")
        if s := re.fullmatch(rf"(ro|rw|out)Struct ({NAME}) @ (sp|x[0-7]|{NAME}\.{NAME}|{NAME}\[{NAME}\])( or null)?", what):
            if s[2] not in layouts:
                stop(f"{name}: no struct line for {s[2]}")
            if s[1] == "out" and s[4]:
                stop(f"{name}: `outStruct ... or null` is not supported")
            t = Thing(name, s[1] in ("rw", "out"), struct=layouts[s[2]], null=bool(s[4]), fill=s[1] == "out")
            structs.append(t)
        elif s := re.fullmatch(rf"(ro|rw|out)Array ([UI]\d+) @ (x[0-7]|{NAME}\.{NAME}) length (?:(\d+) \* )?({NAME}\.{NAME}|\d+|{NAME})( or null)?", what):
            if s[6]:
                stop(f"{name}: `{s[1]}Array ... or null` is not supported")
            t = Thing(name, s[1] in ("rw", "out"), size=BITS[s[2]] // 8, fill=s[1] == "out")
            signs[name] = s[2][0] == "I"
            t.length = (int(s[4] or 1), s[5])
            arrays.append(t)
        elif " until " in what:
            s = memory_until.argument(what, name, NAME, stop)
            t = Thing(name, False, size=BITS[s[2]] // 8, length=("until", s[4]))
            signs[name] = False
            arrays.append(t)
        elif s := re.fullmatch(r"(ro|rw|out)Array ([UI]\d+) @ (x[0-7]) endAt x([0-7])", what):
            if s[1] == "out":
                stop(f"{name}: an outArray with `endAt` is not supported yet. Give its length in a register")
            t = Thing(name, s[1] == "rw", size=BITS[s[2]] // 8)
            t.length = ("end", int(s[4]))
            arrays.append(t)
        elif re.search(r" endAt ", what):
            stop(f"{name}: `endAt` goes only with an array whose address stands in a register, and only with a register: (d : roArray U64 @ x0 endAt x1)")
        elif s := re.fullmatch(r"([UI]\d+) @ x([0-7])", what):
            numbers.append((name, BITS[s[1]], int(s[2])))
            signs[name] = s[1][0] == "I"
            continue
        else:
            stop(f"not an argument: ({body})\n  It looks like: (l : rwStruct Log @ x0), (c : roStruct Count @ l.full or null), (d : rwArray U64 @ l.buf length l.cap), (v : U64 @ x1)"
                 + ("\n  If the length is something else, such as a start plus a count, the joint claim may fit: see `.given` in docs/by-hand/joint-claim.md." if re.match(r"r[ow]Array .* length ", what) else ""))
        place = s[3]
        if "[" in place:
            if indexed:
                stop("only one indexed target is supported")
            indexed = (t, *place[:-1].split("["))
        elif place == "sp":
            incoming_block(t, structs)
        elif "." in place:
            t.of = tuple(place.split("."))
            find(things, t.of, 8, f"{name}: its address")
        else:
            t.reg = int(place[1:])
        things[name] = t
    for t in arrays:
        if t.length[0] == "end":
            continue
        if t.length[0] == "until":
            memory_until.resolve(t, numbers, signs, stop)
            continue
        factor, what = t.length
        if what.isdigit():
            t.length = (factor * int(what),)
        elif "." in what:
            s_name, f_name = what.split(".")
            find(things, (s_name, f_name), None, f"{t.name}: its length")
            t.length = (factor, s_name, f_name, f_name in things[s_name].struct.signed)
        else:
            found = [(b, r) for n, b, r in numbers if n == what]
            if not found:
                stop(f"{t.name}: no number {what} for its length")
            bits, reg = found[0]
            if bits not in (32, 64):
                stop(f"{t.name}: a length in a register must be 32 or 64 bits (U32, I32, U64 or I64), not {bits} bits")
            t.length = ("x", reg, what, factor, bits, signs[what])
        if t.fill:
            if t.of and things[t.of[0]].null:
                stop(f"{t.name}: an outArray behind {t.of[0]}, which may be NULL, is not supported yet")
            if t.length[0] == "x" and (t.length[3] != 1 or t.length[4] != 64 or t.length[5]):
                stop(f"{t.name}: an outArray with a C int or scaled register length ({t.length[2]}) is not supported yet; its length in a register must be a U64 without a factor")
            if len(t.length) == 4 and (t.length[0] != 1 or t.length[3]):
                stop(f"{t.name}: an outArray with a signed or scaled length ({t.length[1]}.{t.length[2]}) is not supported yet")
        if t.of and things[t.of[0]].null:
            if not (len(t.length) == 4 and t.length[1] == t.of[0]):
                stop(f"{t.name}: an array behind {t.of[0]}, which may be NULL, must take its length from a field of {t.of[0]} (not fixed, not in a register, and not in another struct)")
        elif len(t.length) == 4 and things[t.length[1]].null:
            stop(f"{t.name}: a length in {t.length[1]}, which may be NULL, is allowed only for an array behind {t.length[1]}")
    for t in structs:
        if t.of and things[t.of[0]].null and not t.null:
            stop(f"{t.name}: a struct behind {t.of[0]}, which may be NULL. Then there may be no {t.name} either: write `or null` for it, too")
    m = re.fullmatch(rf"returns (?:void|([UI]\d+) @ x([0-7]))((?: position {NAME}\.{NAME} in {NAME})*)(?: stack (\d+)(?: calls ({CALLEE}(?:, {CALLEE})*))?(?: assumes ({NAME}(?:, {NAME})*))?)?(?: constants ({TABLE}(?:, {TABLE})*))?(?: variables (?!requires\b)(.+?))?( signed)?( anywhere)?(?: requires (.+))?", rest)
    if not m:
        stop(f"after the arguments: {rest}\n  It looks like: returns U32 @ x0 position l.next in d\n"
             "  or, for a function with calls: returns U32 @ x0 stack 32 calls other, second\n"
             "  or, if they have no proof: returns U32 @ x0 stack 32 assumes other, second\n"
             "  or, for a table of the program file: returns U32 @ x0 constants price : U16 length 4\n"
             "  or, for variables of the program: returns U64 @ x0 variables rw count : U64, ro limit : I32")
    memory_until.combinations(arrays, structs, indexed, m, stop)
    position = {}
    for f, a in re.findall(rf"position ({NAME}\.{NAME}) in ({NAME})", m[3]):
        f = tuple(f.split("."))
        find(things, f, 8, "position")
        if a not in [t.name for t in arrays]:
            stop(f"position {'.'.join(f)}: {a} is no array")
        if things[f[0]].null or f in position or f in [t.of for t in things.values()]:
            stop(f"position {'.'.join(f)}: not for a field of a struct that may be NULL, not twice, and not for a field that is the address of something")
        if things[a].of and things[things[a].of[0]].null:
            stop(f"position {'.'.join(f)}: {a} stands behind {things[a].of[0]}, which may be NULL. That is not supported yet")
        position[f] = a
    held = [t.reg for t in things.values() if t.reg is not None]
    if len(set(held)) != len(held) or len({r for *_, r in numbers}) != len(numbers):
        stop("two arguments have one register")
    ends = [(t.length[1], t.name) for t in arrays if t.length[0] == "end"]
    for r, n in ends:
        if r in held or r in [q for *_, q in numbers]:
            stop(f"{n}: x{r} holds the address behind its last element. It cannot be another argument, too")
        if [q for q, _ in ends].count(r) > 1:
            stop(f"two arrays end at x{r}. They would have to lie apart, so all but one would be empty. Give the others a length of their own")
    for n, b, r in numbers:
        if r in held and b != 64:
            stop(f"{n}: x{r} holds an address. As a number for the model it is a U64")
    # Small mistakes that would make the claim empty, or that Lean would only find much later (ct2, 26 December).
    places = [t.of for t in things.values() if t.of]
    if two := [f for f in places if places.count(f) > 1]:
        stop(f"{'.'.join(two[0])} is the address of two things. They would have to lie apart, so the claim would say nothing about any call")
    for t in arrays:
        if (len(t.length) == 1 and t.length[0] == 0) or (t.length[0] == "x" and t.length[3] == 0) or (len(t.length) == 4 and t.length[0] == 0):
            stop(f"{t.name}: a length of 0 elements. The array would have no element")
        if (t.length[0] == "x" and t.length[3] > 65536) or (len(t.length) == 4 and t.length[0] > 65536):
            stop(f"{t.name}: a factor above 65536 is not allowed")
        if len(t.length) == 4 and (t.length[1:3] in places or t.length[1:3] in position):
            stop(f"{t.name}: its length {'.'.join(t.length[1:3])} is an address")
        if t.length[0] == "until" and t.length[2] in held:
            stop(f"{t.name}: its limit {t.length[1]} is in x{t.length[2]}, which holds an address")
        if t.length[0] == "x" and t.length[1] in held:
            stop(f"{t.name}: its length {t.length[2]} is in x{t.length[1]}, which holds an address")
    stack, calls, assumes = int(m[4] or 0), m[5].split(", ") if m[5] else [], m[6].split(", ") if m[6] else []
    if m[4] and ((not stack and not calls) or stack % 16 or stack > 1 << 20):
        stop(f"stack {stack}: the number must be a multiple of 16, from 16 to {1 << 20}")
    if len(set(calls)) != len(calls):
        stop("calls: one name twice")
    if len(set(assumes)) != len(assumes):
        stop("assumes: one name twice")
    if both := [c for c in assumes if c in calls]:
        stop(f"{both[0]} stands behind `calls` and behind `assumes`. With a proof of its own it is `calls`, without one `assumes`")
    if (stack or calls) and position:
        stop("a field with `position` in a function with `stack` is not supported yet")
    signed, anywhere = bool(m[9]), bool(m[10])
    constants = tables(m[7], {*things, *(n for n, *_ in numbers), *layouts, *calls, *assumes}) if m[7] else []
    variables_ = []
    if m[8]:
        from tools.open_door import memory_variables
        variables_ = memory_variables.parse_variables(m[8], layouts, {*things, *(n for n, *_ in numbers), *layouts, *calls, *assumes, *(t.name for t in constants)})
    if variables_ and calls:
        stop("`variables` together with `calls` is not supported yet")
    if variables_ and assumes:
        stop("`variables` together with `assumes` is not supported yet")
    if variables_ and position:
        stop("`variables` together with `position` is not supported yet")
    if variables_ and any(t.length[0] == "end" for t in arrays):
        stop("`variables` together with `endAt` is not supported yet")
    all_things = {**things, **{t.name: t for t in variables_}} if variables_ else things
    requires = clean_requires(m[11], all_things, numbers) if m[11] else None
    if constants and anywhere:
        for feature, present in (("signed", signed), ("calls", calls), ("assumes", assumes),
                                 ("position", position), ("variables", variables_)):
            if present:
                stop(f"`constants` with `anywhere` does not support `{feature}`")
        if any(t.name == "base" for t in constants):
            stop("constants: the name base is taken: with `anywhere` it is the load address. Choose another one, and say behind = what the program file calls it: constants other = base : ...")
    if constants and (assumes or position):
        stop("`constants` together with `assumes` or `position` is not supported yet")
    if any(t.fill for t in structs) and assumes:
        stop("an outStruct together with `assumes` is not supported yet")
    if any(t.fill for t in arrays) and assumes:
        stop("an outArray together with `assumes` is not supported yet")
    if calls and assumes:
        stop("`calls` and `assumes` in one function are not supported together yet")
    if variables_ and (signed or anywhere):
        stop(f"`variables` together with `{'signed' if signed else 'anywhere'}` is not supported yet")
    if (signed and (assumes or constants)) or (anywhere and assumes):
        stop(f"`{'signed' if signed else 'anywhere'}` together with `assumes` or `constants` is not supported yet")
    if (signed or anywhere) and (written := [f"{s}.{f}" for s, f in position if things[s].writes]):
        stop(f"`{'signed' if signed else 'anywhere'}` together with `position` for a field that the function may write ({', '.join(written)}) is not supported yet: "
             "`check` refuses it")
    if signed and any(t.fill for t in structs):
        stop("an outStruct together with `signed` is not supported yet")
    if signed and any(t.fill for t in arrays):
        stop("an outArray together with `signed` is not supported yet")
    if signed and any(t.null for t in structs):
        stop("a struct that may be NULL (`or null`) together with `signed` is not supported yet")
    if not things and not constants and not variables_ and (assumes or not numbers and not m[1]):
        stop("no struct and no array")
    if len(structs) > 8:
        stop(f"{len(structs)} structs: the library supports at most 8")
    if any(t.struct and t.struct.counts for t in [*structs, *variables_]):
        if calls or assumes or position or stack or variables_ or indexed or any(t.fill or t.null for t in things.values()) or any(t.incoming for t in structs):
            stop("an array inside a struct with calls, stack, position, output areas, nullable arguments, variables, arguments at sp or a pointer from a table is not supported yet")
    result = Memory(structs, arrays, numbers, (BITS[m[1]], int(m[2])) if m[1] else None, position, requires, stack, calls, assumes, constants, signed, anywhere, variables_)
    if indexed:
        indexed_table(result, *indexed, signs)
    if any(t.incoming for t in structs) and (calls or assumes):
        stop("arguments at sp together with `calls` or `assumes` are not supported yet")
    if signed and needs_amounts(result):
        stop("a C int or scaled array length together with `signed` is not supported yet")
    return result


def tables(text, taken):
    """The constants of the program file that the description names."""
    out = []
    for one in re.findall(TABLE, text):
        n, source, sign, size, count = re.fullmatch(rf"({NAME})(?: = ([\w.$]+))? : ([UI])(8|16|32|64) length (\d+)", one).groups()
        if n in taken or n in KEYWORDS or n in OWN:
            stop(f"constants: the name {n} is taken: {'an argument has it already' if n in taken else why_taken(n)}. Choose another one, and say behind = what the program file calls it: constants other = {n} : ...")
        if n in [t.name for t in out]:
            stop(f"constants: {n} stands there twice")
        if not int(count):
            stop(f"constants: {n} has no entry")
        source = source or n
        out.append(Table(n, int(size) // 8, int(count), int(source, 0) if re.fullmatch(r"0x[0-9a-fA-F]+", source) else source, sign == "I"))
    return out


def find(things, place, size, what):
    t = things.get(place[0])
    if t is None or t.struct is None:
        stop(f"{what}: {place[0]} is no struct named before")
    if t.fill:
        stop(f"{what}: {place[0]} is an outStruct and has no initial value to read")
    f = [f for f in t.struct.fields if f[0] == place[1]]
    if place[1] in t.struct.counts:
        stop(f"{what}: {'.'.join(place)} is an array, not a single number")
    if not f or (size and f[0][1] != size):
        stop(f"{what}: struct {t.struct.name} has no field {place[1]}" + (f" of {size} bytes" if size else ""))
    if not t.struct:
        stop(what)
    return f[0]


HEAD = """/- Written by tools/open_door/memory.py from this description. Do not edit.
{source}
`Mem` is this memory in values. `Claim` is the statement for a model: the library's `Works`. The rest are theorems for its proof.
They say nothing about the program. -/
module
public import OpenDoor.{name}
public import {rules}{more}

@[expose] public noncomputable section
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


# For a function without a proof. No code and no claim: only the words in which something is assumed.
ASSUMED = """/- Written by tools/open_door/memory.py --assumed from this description. Do not edit.
{source}
`Mem` is this memory in values. NOTHING IS PROVED about this function, and nobody has looked at its instructions: another theorem assumes what
its description and a model say. -/
module
public import {rules}

""" + HEAD.split("\n\n", 1)[1]


BEGIN, END, THEN = HEAD.split("{source}")[0], "\n`Mem` is this memory in values.", "/-! ## 3."


def written_bytes(text):
    """{name: (address, bytes)}: the constants as Memory.lean holds them."""
    return {n: (int(at, 16), tuple(int(x) for x in raw.split(", ") if x))
            for n, at, raw in re.findall(r"^def (\w+)_ : Constant := ⟨(0x[0-9a-f]+), \[([\d, ]*)\]⟩$", text, re.M)}


def named_constants(text):
    """For `check`, of a file that `compared` has accepted: (name, source, address, bytes) of each constant, in the order of the description.
    `source` is what the description says about the place: the name in the program file, or the address. `compared` does not look at it."""
    found = written_bytes(text.split(THEN)[0])
    return [(t.name, t.source, *found[t.name]) for t in read(text[len(BEGIN):text.index(END)]).constants]


def assumes_of(text):
    """The names behind `assumes` in the description at the head of a Memory.lean, in their order. [] if there are none, or if this is no such file."""
    return list(read(text[len(BEGIN):text.index(END)]).assumes) if text.startswith(BEGIN) and END in text else []


def req_numbers(m):
    """Scalar arguments named directly (not after a dot) in `m.requires`."""
    if not m.requires:
        return []
    return [(nm, b, r) for nm, b, r in m.numbers if re.search(rf"(?<!\.)\b{re.escape(nm)}\b", m.requires)]


def needs_amounts(m):
    """Whether this description uses a `.computed` length that relies on MemoryAmounts."""
    for t in m.arrays:
        if t.length[0] == "x":
            _, _, _, k, b, signed = t.length
            if k != 1 or b != 64 or signed:
                return True
        elif len(t.length) == 4 and t.length[3]:
            return True
    return False


def alone(name, writer):
    """What stands in front of section 3, as a file of its own. Of the files of this check it imports only the listing and, for functions that this one calls,
    their own files of this kind. No file that an author can write is among them."""
    return writer.text().split(THEN)[0] + f"end OpenDoor.{name}\nend\n"


def stand_in(name, writer):
    """In the place of Model.lean of an assumed function: only the type of its model. No file of the author, and no proof of `check` ever uses it."""
    return f"module\npublic import OpenDoor.{name}.Memory\n@[expose] public section\nnamespace OpenDoor.{name}\naxiom model : {writer.model}\nend OpenDoor.{name}\n"


def compared(name, text, assumes=None):
    """For `check`. Is this Memory.lean what `memory` writes for the description in its head? What the claim says stands in front of section 3;
    behind it are theorems, which the kernel checks. Returns the lines of the description without comments, and the file that `check` compiles alone for it.
    `assumes`: what `memory_ways.assumed_calls` found of the functions behind `assumes`; or "assumed" for the file of such a function, which has no more than the claim's words."""
    if assumes == "assumed":
        begin, _, rest = ASSUMED.partition("{source}")
        if not text.startswith(begin) or END not in text:
            stop("Memory.lean does not begin with the description of an assumed function. The command `memory --assumed` writes this file")
        source = text[len(begin):text.index(END)]
        m = read(source)
        assumable(name, m)
        if text != (fresh := Writer(name, m, source, RULES, assumed=True).text()):
            stop("Memory.lean is not what `memory --assumed` writes for the description in its head. Do not edit it: change the description and run `memory --assumed` again")
        lines = [re.sub(r"\s+", " ", x.split("--")[0]).strip() for x in source.splitlines()]
        return [x for x in lines if x], fresh
    if not text.startswith(BEGIN) or END not in text:
        stop("Memory.lean does not begin with a description. The command `memory` writes this file")
    source = text[len(BEGIN):text.index(END)]
    rules = re.search(r"^public import (CertiFFI\.\S+)$", text, re.M)
    m = read(source)
    def make_ways(rows=False, jumps=False, amounts=False, items=False, local=False):
        def w(writer):
            writer.uses_items = items
            return ""
        w.rows, w.jumps, w.amounts, w.locals = rows, jumps, amounts, local
        w.masks = m.anywhere and m.constants and " &&& " in text.partition(THEN)[2]
        return w

    def writer(vector=False):
        new = Writer(name, read(source), source, RULES)
        new.vector = vector
        new.assumes = assumes or {}
        # The bytes of a constant are taken as the file says them. `check` compares them with the program file in the statement,
        # and what the description says about their place in `same_constants`.
        new.bytes = written_bytes(text)
        if new.m.variables:
            from tools.open_door import memory_variables
            new.var_places = memory_variables.written_vars(text)
        return new

    choices = [None, make_ways(), make_ways(rows=True)]
    m = read(source)
    if m.calls:
        choices += [make_ways(jumps=True), make_ways(jumps=True, amounts=True), make_ways(rows=True, amounts=True)]
    if m.calls or m.assumes:
        choices += [make_ways(amounts=True)]            # a called function has a computed length
    if m.signed and m.calls:        # it hands a struct or an array on its own stack to a called function
        choices += [make_ways(rows=w.rows, amounts=w.amounts, local=True) for w in choices if w is not None and not w.jumps]
    if m.arrays or (m.variables and any(not t.struct and not t.var_scalar for t in m.variables)):
        choices += [make_ways(rows=w.rows, jumps=w.jumps, amounts=w.amounts, items=True, local=w.locals) for w in choices if w is not None]
    from tools.open_door import memory_vectors
    choices = [(ways, False) for ways in choices]
    if not memory_vectors.unsupported(m):
        choices += [(ways, True) for ways, _ in choices if ways is not None]
    for ways, vector in choices:
        if rules is None or rules[1] != RULES:
            break
        fresh = writer(vector).text(ways)
        if text.split(THEN)[0] == fresh.split(THEN)[0] and THEN in text:
            lines = [re.sub(r"\s+", " ", x.split("--")[0]).strip() for x in source.splitlines()]
            return [x for x in lines if x], alone(name, writer(vector))
    stop("Memory.lean is not what `memory` writes for the description in its head. Do not edit it: change the description and run `memory` again")


HIGH = """/-- UMULH: the upper 64 bits of the product. -/
def high64 (x y : BitVec 64) : BitVec 64 := ArmFull.Functions.integer_subrange ((BitVec.toNat x : Int) * (BitVec.toNat y : Int)) 127 64
"""


PRODUCTS = """/-! What MSUB, UMADDL, SMADDL and the 32-bit MADD compute, without the words of the machine model. As in DivideValue.lean of the library. -/
namespace Products
theorem low (n : Nat) : ArmFull.Functions.integer_subrange (n : Int) 63 0 = BitVec.ofNat 64 n := by
  apply BitVec.eq_of_toNat_eq
  change (BitVec.extractLsb' 0 64 (BitVec.ofInt 65 (n : Int))).toNat = (BitVec.ofNat 64 n).toNat
  rw [BitVec.ofInt_natCast, BitVec.extractLsb'_toNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
  omega
theorem lowInt (n : Int) : ArmFull.Functions.integer_subrange n 63 0 = BitVec.ofInt 64 n := by
  apply BitVec.eq_of_toNat_eq
  change (BitVec.extractLsb' 0 64 (BitVec.ofInt 65 n)).toNat = (BitVec.ofInt 64 n).toNat
  rw [BitVec.extractLsb'_toNat, BitVec.toNat_ofInt, BitVec.toNat_ofInt, Nat.shiftRight_eq_div_pow]
  omega
theorem lowInt32 (n : Int) : ArmFull.Functions.integer_subrange n 31 0 = BitVec.ofInt 32 n := by
  apply BitVec.eq_of_toNat_eq
  change (BitVec.extractLsb' 0 32 (BitVec.ofInt 33 n)).toNat = (BitVec.ofInt 32 n).toNat
  rw [BitVec.extractLsb'_toNat, BitVec.toNat_ofInt, BitVec.toNat_ofInt, Nat.shiftRight_eq_div_pow]
  omega
theorem umaddl {v : Nat} (a : BitVec 64) (x m : BitVec v) :
    ArmFull.Functions.integer_subrange ((a.toNat : Int) + (x.toNat : Int) * (m.toNat : Int)) 63 0 =
      a + x.setWidth 64 * m.setWidth 64 := by
  rw [← Int.natCast_mul, ← Int.natCast_add, low]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ofNat, BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_setWidth, Nat.add_mod_mod, Nat.mod_mul_mod, Nat.mul_mod_mod]
theorem smaddl (a : BitVec 64) (x m : BitVec 32) :
    ArmFull.Functions.integer_subrange (a.toInt + x.toInt * m.toInt) 63 0 =
      a + x.signExtend 64 * m.signExtend 64 := by
  rw [lowInt, BitVec.ofInt_add, BitVec.ofInt_mul, BitVec.ofInt_toInt]; rfl
theorem msub64 (a x m : BitVec 64) :
    ArmFull.Functions.integer_subrange ((a.toNat : Int) - (x.toNat : Int) * (m.toNat : Int)) 63 0 = a - x * m := by
  rw [lowInt, Int.sub_eq_add_neg, BitVec.ofInt_add, BitVec.ofInt_neg, BitVec.ofInt_mul]
  simp only [BitVec.ofInt_natCast, BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.sub_eq_add_neg]
  rfl
theorem msub32 (a x m : BitVec 32) :
    BitVec.setWidth 64 (ArmFull.Functions.integer_subrange ((a.toNat : Int) - (x.toNat : Int) * (m.toNat : Int)) 31 0) =
      BitVec.setWidth 64 (a - x * m) := by
  refine congrArg (BitVec.setWidth 64 : BitVec 32 → BitVec 64) ?_
  rw [lowInt32, Int.sub_eq_add_neg, BitVec.ofInt_add, BitVec.ofInt_neg, BitVec.ofInt_mul]
  simp only [BitVec.ofInt_natCast, BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.sub_eq_add_neg]
theorem madd32 (a x m : BitVec 32) :
    BitVec.setWidth 64 (ArmFull.Functions.integer_subrange ((a.toNat : Int) + (x.toNat : Int) * (m.toNat : Int)) 31 0) =
      BitVec.setWidth 64 (a + x * m) := by
  refine congrArg (BitVec.setWidth 64 : BitVec 32 → BitVec 64) ?_
  rw [lowInt32, BitVec.ofInt_add, BitVec.ofInt_mul]
  simp only [BitVec.ofInt_natCast, BitVec.ofNat_toNat, BitVec.setWidth_eq]
end Products
"""


def high_products(text):
    """The upper half of a product as `high64 x y`. The type of `integer_subrange .. 127 64` is a computed width, and Lean finds no + or - for it."""
    def operand(i):         # `(BitVec.toNat x : Int)` at i: x, and where it ends
        k, depth = i, 0
        while True:
            depth += {"(": 1, ")": -1}.get(text[k], 0)
            k += 1
            if not depth:
                break
        inner = text[i:k]
        if not (inner.startswith("(BitVec.toNat ") and inner.endswith(" : Int)")):
            return None, k
        return high_products(inner[len("(BitVec.toNat "):-len(" : Int)")]), k
    start, out, done = "ArmFull.Functions.integer_subrange (", [], 0
    while (i := text.find(start + "(BitVec.toNat ", done)) >= 0:
        x, k = operand(i + len(start))
        y, end = operand(k + 3) if text.startswith(" * (", k) else (None, k)
        if x is None or y is None or not text.startswith(") 127 64", end):
            out.append(text[done:i + len(start)])
            done = i + len(start)
            continue
        done, before = end + len(") 127 64"), text[done:i]
        bare = before.endswith("(") and text.startswith(")", done)      # it stands in brackets already
        out.append(before + (f"high64 ({x}) ({y})" if bare else f"(high64 ({x}) ({y}))"))
    return "".join(out) + text[done:]


class Writer:
    def __init__(self, name, m, source, rules, assumed=False):
        self.name, self.m, self.source, self.rules, self.assumed = name, m, source, rules, assumed
        self.vector = False     # the statement is `WorksVector`: the function uses vector registers itself
        self.assumes = {}       # {name: (address, addresses of the calls, its Writer)}, from the program file
        self.bytes = {}         # {name: (address, bytes)} of the constants, from the program file
        self.var_places = {}    # {name: (symbol, address, size, written)} of the variables, from the program file
        self.all = m.structs + m.arrays + m.variables
        self.at = {t.name: i + 1 for i, t in enumerate(self.all)}
        self.fills = [t for t in self.all if t.fill]
        self.prefix_arrays = {t.name for t in m.arrays if t.fill and (len(t.length) != 1 or t.length[0] > 16)}
        self.lent = f"⟨true, below s {m.stack}, {m.stack}⟩"
        self.out = []
        self.fill_loads = set()

    def is_prefix(self, t):
        return not t.struct and t.fill and t.name in self.prefix_arrays

    def is_fill_array(self, t):
        return not t.struct and t.fill and t.name not in self.prefix_arrays

    def fill_var_name(self, t):
        return f"ys_{t.name}" if self.is_prefix(t) else f"ws_{t.name}"

    def fill_type(self, t):
        if t.struct:
            return "List WrittenField"
        if self.is_prefix(t):
            return f"List (BitVec {8 * t.size})"
        return f"List (Nat × BitVec ({t.size} * 8))"

    def fill_params(self):
        return " ".join(f"({self.fill_var_name(t)} : {self.fill_type(t)})" for t in self.fills)

    def fill_implicit(self):
        return " ".join(f"{{{self.fill_var_name(t)} : {self.fill_type(t)}}}" for t in self.fills)

    def fill_names(self, overrides=None):
        ov = overrides or {}
        return " ".join(ov.get(t.name, self.fill_var_name(t)) for t in self.fills)

    def here(self, mem="m", v="V", overrides=None):
        if not self.fills:
            return f"Here s m0 {mem} {v}"
        return f"FillHere s m0 {mem} {self.fill_names(overrides)} {v}"

    def put(self, *lines):
        self.out += lines

    # --- small pieces of Lean text
    def lean(self, t):
        return f"{t.name}Block" if t.struct else f"{t.name}Array"

    def base(self, t):
        return f"{self.lean(t)}.base s" if t.struct else f"itemAt s {self.lean(t)} 0"

    def place(self, t):
        if self.m.indexed and t.name == self.m.indexed.target:
            return f".stored (.reg {self.root(t)}) (8 * Selection.ix.val)"
        if t.incoming:
            return ".belowSP 0"
        return f".reg {t.reg}" if t.reg is not None else f".stored (.reg {self.root(t)}) {self.offset(t)}" if self.flat(t) else \
            f".stored ({self.place(self.thing(t.of[0]))}) {self.offset(t)}"

    def thing(self, n):
        return next(t for t in (self.all if n[-1] != "'" else self.m.constants) if t.name == n.rstrip("'"))

    def areas_of(self, x="x", ys="ys"):
        return (f"areas s blocks {x} ++ arrayAreas s arrays {ys}"
                + (" ++ constantAreas 0 tables" if self.m.constants else "")
                + (" ++ variableAreas 0 vars" if self.m.variables else ""))

    def flat(self, t):
        return t.of and self.thing(t.of[0]).reg is not None

    def root(self, t):
        return self.thing(t.of[0]).reg

    def offset(self, t):
        return next(o for n, _, o in self.thing(t.of[0]).struct.fields if n == t.of[1])

    def valtype(self, t):
        """The Lean type of what a thing holds."""
        if getattr(t, "var_scalar", False):
            return f"BitVec {8 * t.size}"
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
        if self.assumed:
            self.put(ASSUMED.format(source=self.source.strip().replace("-/", "- /"), name=self.name, rules=self.rules))
            self.values()
            self.claim()
            self.put(f"end OpenDoor.{self.name}", "end", "")
            return "\n".join(self.out)
        self.jumps = bool(getattr(ways, "jumps", False))
        self.uses_items = False
        mv = None
        if m.variables:
            from tools.open_door import memory_variables as mv
        self.values()
        mv.emit_claim(self) if mv else self.claim()
        if ways and hasattr(ways, "prepare"):
            ways.prepare(self)
        self.part_rules = {}
        ways_out = ways(self) if ways else None
        rules_start = len(self.out)
        mv.emit_objects(self) if mv else self.objects()
        mv.emit_call(self) if mv else self.call()
        for t in self.all:
            mv.emit_var_steps(self, t) if t.var else self.struct_steps(t) if t.struct else self.array_steps(t)
        if m.indexed:
            self.selected_load(m.indexed)
        for i, t in enumerate(m.constants):
            self.table_steps(i, t)
        for rule in self.part_rules.values():
            self.put("", rule)
        self.finish_fill()
        mv.emit_finish(self) if mv else self.finish()
        mv.emit_guarantee(self) if mv else self.guarantee()
        if ways_out is not None:
            ways_out = high_products(ways_out)
            self.put(*([HIGH.rstrip()] if "(high64 " in ways_out else []), *([PRODUCTS.rstrip()] if "Products." in ways_out else []), ways_out)
        more = [f"OpenDoor.{self.name}.Paths", "CertiFFI.Card.Entry.CallSafety.TransferOps"] if ways else []
        if ways and any(t.incoming for t in m.structs):
            more.append(STACK_ARGS)
        more += [ANYWHERE] if m.signed or m.anywhere else []
        more += [f"CertiFFI.Card.Entry.CallSafety.{x}" for x in ("WorksVector", "SimdLift", "SimdReturn")] if self.vector else []
        more += ([WITH] if m.assumes else [JUMP if self.jumps else ROWS if getattr(ways, 'rows', False) and not m.constants else CALLS] if m.stack or self.jumps else [])
        more += [SIGNED_JUMP if self.jumps else SIGNED_ROWS if getattr(ways, 'rows', False) else SIGNED_CALLS] if ways and m.calls and m.signed else []
        more += [SIGNED_LOCAL] if ways and m.signed and getattr(ways, 'locals', False) else []
        more += [SIGNED_ANYWHERE] if ways and m.calls and m.anywhere else []
        more += [TABLES] if m.constants else []
        if m.constants and m.anywhere:
            more.append("CertiFFI.Card.Entry.CallSafety.AnywhereConstants")
            if ways and (" &&& " in ways_out or getattr(ways, "masks", False)):
                more.append("CertiFFI.Card.Entry.CallSafety.MemoryMasks")
            # Only the proof rules depend on the runtime location of the tables.
            # Keep the model, preconditions and the entire claim above them untouched.
            self.out[rules_start:] = [self.at_base(line) for line in self.out[rules_start:]]
        more += [TABLE_CALLS] if (m.constants and m.calls) else []
        more += [mv.VARS] if mv else []
        more += [AMOUNTS] if needs_amounts(m) or getattr(ways, "amounts", False) else []
        more += [f"OpenDoor.{c}.Memory" for c in m.calls] + [f"OpenDoor.{c}.Model" for c in m.assumes]
        more += [ITEMS] if self.uses_items else []
        head = [HEAD.format(source=self.source.strip().replace("-/", "- /"), name=self.name, rules=self.rules, more="".join(f"\npublic import {x}" for x in more))]
        if self.vector:
            head = [head[0].replace("the library's `Works`.", "the library's `WorksVector`, because the function uses vector registers.")]
        if m.assumes:
            head += ["open CertiFFI.Card.Entry.CallSafety.Claim", ""]
        self.out[:0] = head    # last, because only `ways` knows which call rules the text needs
        self.put(f"end OpenDoor.{self.name}", "end", "")
        return "\n".join(self.out)

    def values(self):
        m = self.m
        self.put("/-! ## 1. The memory in values -/")
        if m.indexed:
            self.put("class Selection where", f"  ix : Fin {m.indexed.count}", "variable [sel : Selection]")
        done = set()
        if any(t.struct.counts for t in m.structs):
            from . import memory_inner
            self.put(memory_inner.HELPERS, "")
        for t in self.all:
            if not t.struct:
                continue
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
                if f in t.struct.counts:
                    count = t.struct.counts[f]
                    self.put(f"  /-- {count} elements of {b} bytes at {o} -/", f"  {name(f)} : List (BitVec {8*b})",
                             f"  {f}_count : {name(f)}.length = {count}")
                    continue
                self.put(f"  /-- {note} -/", f"  {name(f)} : " + ("Nat" if a else f"BitVec {8 * b}"))
        self.put("/-- What the function can reach. -/", "structure Mem where")
        for t in self.all:
            self.put(f"  {t.name} : {self.valtype(t)}")
        writes = [t for t in self.all if t.writes]
        self.kind = "none" if not writes else "all" if len(writes) == len(self.all) else "some"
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
            parts = ", ".join(f"⟨{o}, {b}, {t.struct.counts.get(f, 1)}, []⟩" for f, b, o in t.struct.fields)
            use = ".fill" if t.fill else ".update" if t.writes else ".read"
            self.put(f"abbrev {t.name}Block : Block := ⟨{self.place(t)}, {t.struct.size}, {t.struct.align}, [{parts}], "
                     f"{use}, {str(t.null).lower()}, false⟩")
        for t in m.arrays:
            if len(t.length) == 1:
                length = f".fixed {t.length[0]}"
            elif t.length[0] == "x":
                _, r, _, k, b, signed = t.length
                length = f".reg {r}" if k == 1 and b == 64 and not signed else f".computed (.reg {r} {b} {str(signed).lower()}) 0 1 {k}"
            elif t.length[0] == "until":
                length = memory_until.length(t)
            elif t.length[0] == "end":
                length = f".endAt {t.length[1]}"
            else:
                k, s, f, signed = t.length
                src = self.thing(s)
                _, b, o = find({s: src}, (s, f), None, t.name)
                length = f".stored ({self.place(src)}) {o} {b}" if k == 1 and not signed else f".computed (.stored ({self.place(src)}) {o} {b} {str(signed).lower()}) 0 1 {k}"
            use = ".fill" if t.fill else ".update" if t.writes else ".read"
            self.put(f"abbrev {t.name}Array : ArrayArg := ⟨{t.size}, {self.place(t)}, {length}, {use}⟩")
        bs, as_ = ", ".join(self.lean(t) for t in m.structs), ", ".join(self.lean(t) for t in m.arrays)
        self.put(f"abbrev blocks : List Block := [{bs}]", f"abbrev arrays : List ArrayArg := [{as_}]")
        for t in m.structs:
            fs = t.struct.fields
            y = t.struct.name
            starts = "".join(f"({a}0 : BitVec 64) " for a in self.bases(t))
            self.put(f"/-- `{t.name}` as it stands in memory, and back." + "".join(f" `{a}0`: the address of element 0 of `{a}`." for a in self.bases(t)) + " -/",
                     f"def {t.name}Cells {starts}(y : {y}) : Contents {t.name}Block.parts :=",
                     "  (" + ", ".join(f"fieldVector y.{name(f)} y.{f}_count" if f in t.struct.counts else f"#v[{self.told(t, f, 'y')}]" for f, *_ in fs) + ", ())",
                     f"def {t.name}Of {starts}(c : Contents {t.name}Block.parts) : {y} :=", "  { " + ", ".join(
                         f"{name(f)} := c{'.2'*i}.1.toList, {f}_count := by simp" if f in t.struct.counts else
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
            lets = "".join(f"let {nm} := arg {b} s {r}; " for nm, b, r in req_numbers(m))
            conds.append(f"(let m := view s x ys; {lets}{m.requires})")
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
        self.answer = answer
        if self.assumed:
            self.put("/-- The numbers, by register. -/", f"abbrev inputs : List RegBits := [{', '.join(f'⟨{r}, 0, {b}, []⟩' for _, b, r in m.numbers)}]")
            return
        if set(m.assumes) != set(self.assumes):
            stop(f"{self.name}: `assumes` needs the program file: the claim names the address of each function that is only assumed, and of each call of it")
        for c in m.assumes:
            address, sites, other = self.assumes[c]
            O = f"OpenDoor.{c}"
            self.put(f"/-- WHAT IS ASSUMED of `{c}`: it does what `{O}.model` says. Nobody has proved it. Its address, and the addresses of all calls of it. -/",
                     f"def {c}_ : Assumed := ⟨{address:#x}, {other.m.stack}, [{', '.join(f'{x:#x}' for x in sites)}], {O}.blocks, {O}.arrays, {O}.inputs, {other.answer},",
                     f"  {O}.allowed, {O}.value {O}.model⟩")
        self.tables()
        reaches = ", ".join(f"OpenDoor.{c}.code{' base' if m.anywhere else ''}" for c in m.calls)
        work = "WorksSigned" if m.signed else "WorksVector" if self.vector else "Works"
        core = f"{work} {'(code base)' if m.anywhere else 'code'} [{reaches}] blocks arrays [] [] false 18 ({answer}) [] allowed (fun _ _ _ => {m.stack}) none (value model)"
        self.statement = f"Claim.Anywhere fun base => {core}" if m.anywhere else core
        if m.assumes:
            self.list = "[" + ", ".join(f"{c}_" for c in m.assumes) + "]"
            self.statement = f"WorksWith {self.list} 0 [] code [{reaches}] blocks arrays [] [] true 18 ({answer}) [] allowed (fun _ _ _ => {m.stack}) none (value model)"
        if m.constants:
            base = "base" if m.anywhere else "0#64"
            work = f"WorksWith [] {base} [{', '.join(t.name + '_' for t in m.constants)}]"
            self.statement = (f"Claim.Anywhere fun base => {work} (code base) " if m.anywhere else f"{work} code ") + (
                f"[{reaches}] blocks arrays [] [] false 18 ({answer}) [] allowed (fun _ _ _ => {m.stack}) none (value model)")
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
                     f"    ApartAll [] ({self.lent} :: (areas s blocks x ++ arrayAreas s arrays ys)) →",
                     "    " + now + " ∧ ".join(f"r.{s}.{name(f)} ≤ r.{a}.length" for s, f, a in self.within) + ")")

    def tables(self):
        """The constants with their bytes. `check --constant` compares these bytes with the program file."""
        if not self.m.constants:
            return
        for t in self.m.constants:
            if t.name not in self.bytes:
                stop(f"{self.name}: `constants` needs the program file (--elf): the claim holds the bytes of {t.name}")
            at, raw = self.bytes[t.name]
            if len(raw) != t.size * t.count:
                stop(f"{t.name} has {len(raw)} bytes in the program file, and {t.count} entries of {t.size} bytes are {t.size * t.count}")
            if at % t.size:
                stop(f"{t.name} begins at {at:#x}. That is no multiple of {t.size}, the size of an entry. Such a table is not supported yet")
            self.put(f"/-- `{t.name}` in the program file: {t.count} entries of {t.size} bytes at {at:#x}, the lowest byte first. -/",
                     f"def {t.name}_ : Constant := ⟨{at:#x}, [{', '.join(map(str, raw))}]⟩",
                     f"/-- Entry `i` of `{t.name}`{', a number with a sign' if t.signed else ''}. Behind the last one, {t.count - 1}, Lean gives 0. The claim lets the program read only the bytes of the tables and areas that it names. -/",
                     f"def {t.name} (i : Nat) : BitVec {8 * t.size} := {t.name}_.word ({t.size} * i) {t.size}")
        spans = sorted((at, at + len(raw), n) for n, (at, raw) in self.bytes.items())
        for (_, stop_, a), (start, _, b) in zip(spans, spans[1:]):
            if start < stop_:
                stop(f"{a} and {b} share bytes in the program file. Two constants that overlap are not supported yet")
        self.put(f"abbrev tables : List Constant := [{', '.join(t.name + '_' for t in self.m.constants)}]")

    def index(self, s, f):
        return [n for n, *_ in self.thing(s).struct.fields].index(f)

    def back(self, t, f, x):
        a = self.m.position.get((t.name, f))
        return f"({x} - {a}0).toNat / {self.thing(a).size}" if a else x

    @staticmethod
    def at_base(line):
        """Thread the load address through the object lists and their predicates in sections 3–6."""
        names = r"(objects|fillObjects|touched|Here|FillHere|Call)"
        line = re.sub(rf"^(def|abbrev|structure) {names} \(", r"\1 \2 (base : BitVec 64) (", line)
        line = re.sub(rf"\b{names} (?=s\b|E s\b)", r"\1 base ", line)
        return line.replace("constantObj 0 ", "constantObj base ").replace("constantAreas 0 tables", "constantAreas base tables").replace("FileData s 0 tables", "FileData s base tables")

    def objects(self):
        m = self.m
        self.put("", "/-! ## 3. The memory at one moment of the run -/")
        objs = [f"stackObj s {m.stack}"]
        for t in m.structs:
            cells = f"m.{t.name}.map {t.name}Cells" if t.null else f"{self.cells(t)} m.{t.name}"
            objs.append(f"{'maybeObj' if t.null else 'blockObj'} s {t.name}Block {self.layout_proof(t)} ({cells})")
        for t in m.arrays:
            objs.append(f"arrayObj s {t.name}Array m0.{t.name}.length m.{t.name}")
        objs += [f"constantObj 0 {t.name}_" for t in m.constants]
        self.at = {t.name: i + 1 for i, t in enumerate(self.all)}
        used = "m0" if m.arrays else "_m0"
        self.put(f"def objects (s : State) ({used} {'m' if self.all else '_m'} : Mem) : List Obj :=", "  [" + ",\n    ".join(objs) + "]",
                 "/-- The areas that the function may touch, for a call with the memory `m0`. -/",
                 "def touched (s : State) (m0 : Mem) : List Area := (objects s m0 m0).map Obj.area",
                 "/-- `Here s m0 m V`: the call began with the values `m0`, the memory `V` of this moment holds the values `m`, and nothing else has changed. -/",
                 "abbrev Here (s : State) (m0 m : Mem) (V : Bytes) : Prop := Now s (touched s m0) (objects s m0 m) V")
        if self.fills:
            fobjs = [f"stackObj s {m.stack}"]
            for t in m.structs:
                if t.fill:
                    fobjs.append(f"fillObj s {t.name}Block ws_{t.name}")
                else:
                    cells = f"m.{t.name}.map {t.name}Cells" if t.null else f"{self.cells(t)} m.{t.name}"
                    fobjs.append(f"{'maybeObj' if t.null else 'blockObj'} s {t.name}Block {self.layout_proof(t)} ({cells})")
            for t in m.arrays:
                if self.is_prefix(t):
                    fobjs.append(f"prefixObj s {t.name}Array m0.{t.name}.length ys_{t.name}")
                elif t.fill:
                    fobjs.append(f"fillArrayObj s {t.name}Array m0.{t.name}.length ws_{t.name}")
                else:
                    fobjs.append(f"arrayObj s {t.name}Array m0.{t.name}.length m.{t.name}")
            fobjs += [f"constantObj 0 {t.name}_" for t in m.constants]
            fdoc = ("/-- `FillHere`: during the run, `outStruct`s and `outArray`s hold only what was written so far. -/"
                    if any(t.fill for t in m.arrays) else
                    "/-- `FillHere`: during the run, `outStruct`s hold only the fields written so far. -/")
            self.put(f"def fillObjects (s : State) ({used} m : Mem) {self.fill_params()} : List Obj :=",
                     "  [" + ",\n    ".join(fobjs) + "]",
                     fdoc,
                     f"abbrev FillHere (s : State) (m0 m : Mem) {self.fill_params()} (V : Bytes) : Prop :=",
                     f"  Now s (touched s m0) (fillObjects s m0 m {self.fill_names()}) V")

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
            lets = "".join(f"let {nm} := arg {b} s {r}; " for nm, b, r in req_numbers(m))
            self.put(f"  required : (let m := m0; {lets}{m.requires})")
        if m.stack:
            self.put(f"  room : StackGiven {m.stack} E s")
        if m.constants:
            self.put("  /-- The bytes of the program file stand in memory. -/", "  file : FileData s 0 tables")
        if m.constants and m.anywhere:
            self.put("variable {base : BitVec 64}")
        self.put("variable {E : Env} {s : State} {m0 m : Mem} {V : Bytes}")
        if memory_until.present(m.arrays):
            self.put(memory_until.FACTS)
        for t in self.all:
            n = t.name
            if m.indexed and n == m.indexed.target:
                pass  # The indexed load proves the pointer equality for the selected field.
            elif t.of:
                own = self.thing(t.of[0])
                off, i = self.offset(t), self.index(*t.of)
                proof = f"call.{own.name}_given.pointer ((call.{own.name}_given.holds (.in{'r' if own.writes else 'l'} rfl)){'.2' * i}.1 0 (by decide))"
                if own.null:
                    given = f"call.{own.name}_given y there"
                    if t.struct:
                        self.put(f"/-- The field `{own.name}.{t.of[1]}` is the address of `{n}`. -/",
                                 f"theorem Call.{n}_at (call : Call E s m0) {{y : {own.struct.name}}} (there : m0.{own.name} = some y) : y.{name(t.of[1])} = {n}Block.base s :=",
                                 f"  (({given}).pointer ((({given}).holds (.in{'r' if own.writes else 'l'} rfl)){'.2' * i}.1 0 (by decide))).symm")
                    else:
                        self.put(f"/-- The field `{own.name}.{t.of[1]}` is the address of `{n}`. -/",
                                 f"theorem Call.{n}_at (call : Call E s m0) {{y : {own.struct.name}}} (there : m0.{own.name} = some y) : y.{name(t.of[1])} = itemAt s {n}Array 0 :=",
                                 f"  Eq.trans (Eq.symm (({given}).pointer ((({given}).holds (.in{'r' if own.writes else 'l'} rfl)){'.2' * i}.1 0 (by decide)))) (itemAt_zero s {n}Array)")
                else:
                  self.put(f"/-- The field `{own.name}.{t.of[1]}` is the address of `{n}`. -/",
                         f"theorem Call.{n}_at (call : Call E s m0) : m0.{own.name}.{name(t.of[1])} = " +
                         (f"{n}Block.base s := ({proof}).symm" if t.struct else f"itemAt s {n}Array 0 :=\n  Eq.trans (Eq.symm ({proof})) (itemAt_zero s {n}Array)"))
            elif t.incoming:
                continue
            elif t.struct:
                if m.indexed:
                    self.put("omit sel in")
                self.put(f"theorem {n}_at (s : State) : s.regs.gpr[{t.reg}] = {n}Block.base s := rfl")
            else:
                if m.indexed:
                    self.put("omit sel in")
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
                         f"    itemAt s {n}Array i ≤ itemAt s {n}Array j ↔ i ≤ j := itemAt_le {low} (by decide) hi hj")
                if not t.fill:
                    self.put(f"/-- An array never changes its length. -/",
                             f"theorem {n}_length{' ' + self.fill_implicit() if self.fills else ''} (now : {self.here()}) : m.{n}.length = m0.{n}.length :=",
                             f"  ArrayHolds.length (now.holds _ (List.mem_of_getElem? (i := {self.at[n]}) rfl))")
        self.begin()

    def length(self, t):
        n = t.name
        if len(t.length) == 1:
            self.put(f"theorem Call.{n}_count (call : Call E s m0) : m0.{n}.length = {t.length[0]} := call.{n}_given.count")
        elif t.length[0] == "x":
            _, r, _, k, b, signed = t.length
            if k == 1 and b == 64 and not signed:
                self.put(f"theorem Call.{n}_count (call : Call E s m0) : m0.{n}.length = (arg 64 s {r}).toNat := (call.{n}_given.count).symm")
            else:
                conv = "toInt.toNat" if signed else "toNat"
                rhs = f"{'' if k == 1 else f'{k} * '}(arg {b} s {r}).{conv}"
                lemma = f"computed_reg_{'signed_' if signed else ''}count{'_one' if k == 1 else ''}"
                self.put(f"theorem Call.{n}_count (call : Call E s m0) : m0.{n}.length = {rhs} := {lemma} call.{n}_given")
        elif t.length[0] == "until":
            self.put(memory_until.rules(t))
        elif t.length[0] == "end":
            self.put(f"/-- x{t.length[1]} holds the address right behind the last element of `{n}`. -/",
                     f"theorem Call.{n}_end (call : Call E s m0) : s.regs.gpr[{t.length[1]}] = itemAt s {n}Array m0.{n}.length := call.{n}_given.count")
        else:
            k, sn, f, signed = t.length
            own = self.thing(sn)
            use, i = "r" if own.writes else "l", self.index(sn, f)
            conv = "toInt.toNat" if signed else "toNat"
            if own.null:
                given = f"(call.{sn}_given y there)"
                holds = f"(({given}.holds (.in{use} rfl)){'.2' * i}.1 0 (by decide))"
                self.put(f"/-- The length of `{n}` stands in `{sn}.{f}`. -/",
                         f"theorem Call.{n}_count (call : Call E s m0) {{y : {own.struct.name}}} (there : m0.{sn} = some y) : m0.{n}.length = {'' if k == 1 else f'{k} * '}y.{name(f)}.{conv} :=")
                if signed:
                    lemma = f"computed_stored_signed_count{'_one' if k == 1 else ''}"
                    self.put(f"  {lemma} call.{n}_given {given} {holds}")
                elif k == 1:
                    self.put(f"  (call.{n}_given.count_field {given} {holds}).symm")
                else:
                    self.put(f"  computed_count call.{n}_given {given} {holds}")
                _, b, o = own.struct.fields[i]
                if signed:
                    self.put(f"/-- For `{sn} = none`, `{n}` has no elements. -/",
                             f"theorem Call.{n}_none (call : Call E s m0) (none : m0.{sn} = none) : m0.{n} = [] :=",
                             f"  computed_stored_none call.{n}_given (call.{sn}_null none)")
                else:
                    self.put(f"/-- For `{sn} = none`, `{n}` has no elements. -/",
                             f"theorem Call.{n}_none (call : Call E s m0) (none : m0.{sn} = none) : m0.{n} = [] := by",
                             f"  have z : {sn}Block.place.address s = 0 := call.{sn}_null none")
                    if k == 1:
                        self.put(f"  have c : (if {sn}Block.place.address s = 0 then 0 else (number (memory s) ({sn}Block.place.address s + BitVec.ofNat 64 {o}) {b}).toNat) = m0.{n}.length := call.{n}_given.count",
                                 f"  rw [ite_eq_left z] at c",
                                 f"  exact List.eq_nil_of_length_eq_zero c.symm")
                    else:
                        self.put(f"  have c : (Amount.stored {sn}Block.place {o} {b} false).length s 0 1 {k} = m0.{n}.length := call.{n}_given.count",
                                 f"  simp only [Amount.length, Amount.value, Bool.false_eq_true, ite_false] at c",
                                 f"  rw [ite_eq_left z] at c",
                                 f"  exact List.eq_nil_of_length_eq_zero (by simpa using c.symm)")
                chain = [own]
                while chain[-1].of:
                    chain.append(self.thing(chain[-1].of[0]))
                for idx in range(1, len(chain)):
                    anc = chain[idx]
                    if not anc.null:
                        continue
                    sub = list(reversed(chain[:idx + 1]))
                    lines = [
                        f"/-- For `{anc.name} = none`, `{n}` has no elements. -/",
                        f"theorem Call.{n}_none_{anc.name} (call : Call E s m0) (absent : m0.{anc.name} = none) : m0.{n} = [] := by",
                        f"  have z0 : {anc.name}Block.place.address s = 0 := call.{anc.name}_null absent",
                    ]
                    for j in range(1, len(sub)):
                        prev, cur = sub[j - 1], sub[j]
                        off = self.offset(cur)
                        lines += [
                            f"  have z{j} : {cur.name}Block.place.address s = 0 := by",
                            f"    show (if {prev.name}Block.place.address s = 0 then 0 else number (memory s) ({prev.name}Block.place.address s + BitVec.ofNat 64 {off}) 8) = 0",
                            f"    rw [ite_eq_left z{j - 1}]",
                        ]
                    lines += [
                        f"  have h{sn} : m0.{sn} = none := by",
                        f"    cases h : m0.{sn} with",
                        f"    | none => rfl",
                        f"    | some y => exact absurd z{len(sub) - 1} (call.{sn}_some h)",
                        f"  exact call.{n}_none h{sn}",
                    ]
                    self.put(*lines)
            else:
                holds = f"((call.{sn}_given.holds (.in{use} rfl)){'.2' * i}.1 0 (by decide))"
                self.put(f"/-- The length of `{n}` stands in `{sn}.{f}`. -/",
                         f"theorem Call.{n}_count (call : Call E s m0) : m0.{n}.length = {'' if k == 1 else f'{k} * '}m0.{sn}.{name(f)}.{conv} :=")
                if signed:
                    lemma = f"computed_stored_signed_count{'_one' if k == 1 else ''}"
                    self.put(f"  {lemma} call.{n}_given call.{sn}_given {holds}")
                elif k == 1:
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
                 "theorem begin_ {x : Ins blocks} {ys : Rows arrays} (given : All E s blocks x) (supply : Supply E s arrays ys) (ok : allowed s x ys)" +
                 (" (file : FileData s 0 tables)" if m.constants else "") + (f" (lent : {m.stack} ≠ 0 → StackGiven {m.stack} E s)" if m.stack else ""),
                 f"    (apart : ApartAll [] ({self.lent} :: ({self.areas_of()}))) :",
                 f"    touched s (view s x ys) = {self.lent} :: ({self.areas_of()}) ∧ Call E s (view s x ys) := by",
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
                self.put(f"    simp only [{t.name}Cells, {t.name}Of, {''.join(n + ', ' for n in names)}WriteGen.one_eta{', fieldVector_back' if t.struct.counts else ''}]", "    rfl")
        cases = " <;> ".join(f"cases x{i}" for i in nulls)
        self.put(f"  have same : touched s (view s {px} {py}) = {self.lent} :: ({self.areas_of(px, py)}) := by",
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
        if m.stack:
            self.put("  · exact lent (by decide)")
        if m.constants:
            self.put("  · exact file")
        start_ty = f"FillHere s m0 m0 {' '.join('[]' for _ in self.fills)} (memory s)" if self.fills else "Here s m0 m0 (memory s)"
        self.put("/-- At the first instruction. -/", f"theorem Call.start (call : Call E s m0) : {start_ty} := by",
                 "  refine ⟨rfl, call.apart, ?_, ?_, OthersUnchanged.start s _⟩")
        lows, holds = ["  · exact .inr (stack_low call.room)" if m.stack else "  · exact .inl rfl"], ["  · trivial"]
        for t in self.all:
            use = ".inr rfl" if t.writes else ".inl rfl"
            n = t.name
            if t.struct and t.fill:
                lows.append(f"  · exact .inr call.{n}_given.low")
                holds.append(f"  · exact FillHolds.empty s {n}Block")
            elif t.struct and t.null:
                lows += [f"  · show (maybeObj s {n}Block _ (m0.{n}.map {n}Cells)).area.size = 0 ∨ _",
                         f"    cases h : m0.{n} with", "    | none => exact .inl rfl", f"    | some y => exact .inr (call.{n}_given y h).low"]
                holds += [f"  · show (maybeObj s {n}Block _ (m0.{n}.map {n}Cells)).holds _", f"    cases h : m0.{n} with", "    | none => trivial",
                          f"    | some y => exact BlockHolds.start (call.{n}_given y h) ({use})"]
            elif t.struct:
                lows.append(f"  · exact .inr call.{n}_given.low")
                holds.append(f"  · exact BlockHolds.start call.{n}_given ({use})")
            elif self.is_prefix(t):
                lows.append(f"  · exact .inr call.{n}_given.low")
                holds.append(f"  · exact PrefixHolds.empty s {n}Array m0.{n}.length")
            elif t.fill:
                lows.append(f"  · exact .inr call.{n}_given.low")
                holds.append(f"  · exact FillArrayHolds.empty s {n}Array m0.{n}.length")
            else:
                lows.append(f"  · exact .inr call.{n}_given.low")
                holds.append(f"  · exact ArrayHolds.start call.{n}_given ({use})")
        for i, t in enumerate(m.constants):
            lows.append(f"  · exact call.file.low (List.mem_of_getElem? (i := {i}) rfl)")
            holds.append(f"  · exact call.file.holds (List.mem_of_getElem? (i := {i}) rfl)")
        k = len(self.all) + len(m.constants) + 1
        pat = "rfl | " * k + "h"
        objs_h = "fillObjects" if self.fills else "objects"
        for part in (lows, holds):
            var = "a" if part is lows else "o"
            self.put(f"  · intro {var} h",
                     f"    simp only [touched, objects, List.map, List.mem_cons] at h" if var == "a" else f"    simp only [{objs_h}, List.mem_cons] at h",
                     f"    rcases h with {pat}", *["  " + x for x in part], "    · exact nomatch h")

    def layout_proof(self, t):
        # Unfold projections first. The place depends on sel but the layout does not.
        if self.m.indexed and t.name == self.m.indexed.target:
            return f"(by dsimp only [{t.name}Block] <;> decide)"
        return "(by decide)"

    def selected_load(self, slot):
        tab, target = slot.table, slot.target
        cases = " ∨ ".join(f"Selection.ix.val = {i}" for i in range(slot.count))
        self.put(f"""
theorem load_{tab}_selected (call : Call E s m0) (now : Here s m0 m V)
    (same : m.{tab} = m0.{tab}) {{p : BitVec 64}}
    (at_ : p = {tab}Block.base s + BitVec.ofNat 64 (8 * Selection.ix.val)) :
    SpanAt (InAreas (touched s m0)) p 8 8 ∧ ReadOK s V p 8 ({target}Block.base s) := by
  have choices : {cases} := by have := Selection.ix.isLt; omega
  rcases choices with {' | '.join(['h'] * slot.count)}""")
        for i in range(slot.count):
            self.put(f"""  · rw [h] at at_
    have base : {target}Block.base s = m0.{tab}.slot{i} := by
      change (Place.stored (.reg {self.thing(tab).reg}) (8 * Selection.ix.val)).address s = _
      rw [h]
      exact call.{tab}_given.pointer ((call.{tab}_given.holds (.inl rfl)){'.2' * i}.1 0 (by decide))
    rw [base, ← same]
    exact load_{tab}_slot{i} call now at_""")

    def struct_steps(self, t):
        n, S, k = t.name, t.struct, self.at[t.name]
        fimp = f" {self.fill_implicit()}" if self.fills else ""
        now_t = self.here()
        pairs = [(i, a, c) for i, (a, c) in enumerate(zip(S.fields, S.fields[1:])) if a[0] not in S.counts and c[0] not in S.counts and a[1] == c[1] and a[1] in (4, 8) and a[2] + a[1] == c[2]]
        if t.fill:
            self.put("", f"/-! ### `{n}`: stores -/")
            for i, (f, b, o) in enumerate(S.fields):
                next_h = self.here(v=f"(patch V p {b} (fun j => d.extractLsb' (8 * j) 8))", overrides={n: f"(⟨{o}, {b}, v⟩ :: ws_{n})"})
                self.put(f"theorem store_{n}_{f} (call : Call E s m0){fimp} (now : {now_t}) {{p : BitVec 64}} (at_ : p = {n}Block.base s + BitVec.ofNat 64 {o})",
                         f"    {{d : BitVec ({b} * 8)}} {{v : BitVec {8 * b}}} (data : d = v) (free : FillFree ws_{n} {o} {b}) : SpanAt (InAreas (touched s m0)) p {b} {b} ∧ WriteNormalOK E s p {b} ∧",
                         f"      {next_h} := by",
                         f"  exact now.storeFill call.{n}_given rfl (i := {k}) rfl at_ data (by decide) (by decide) (by decide) (by decide) (by decide)",
                         f"    (fun _ => by decide) free")
            for i, (f, b, o), (g, _, o2) in pairs:
                pair, split = ("Pair32.pair8", "patch_two_w") if b == 4 else ("IsaWitness.Release.Export.SvebM1b.pair16", "patch_two_x")
                next_h = self.here(v=f"(patch V p {2 * b} (fun j => d.extractLsb' (8 * j) 8))", overrides={n: f"(⟨{o2}, {b}, v2⟩ :: ⟨{o}, {b}, v1⟩ :: ws_{n})"})
                self.put(f"/-- `stp`: two fields at once. -/",
                         f"theorem store_{n}_{f}_{g} (call : Call E s m0){fimp} (now : {now_t}) {{p : BitVec 64}} (at_ : p = {n}Block.base s + BitVec.ofNat 64 {o})",
                         f"    {{d : BitVec ({2 * b} * 8)}} {{v1 : BitVec {8 * b}}} {{v2 : BitVec {8 * b}}} (data : d = {pair} (v1) (v2)) (free : FillFree ws_{n} {o} {2 * b}) : SpanAt (InAreas (touched s m0)) p {2 * b} {b} ∧ WriteNormalOK E s p {2 * b} ∧",
                         f"      {next_h} := by",
                         f"  have one := store_{n}_{f} call now at_ (d := v1) rfl (free.sub (by decide) (by decide))",
                         f"  have two := store_{n}_{g} call one.2.2 (p := p + BitVec.ofNat 64 {b}) (by rw [at_, BitVec.add_assoc, ← BitVec.ofNat_add]) (d := v2) rfl",
                         f"    (FillFree.cons (Or.inl (Nat.le_refl _)) (free.sub (by decide) (by decide)))",
                         f"  rw [{split} V p data]",
                         f"  have g := call.{n}_given", "  subst at_",
                         f"  exact ⟨g.span (now.mem (List.mem_of_getElem? (i := {k}) rfl)) (by decide) (by decide) (by decide), g.store (by decide) (by decide), two.2.2⟩")
            there = f"(List.mem_of_getElem? (i := {k}) rfl)"
            for i, (f, b, o) in enumerate(S.fields):
                if ("struct", n, f) in self.fill_loads:
                    self.put(f"theorem load_{n}_{f} (call : Call E s m0){fimp} (now : {now_t}) {{p : BitVec 64}} (at_ : p = {n}Block.base s + BitVec.ofNat 64 {o})",
                             f"    (idx : Nat) {{v : BitVec {8 * b}}} (has : ws_{n}[idx]? = some ⟨{o}, {b}, v⟩) :",
                             f"    SpanAt (InAreas (touched s m0)) p {b} {b} ∧ ReadOK s V p {b} v :=",
                             f"  now.loadFill call.{n}_given rfl {there} at_ (by decide) (by decide) (by decide) idx has")
            for i, (f, b, o), (g, _, o2) in pairs:
                if ("struct_two", n, f, g) in self.fill_loads:
                    pair, lemma = ("Pair32.pair8", "loadFillPairW") if b == 4 else ("IsaWitness.Release.Export.SvebM1b.pair16", "loadFillPairX")
                    self.put(f"/-- `ldp`: two written fields at once. -/",
                             f"theorem load_{n}_{f}_{g} (call : Call E s m0){fimp} (now : {now_t}) {{p : BitVec 64}} (at_ : p = {n}Block.base s + BitVec.ofNat 64 {o})",
                             f"    (i1 : Nat) {{v1 : BitVec {8 * b}}} (h1 : ws_{n}[i1]? = some ⟨{o}, {b}, v1⟩)",
                             f"    (i2 : Nat) {{v2 : BitVec {8 * b}}} (h2 : ws_{n}[i2]? = some ⟨{o2}, {b}, v2⟩) :",
                             f"    SpanAt (InAreas (touched s m0)) p {2 * b} {b} ∧ ReadOK s V p {2 * b} ({pair} v1 v2) :=",
                             f"  now.{lemma} call.{n}_given rfl {there} at_ (by decide) (by decide) (by decide) i1 h1 i2 h2")
            return
        use = ".inr rfl" if t.writes else ".inl rfl"
        self.put("", f"/-! ### `{n}`: loads" + (" and stores" if t.writes else "") + " -/")
        hyp, gives = "", f"m.{n}"
        given = f"call.{n}_given"
        there = f"(List.mem_of_getElem? (i := {k}) rfl)"
        slot = "rfl"
        if t.null:
            obj_cur = f"(fillObjects s m0 m {self.fill_names()})" if self.fills else "(objects s m0 m)"
            simp_objs = "fillObjects, objects" if self.fills else "objects"
            self.put(f"/-- A pointer that was not NULL at the call is not NULL now. -/",
                     f"theorem {n}_there{fimp} (now : {now_t}) {{y : {S.name}}} (h : m.{n} = some y) : ∃ y0, m0.{n} = some y0 := by",
                     f"  have e : {obj_cur}[{k}]?.map Obj.area = (objects s m0 m0)[{k}]?.map Obj.area := by",
                     f"    rw [← List.getElem?_map, ← List.getElem?_map]; exact congrArg (fun l => l[{k}]?) now.areas",
                     f"  cases h0 : m0.{n} with", "  | some y0 => exact ⟨y0, rfl⟩",
                     f"  | none => simp [{simp_objs}, h, h0, maybeObj, blockObj] at e",
                     f"theorem {n}_none{fimp} (now : {now_t}) : m.{n} = none ↔ m0.{n} = none := by",
                     f"  cases h : m.{n} with",
                     f"  | some y => obtain ⟨y0, h0⟩ := {n}_there now h; simp [h0]",
                     f"  | none =>",
                     f"    have e : {obj_cur}[{k}]?.map Obj.area = (objects s m0 m0)[{k}]?.map Obj.area := by",
                     f"      rw [← List.getElem?_map, ← List.getElem?_map]; exact congrArg (fun l => l[{k}]?) now.areas",
                     f"    cases h0 : m0.{n} with | none => simp | some y0 => simp [{simp_objs}, h, h0, maybeObj, blockObj] at e",
                     f"/-- The test for NULL in the program is the question whether there is a `{n}`. -/",
                     f"theorem {n}_is (call : Call E s m0){fimp} (now : {now_t}) : {n}Block.base s = 0 ↔ m.{n} = none := by",
                     f"  rw [{n}_none now]",
                     f"  refine ⟨fun z => ?_, call.{n}_null⟩",
                     f"  cases h : m0.{n} with | none => rfl | some y => exact absurd z (call.{n}_some h)",
                     f"theorem {n}_slot{fimp} {{y : {S.name}}} (h : m.{n} = some y) :",
                     f"    {obj_cur}[{k}]? = some (blockObj s {n}Block {self.layout_proof(t)} ({self.cells(t)} y)) := by simp [{'fillObjects' if self.fills else 'objects'}, h, maybeObj]")
            hyp, gives = f" {{y : {S.name}}} (h : m.{n} = some y)", "y"
            there = f"(List.mem_of_getElem? ({n}_slot (m0 := m0) (s := s) h))"
            slot = f"({n}_slot (m0 := m0) (s := s) h)"
            given = f"(call.{n}_given y0 h0)"
        pre = [f"  obtain ⟨y0, h0⟩ := {n}_there now h"] if t.null else []
        for i, (f, b, o) in enumerate(S.fields):
            if f in S.counts:
                from . import memory_inner
                memory_inner.rule(self, t, i, f, b, o)
                continue
            v = self.cell(t, f, gives)
            self.put(f"theorem load_{n}_{f} (call : Call E s m0){fimp} (now : {now_t}){hyp} {{p : BitVec 64}} (at_ : p = {n}Block.base s + BitVec.ofNat 64 {o}) :",
                     f"    SpanAt (InAreas (touched s m0)) p {b} {b} ∧ ReadOK s V p {b} ({v}) := by", *pre,
                     f"  exact now.loadField {given} ({use}) {there} at_ {self.layout_proof(t)} {self.layout_proof(t)} (by decide) (fun q => q{'.2' * i}.1 0 (by decide))")
        for i, (f, b, o), (g, _, _) in pairs:
            pair, join = ("Pair32.pair8", "two_words") if b == 4 else ("IsaWitness.Release.Export.SvebM1b.pair16", "WriteGen.two_longs")
            self.put(f"/-- `ldp`: two fields at once. -/",
                     f"theorem load_{n}_{f}_{g} (call : Call E s m0){fimp} (now : {now_t}){hyp} {{p : BitVec 64}} (at_ : p = {n}Block.base s + BitVec.ofNat 64 {o}) :",
                     f"    SpanAt (InAreas (touched s m0)) p {2 * b} {b} ∧ ReadOK s V p {2 * b} ({pair} ({self.cell(t, f, gives)}) ({self.cell(t, g, gives)})) := by", *pre,
                     f"  exact now.loadField {given} ({use}) {there} at_ {self.layout_proof(t)} {self.layout_proof(t)} (by decide)",
                     f"    (fun q => {join} (q{'.2' * i}.1 0 (by decide)) (by rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact q{'.2' * (i + 1)}.1 0 (by decide)))")
        if not t.writes:
            return
        for i, (f, b, o) in enumerate(S.fields):
            if f in S.counts:
                continue
            a = self.m.position.get((n, f))
            var, val = ("{k : Nat}", f"itemAt s {a}Array k") if a else (f"{{v : BitVec {8 * b}}}", "v")
            new = "k" if a else "v"
            rest = len(S.fields) - i - 1
            miss = "(Updated.miss (by decide) " * i + "(Updated.field " + "(Updated.miss (by decide) " * rest + "trivial" + ")" * (rest + i + 1)
            to = self.update(t, f"{name(f)} := {new}")
            self.put(f"theorem store_{n}_{f} (call : Call E s m0){fimp} (now : {now_t}){hyp} {{p : BitVec 64}} (at_ : p = {n}Block.base s + BitVec.ofNat 64 {o})",
                     f"    {{d : BitVec ({b} * 8)}} {var} (data : d = {val}) : SpanAt (InAreas (touched s m0)) p {b} {b} ∧ WriteNormalOK E s p {b} ∧",
                     f"      {self.here(mem=to, v=after_store(b))} := by", *pre,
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
            to2 = self.update(t, f'{name(f)} := {n1}, {name(g)} := {n2}')
            self.put(f"/-- `stp`: two fields at once. -/",
                     f"theorem store_{n}_{f}_{g} (call : Call E s m0){fimp} (now : {now_t}){hyp} {{p : BitVec 64}} (at_ : p = {n}Block.base s + BitVec.ofNat 64 {o})",
                     f"    {{d : BitVec ({2 * b} * 8)}} {v1} {v2} (data : d = {pair} ({x1}) ({x2})) : SpanAt (InAreas (touched s m0)) p {2 * b} {b} ∧ WriteNormalOK E s p {2 * b} ∧",
                     f"      {self.here(mem=to2, v=after_store(2 * b))} := by",
                     f"  have one := store_{n}_{f} call now {'h ' if t.null else ''}at_ (d := {x1}) rfl",
                     f"  have two := store_{n}_{g} call one.2.2 {'rfl ' if t.null else ''}(p := p + BitVec.ofNat 64 {b}) (by rw [at_, BitVec.add_assoc, ← BitVec.ofNat_add]) (d := {x2}) rfl",
                     f"  rw [{split} V p data]", *pre,
                     f"  have g := {given}", "  subst at_",
                     f"  exact ⟨g.span (now.mem {there}) (by decide) (by decide) (by decide), g.store (by decide) (by decide), two.2.2⟩")

    def table_steps(self, i, t):
        k = len(self.m.structs) + len(self.m.arrays) + 1 + i
        fimp = f" {self.fill_implicit()}" if self.fills else ""
        now_t = self.here()
        param, base, arg, alignment = "", "0", "", "(by decide +kernel)"
        page = ""
        if self.m.anywhere:
            param, base, arg = "(base : BitVec 64) ", "base", "base "
            page = "(page' : base.toNat % 4096 = 0) (low' : base.toNat < 2^54) "       # no table can have a name with a prime
            alignment = "(Constant.start_mod page' low' (by decide +kernel) (by decide) (by decide +kernel))"
        self.put("", f"/-! ### `{t.name}`, in the program file: loads. The question about the program is `i < {t.count}`. -/",
                 f"/-- The address of entry `i`. -/",
                 f"abbrev {t.name}At {param}(i : Nat) : BitVec 64 := entryAt {base} {t.name}_ {t.size} i",
                 f"theorem load_{t.name} {page}(call : Call E s m0){fimp} (now : {now_t}) {{p : BitVec 64}} {{i : Nat}} (at_ : p = {t.name}At {arg}i) (hi : i < {t.count}) :",
                 f"    SpanAt (InAreas (touched s m0)) p {t.size} {t.size} ∧ ReadOK s V p {t.size} ({t.name} i) :=",
                 f"  now.loadConstant (c := {t.name}_) call.file (List.mem_of_getElem? (i := {i}) rfl) (List.mem_of_getElem? (i := {k}) rfl) (n := {t.count})",
                 f"    (by decide +kernel) {alignment} at_ hi")

    def array_steps(self, t):
        n, k, z = t.name, self.at[t.name], t.size
        fimp = f" {self.fill_implicit()}" if self.fills else ""
        now_t = self.here()
        A = f"{n}Array"
        there = f"(List.mem_of_getElem? (i := {k}) rfl)"
        if self.is_prefix(t):
            self.put("", f"/-! ### `{n}`: sequential stores (from 0). -/",
                     f"theorem store_{n} (call : Call E s m0){fimp} (now : {now_t}) {{p : BitVec 64}} {{i : Nat}}",
                     f"    (at_ : p = itemAt s {A} i) (atEnd : i = ys_{n}.length) (hi : i < m0.{n}.length)",
                     f"    {{d : BitVec ({z} * 8)}} {{v : BitVec {8 * z}}} (data : d = v) : SpanAt (InAreas (touched s m0)) p {z} {z} ∧ WriteNormalOK E s p {z} ∧",
                     f"      {self.here(v=after_store(z), overrides={n: f'(ys_{n} ++ [v])'})} :=",
                     f"  now.storePrefix (a := {A}) call.{n}_given rfl (k := {k}) rfl at_ atEnd hi data (by decide)")
            return
        if t.fill:
            nf = t.length[0]
            self.put("", f"/-! ### `{n}`: stores -/",
                     f"theorem store_{n} (call : Call E s m0){fimp} (now : {now_t}) {{p : BitVec 64}} {{i : Nat}}",
                     f"    (at_ : p = itemAt s {A} i) (hi : i < {nf}) {{d : BitVec ({z} * 8)}} {{v : BitVec {8 * z}}} (data : d = v) (free : FillArrayFree ws_{n} i 1) :",
                     f"    SpanAt (InAreas (touched s m0)) p {z} {z} ∧ WriteNormalOK E s p {z} ∧",
                     f"      {self.here(v=after_store(z), overrides={n: f'((i, v) :: ws_{n})'})} :=",
                     f"  now.storeFillArray (a := {A}) call.{n}_given rfl (k := {k}) rfl at_ (call.{n}_count.symm ▸ hi) data (by decide) free")
            if ("array", n) in self.fill_loads:
                self.put(f"theorem load_{n} (call : Call E s m0){fimp} (now : {now_t}) {{p : BitVec 64}} {{i : Nat}}",
                         f"    (at_ : p = itemAt s {A} i) (hi : i < {nf}) (idx : Nat) {{v : BitVec {8 * z}}} (has : ws_{n}[idx]? = some (i, v)) :",
                         f"    SpanAt (InAreas (touched s m0)) p {z} {z} ∧ ReadOK s V p {z} v :=",
                         f"  now.loadFillArray (a := {A}) call.{n}_given rfl {there} at_ (call.{n}_count.symm ▸ hi) idx has")
            if z not in (4, 8):
                return
            pair, split = ("Pair32.pair8", "patch_two_w") if z == 4 else ("IsaWitness.Release.Export.SvebM1b.pair16", "patch_two_x")
            self.put(f"/-- `stp`: two elements at once. -/",
                     f"theorem store_{n}_two (call : Call E s m0){fimp} (now : {now_t}) {{p : BitVec 64}} {{i : Nat}}",
                     f"    (at_ : p = itemAt s {A} i) (hi : i + 1 < {nf}) {{d : BitVec ({2 * z} * 8)}} {{v w : BitVec {8 * z}}} (data : d = {pair} v w)",
                     f"    (free : FillArrayFree ws_{n} i 2) : SpanAt (InAreas (touched s m0)) p {2 * z} {z} ∧ WriteNormalOK E s p {2 * z} ∧",
                     f"      {self.here(v=after_store(2 * z), overrides={n: f'((i + 1, w) :: (i, v) :: ws_{n})'})} := by",
                     f"  have one := store_{n} call now at_ (Nat.lt_of_succ_lt hi) (d := v) rfl (free.sub (Nat.le_refl _) (by omega))",
                     f"  have two := store_{n} call one.2.2 (i := i + 1) (p := p + BitVec.ofNat 64 {z}) (by rw [at_]; exact itemAt_add s {A} i 1) hi (d := w) rfl",
                     f"    (FillArrayFree.cons (Or.inl (Nat.le_refl _)) (free.sub (by omega) (by omega)))",
                     f"  have span := item_span call.{n}_given (now.mem {there}) (i := i) (k := 2) (by have := call.{n}_count; omega)",
                     f"  have grant := (call.{n}_given.write (by decide)).sub _ _ (items_fit (size := {z}) (i := i) (k := 2) (n := m0.{n}.length) (by have := call.{n}_count; omega))",
                     f"  rw [{split} V p data]", "  subst at_", "  exact ⟨span, grant.writeNormalOK, two.2.2⟩")
            if ("array_two", n) in self.fill_loads:
                lemma = "loadFillArrayPairW" if z == 4 else "loadFillArrayPairX"
                self.put(f"/-- `ldp`: two written elements at once. -/",
                         f"theorem load_{n}_two (call : Call E s m0){fimp} (now : {now_t}) {{p : BitVec 64}} {{i : Nat}}",
                         f"    (at_ : p = itemAt s {A} i) (hi : i + 1 < {nf})",
                         f"    (i1 : Nat) {{v1 : BitVec {8 * z}}} (h1 : ws_{n}[i1]? = some (i, v1))",
                         f"    (i2 : Nat) {{v2 : BitVec {8 * z}}} (h2 : ws_{n}[i2]? = some (i + 1, v2)) :",
                         f"    SpanAt (InAreas (touched s m0)) p {2 * z} {z} ∧ ReadOK s V p {2 * z} ({pair} v1 v2) :=",
                         f"  now.{lemma} call.{n}_given rfl {there} at_ (call.{n}_count.symm ▸ hi) i1 h1 i2 h2")
            return
        use = ".inr rfl" if t.writes else ".inl rfl"
        self.put("", f"/-! ### `{n}`: loads" + (" and stores" if t.writes else "") + ". The question about the program is `i < m." + n + ".length`. -/",
                 f"theorem load_{n} (call : Call E s m0){fimp} (now : {now_t}) {{p : BitVec 64}} {{i : Nat}} (at_ : p = itemAt s {A} i) (hi : i < m.{n}.length) :",
                 f"    SpanAt (InAreas (touched s m0)) p {z} {z} ∧ ReadOK s V p {z} m.{n}[i] :=",
                 f"  now.loadItem (a := {A}) call.{n}_given ({use}) {there} at_ hi")
        if t.writes:
            to1 = f"{{ m with {n} := m.{n}.set i v }}"
            self.put(f"theorem store_{n} (call : Call E s m0){fimp} (now : {now_t}) {{p : BitVec 64}} {{i : Nat}} (at_ : p = itemAt s {A} i) (hi : i < m.{n}.length)",
                     f"    {{d : BitVec ({z} * 8)}} {{v : BitVec {8 * z}}} (data : d = v) : SpanAt (InAreas (touched s m0)) p {z} {z} ∧ WriteNormalOK E s p {z} ∧",
                     f"      {self.here(mem=to1, v=after_store(z))} :=",
                     f"  now.storeItem (a := {A}) call.{n}_given rfl (k := {k}) rfl at_ hi data (by decide)")
        if z not in (4, 8):
            return
        pair, join, split = ("Pair32.pair8", "two_words", "patch_two_w") if z == 4 else ("IsaWitness.Release.Export.SvebM1b.pair16", "WriteGen.two_longs", "patch_two_x")
        self.put(f"/-- `ldp`: two elements at once. -/",
                 f"theorem load_{n}_two (call : Call E s m0){fimp} (now : {now_t}) {{p : BitVec 64}} {{i : Nat}} (at_ : p = itemAt s {A} i) (hi : i + 1 < m.{n}.length) :",
                 f"    SpanAt (InAreas (touched s m0)) p {2 * z} {z} ∧ ReadOK s V p {2 * z} ({pair} m.{n}[i] m.{n}[i + 1]) := by",
                 f"  have one := load_{n} call now at_ (Nat.lt_of_succ_lt hi)",
                 f"  have two := load_{n} call now (i := i + 1) (p := p + BitVec.ofNat 64 {z}) (by rw [at_]; exact itemAt_add s {A} i 1) hi",
                 f"  have len := {n}_length now",
                 f"  have span := item_span call.{n}_given (now.mem {there}) (i := i) (k := 2) (by omega)",
                 f"  have grant := (call.{n}_given.read ({use})).1.sub _ _ (items_fit (size := {z}) (i := i) (k := 2) (n := m0.{n}.length) (by omega))",
                 f"  have view := {join} (Versions.wordView.ofReadOK one.2) (Versions.wordView.ofReadOK two.2)",
                 "  subst at_", "  exact ⟨span, grant.readOK view⟩")
        if t.writes:
            to2 = f"{{ m with {n} := (m.{n}.set i v).set (i + 1) w }}"
            self.put(f"/-- `stp`: two elements at once. -/",
                     f"theorem store_{n}_two (call : Call E s m0){fimp} (now : {now_t}) {{p : BitVec 64}} {{i : Nat}} (at_ : p = itemAt s {A} i) (hi : i + 1 < m.{n}.length)",
                     f"    {{d : BitVec ({2 * z} * 8)}} {{v w : BitVec {8 * z}}} (data : d = {pair} v w) : SpanAt (InAreas (touched s m0)) p {2 * z} {z} ∧ WriteNormalOK E s p {2 * z} ∧",
                     f"      {self.here(mem=to2, v=after_store(2 * z))} := by",
                     f"  have one := store_{n} call now at_ (Nat.lt_of_succ_lt hi) (d := v) rfl",
                     f"  have two := store_{n} call one.2.2 (i := i + 1) (p := p + BitVec.ofNat 64 {z}) (by rw [at_]; exact itemAt_add s {A} i 1) (by simpa using hi) (d := w) rfl",
                     f"  have len := {n}_length now",
                     f"  have span := item_span call.{n}_given (now.mem {there}) (i := i) (k := 2) (by omega)",
                     f"  have grant := (call.{n}_given.write (by decide)).sub _ _ (items_fit (size := {z}) (i := i) (k := 2) (n := m0.{n}.length) (by omega))",
                     f"  rw [{split} V p data]", "  subst at_", "  exact ⟨span, grant.writeNormalOK, two.2.2⟩")

    def finish_fill(self):
        if not self.fills:
            return
        args, updates, steps = [], [], []
        has_arr = any(not t.struct for t in self.fills)
        need_call = any(self.is_fill_array(t) for t in self.fills)
        for t in self.fills:
            n, k = t.name, self.at[t.name]
            if t.struct:
                S = t.struct
                args.append(f"{{y_{n} : {S.name}}}")
                for i, (f, b, o) in enumerate(S.fields):
                    args.append(f"(i_{n}_{i} : Nat) (h_{n}_{i} : ws_{n}[i_{n}_{i}]? = some ⟨{o}, {b}, y_{n}.{name(f)}⟩)")
                updates.append(f"{n} := y_{n}")
                holds = "trivial"
                for i in reversed(range(len(S.fields))):
                    holds = f"(Holds.field (fh.field i_{n}_{i} h_{n}_{i}) {holds})"
                steps.append(f"  have now := now.finishFill (i := {k}) (inside := by decide) (y := {self.cells(t)} y_{n}) rfl fun fh => {holds}")
            elif self.is_prefix(t):
                args.append(f"(full_{n} : ys_{n}.length = m0.{n}.length)")
                updates.append(f"{n} := ys_{n}")
                steps.append(f"  have now := now.finishPrefix (a := {n}Array) (k := {k}) rfl full_{n}")
            else:
                nf = t.length[0]
                ynames = " ".join(f"y_{n}_{i}" for i in range(nf))
                args.append(f"{{{ynames} : BitVec {8 * t.size}}}")
                for i in range(nf):
                    args.append(f"(i_{n}_{i} : Nat) (h_{n}_{i} : ws_{n}[i_{n}_{i}]? = some ({i}, y_{n}_{i}))")
                ylist = "[" + ", ".join(f"y_{n}_{i}" for i in range(nf)) + "]"
                updates.append(f"{n} := {ylist}")
                words = "words_suffix_nil"
                for i in reversed(range(nf)):
                    words = f"words_suffix_cons (fh.item i_{n}_{i} h_{n}_{i}) ({words})" if i < nf - 1 else f"words_suffix_cons (fh.item i_{n}_{i} h_{n}_{i}) {words}"
                steps.append(f"  have now := now.finishFillArray (a := {n}Array) (k := {k}) (ys := {ylist}) rfl call.{n}_count.symm fun fh =>")
                steps.append(f"    {words}")
        doc = ("/-- Once every field/element of each `outStruct`/`outArray` has been written, turn `FillHere` into `Here`. -/"
               if has_arr else
               "/-- Once every field of each `outStruct` has been written, turn `FillHere` into `Here`. -/")
        call_arg = "(call : Call E s m0) " if need_call else ""
        self.put("", doc,
                 f"theorem finish_fill {call_arg}{self.fill_implicit()} (now : {self.here()}) {' '.join(args)} :",
                 f"    Here s m0 {{ m with {', '.join(updates)} }} V := by",
                 *steps, "  exact now")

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
        pr = ["  intro r", f"  have call := (begin_ given supply ok {'file ' if self.m.constants else ''}{'lent ' if self.m.stack else ''}apart).2"]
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
                pr.append(f"{lead}simp only [{t.name}Of, {t.name}Cells{', fieldVector' if t.struct.counts else ''}]")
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
                 "    (given : All E s blocks x) (supply : Supply E s arrays ys) (ok : allowed s x ys)" +
                 (" (file : FileData s 0 tables)" if m.constants else "") + (f" (lent : {m.stack} ≠ 0 → StackGiven {m.stack} E s)" if m.stack else ""),
                 f"    (apart : ApartAll [] ({self.lent} :: ({self.areas_of()}))) " + aftprem + ":",
                 f"    let r := {rmem}",
                 "    " + " \u2227 ".join(parts) + " := by",
                 *pr)

    def end_assumed(self):
        """The end for a function that calls an assumed one. Of the steps in such a function nothing is known, so the run is `Library.Reached`."""
        m = self.m
        gives = "r.2" if m.returns else "r"
        on = {"all": gives, "some": f"({gives}.on m0)", "none": "m0"}[self.kind]
        value = f"reg {m.returns[0]} out.g {m.returns[1]} = {'r.1' if self.kind != 'none' else 'r'} ∧ " if m.returns else ""
        lent = f"⟨true, below s {m.stack}, {m.stack}⟩"
        self.put("", "/-! ## 5. The end -/",
                 f"abbrev library : List (BitVec 64) := {self.list}.map (·.start 0)",
                 "/-- What a proof has to show for each call: the run comes to a return, with the result and the memory that the model gives. -/",
                 f"def Ended (plan : AccessPlan) (E : Env) (s : State) (m0 : Mem) (r : {self.answer_type}) : Prop :=",
                 "  ∃ (i : Nat) (out : StateSnap), Library.Reached plan E (InAreas (touched s m0)) library s (Layout.pc code.pc listing i) out ∧ Layout.retOK listing i = true ∧",
                 f"    out.sp = s.regs.SP_EL0 ∧ KeptAbi true 18 s out.g ∧ {value}Here s m0 {on} out.V",
                 f"theorem claim {{model : {self.model}}} (h : ∀ {{plan : AccessPlan}} {{E : Env}} {{s : State}} {{m0 : Mem}}, Layout.Placed plan E code.pc listing code.width → E.Safe →",
                 f"    CodeDet E.code → At E (Layout.pc code.pc listing 0) s → (∀ a ∈ ({self.list} : List Assumed), a.Holds 0 E s) → Call E s m0 → Ended plan E s m0 ({self.callm})) : Claim model := by",
                 "  intro plan E s loaded good det start assume _ _ x given ys supply ok n all lent apart",
                 "  have l : Layout.Placed plan E code.pc listing code.width := by first | exact loaded.1 | exact loaded",
                 f"  have plain : all = {lent} :: (areas s blocks x ++ arrayAreas s arrays ys) := by",
                 f"    show ({lent} : Area) :: (areas s blocks x ++ arrayAreas s arrays ys ++ constantAreas 0 []) = _",
                 "    rw [show constantAreas 0 [] = [] from rfl, List.append_nil]",
                 "  clear_value all", "  subst plain",
                 "  obtain ⟨same, call⟩ := begin_ given supply ok lent apart",
                 f"  obtain ⟨i, out, here, ret, sp, kept, {'value, ' if m.returns else ''}now⟩ := h l good det start assume call",
                 "  rw [same] at here",
                 "  refine here.finish good det (Layout.checkedRet l ret) (kept 30 (by decide) (by decide) (by decide)) fun t end_ =>",
                 "    ⟨out.g, out.V, ⟨end_.1, end_.2.1, end_.2.2.1.trans sp, trivial, end_.2.2.2.2⟩, kept, " + ("?_, " if m.returns else "trivial, ") +
                 "(fun _ no => nomatch no), by have r := now.rest; rw [same] at r; exact r, ?_, ?_⟩")

    def endpoint(self, state):
        pc = "(code base).pc" if self.m.anywhere else "code.pc"
        local = f"At E (Layout.pc {pc} listing i) {state} ∧ Layout.retOK listing i = true"
        return f"((∃ i, {local}) ∨ {state}.regs._PC = E.ret)" if self.jumps else local

    def finish(self):
        m = self.m
        if m.assumes:
            self.end_assumed()
            self.rest_of_end({"all": self.aft, "some": f"({self.aft}.on m0)", "none": "m0"}[self.kind])
            return
        on = {"all": self.aft, "some": f"({self.aft}.on m0)", "none": "m0"}[self.kind]
        val = f"reg {m.returns[0]} out.g {m.returns[1]} = {self.val} ∧ " if m.returns else ""
        indices = "k" if self.jumps else "i k"
        witnesses = "k, u, out, run1, stop" if self.jumps else "i, k, u, out, run1, here, ret"
        link = " low lr" if self.jumps else ""
        needs = "E.ret.toNat < 2^55 → s.regs.gpr[30] = E.ret → " if self.jumps else ""
        if self.vector:
            self.finish_vector(val, on)
            return
        finish = ("  refine ofExit l good det run1 stop snap log kept ?_ low lr\n  refine" if self.jumps else
                  "  refine ofRun l good det run1 here ret snap log kept")
        bp, bi, bh, bin_, ba, pc, wd = (("(base : BitVec 64) ", "{base : BitVec 64} ", "base.toNat % 4096 = 0 → base.toNat < 2^54 → ", "base page lowBase ", "page lowBase ", "(code base).pc", "(code base).width") if m.anywhere else ("", "", "", "", "", "code.pc", "code.width"))
        sign_hyp, sign_arg = ("Claim.CanSign s → ", "canSign ") if m.signed else ("", "")
        self.put("", "/-! ## 5. The end -/",
                 "/-- What a proof has to show for each call: a run to a return, with the result and the memory that the model gives. -/",
                 f"def Ends (model : {self.model}) {bp}(plan : AccessPlan) (E : Env) (s : State) (m0 : Mem) : Prop :=",
                 f"  ∃ ({indices} : Nat) (u : State) (out : StateSnap), Run E k s u ∧ {self.endpoint('u')} ∧ atSnap s out u ∧",
                 f"    Recorded plan E (InAreas (touched s m0)) k s u ∧ out.sp = s.regs.SP_EL0 ∧ Kept 18 s out.g ∧ {val}Here s m0 {on} out.V")
        reaches = ", ".join(f"OpenDoor.{c}.code{' base' if m.anywhere else ''}" for c in m.calls)
        self.put(f"theorem claim {{model : {self.model}}} (h : ∀ {bi}{{plan : AccessPlan}} {{E : Env}} {{s : State}} {{m0 : Mem}}, {bh}Layout.Placed plan E {pc} listing {wd} → E.Safe →",
                 f"    CodeDet E.code → At E (Layout.pc {pc} listing 0) s → " + (f"CertiFFI.Card.Entry.CallSafety.Claim.Loaded plan E [{reaches}] → " if m.calls else "") + sign_hyp + needs + f"Call E s m0 → Ends model {'base ' if m.anywhere else ''}plan E s m0) : Claim model := by",
                 f"  intro {bin_}plan E s l{'oaded' if m.calls else ''} good det start {sign_arg}{'_ file ' if m.constants else ''}_ x given ys supply ok _ _ {'lent' if m.stack else '_'} apart{link}",
                 *(["  have l := loaded.1"] if m.calls else []),
                 f"  obtain ⟨same, call⟩ := begin_ given supply ok {'file ' if m.constants else ''}{'lent ' if m.stack else ''}apart",
                 f"  obtain ⟨{witnesses}, snap, log, sp, kept, " + ("value, " if m.returns else "") + f"now⟩ := h {ba}l good det start {'loaded.2 ' if m.calls else ''}{sign_arg}{link.lstrip() + ' ' if link else ''}call",
                 *(f"  have p_{a} := {a}_start given" for a in self.starts),
                 "  rw [same] at log",
                 finish + " fun t end_ => ⟨out.g, out.V, ⟨end_.1, end_.2.1, end_.2.2.1.trans sp, trivial, end_.2.2.2.2⟩, kept, " +
                 ("?_, " if m.returns else "trivial, ") + "(fun _ no => nomatch no), by have r := now.rest; rw [same] at r; exact r, ?_, ?_⟩")
        self.rest_of_end(on)

    def finish_vector(self, val, on):
        """`finish` for `WorksVector`. memory_vectors.py refuses calls, tables, a stack and files for any address."""
        m = self.m
        self.put("", "/-! ## 5. The end -/",
                 "/-- What a proof has to show for each call: a run to a return, with the result and the memory that the model gives. The lower halves of v8 to v15",
                 "are as at the call. The statement says nothing about the other parts of the vector registers. -/",
                 f"def Ends (model : {self.model}) (plan : AccessPlan) (E : Env) (s : State) (m0 : Mem) : Prop :=",
                 f"  ∃ (i k : Nat) (u : State) (out : StateSnap), SimdRecord.Log plan E (InAreas (touched s m0)) k s u ∧ {self.endpoint('u')} ∧ atSnap s out u ∧",
                 f"    (Simd.Enabled u ∧ Simd.Frame (Simd.bank s) (Simd.bank u)) ∧ out.sp = s.regs.SP_EL0 ∧ Kept 18 s out.g ∧ {val}Here s m0 {on} out.V",
                 f"theorem claim {{model : {self.model}}} (h : ∀ {{plan : AccessPlan}} {{E : Env}} {{s : State}} {{m0 : Mem}}, Layout.Placed plan E code.pc listing code.width → E.Safe →",
                 "    CodeDet E.code → At E (Layout.pc code.pc listing 0) s → Simd.Enabled s → Call E s m0 → Ends model plan E s m0) : Claim model := by",
                 "  intro plan E s l good det start _ x given ys supply ok _ _ _ apart enabled low lr",
                 "  obtain ⟨same, call⟩ := begin_ given supply ok apart",
                 "  obtain ⟨i, k, u, out, run1, here, ret, snap, vec, sp, kept, " + ("value, " if m.returns else "") + "now⟩ := h l good det start enabled call",
                 *(f"  have p_{a} := {a}_start given" for a in self.starts),
                 "  rw [same] at run1",
                 "  obtain ⟨t, run2, stop, frame, still, done⟩ := SimdRecord.finish (out := ⟨out, Simd.bank u⟩) l good det ret here ⟨snap, rfl, vec.1⟩ run1 low lr (kept 30 (by decide) (by decide)) vec.2 (fun _ h => h)",
                 "  refine ⟨_, t, (fun _ no => nomatch no), run2, stop, frame, still, ?_⟩",
                 "  refine (fun end_ => ⟨out.g, out.V, ⟨end_.1, end_.2.1, end_.2.2.1.trans sp, trivial, end_.2.2.2.2⟩, kept, " +
                 ("?_, " if m.returns else "trivial, ") + "(fun _ no => nomatch no), by have r := now.rest; rw [same] at r; exact r, ?_, ?_⟩ : atSnap s out t → _) done")
        self.rest_of_end(on)

    def rest_of_end(self, on):
        m = self.m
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
        self.put(f"  · obtain {pat_x} := x", "    refine " + (f"⟨{', '.join(blocks)}, trivial⟩" if blocks else "trivial"))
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
        self.put(f"  · obtain {pat_y} := ys", "    exact " + (f"⟨{', '.join(arrays)}, trivial⟩" if arrays else "trivial"), *later)
        used = sorted({(r, b) for _, b, r in m.numbers} | {(self.thing(a).reg, 64) for a in self.starts if not self.thing(a).of})
        self.put("/-- The statement looks at the argument registers and at what the caller gives, not at other registers or at memory. -/",
                 f"theorem named (model : {self.model}) {{s t : State}} (h : ∀ r (_ : r < 8), s.regs.gpr[r] = t.regs.gpr[r]) :",
                 "    value model s = value model t ∧ allowed s = allowed t := by",
                 *(f"  have a{r}_{b} : arg {b} s {r} = arg {b} t {r} := by rw [arg_low s {r} (by decide) (by decide), arg_low t {r} (by decide) (by decide), h {r} (by decide)]"
                   for r, b in used),
                 f"  constructor <;> funext x ys <;> simp only [{', '.join(['value', 'allowed', 'view', 'back', *(a + 'Start' for a in self.starts), *(f'a{r}_{b}' for r, b in used)])}]")


def table_options(tables):
    """The --constant arguments that listing needs for PC-relative addresses."""
    return [f"{t.name}={t.source:#x}:{t.size * t.count}" if isinstance(t.source, int) else t.source for t in tables]


def from_file(elf, function, constants_, calls=()):
    """{name: (address, bytes)}: the constants of the description, read from the program file with the reader of `check`."""
    if not constants_:
        return {}
    from tools.open_door import check, constants, listing, shifted
    data = elf.read_bytes()

    try:
        file, wanted = constants.opened(data), []
        for t in constants_:
            at, size = (t.source, t.size * t.count) if isinstance(t.source, int) else constants.symbol(file, t.source)
            if size != t.size * t.count:
                stop(f"{t.name} has {size} bytes in the program file, and {t.count} entries of {t.size} bytes are {t.size * t.count}")
            wanted.append((t.name, at, size))
        if shifted.movable(data):
            _, pc, words, _ = listing.read(elf, function, table_options(constants_))
            codes = [(function, pc, words)]
        else:
            codes = [(f, *check.function(data, f)) for f in (function, *calls)]
        return {c.name: (c.at, tuple(c.raw)) for c in constants.read(data, wanted, [(f, a, len(w)) for f, a, w in codes])}
    except ValueError as why:
        stop(f"constants: {why}")


def named_in_file(data, description, function):
    """A plain entry in the description names a symbol unless --callee binds it."""
    import struct
    from tools.open_door import naming
    try:
        found, choosers = naming.table(data)
    except (ValueError, IndexError, struct.error):
        return                                  # The readers of the file say why.
    for word, names in (("calls", description.calls), ("assumes", description.assumes)):
        for c in names:
            if c == function and isinstance(function, naming.Named):        # Both would have the folder OpenDoor/NAME.
                stop(f"{word} {c}: that is your own name for the function itself. Choose another one for it")
            if isinstance(c, naming.Named):
                continue
            if c not in choosers and len(found.get(c, ())) != 1:
                how_many = f"{len(found[c])} functions" if c in found else "no function"
                if word == "calls":
                    stop(f"calls {c}: the program has {how_many} of this name. Give the symbol with --callee and use your own name behind `calls`")
                stop(f"assumes {c}: the program has {how_many} of this name. An assumed function needs one unambiguous name")


def example(opts, source, description, vector=False):
    from tools.open_door import memory_example, paths, vectors  # noqa: F401  (paths sets the search path)
    from walk_gen.safety import linked
    asked = {}
    for v in opts.value:
        if not (x := re.fullmatch(r"([\w.]+)=(\d+|0x[0-9a-fA-F]+)", v)):
            stop(f"--value {v}: write it like l.cap=5")
        asked[x[1]] = int(x[2], 0)
    writer = Writer(opts.function, description, source, opts.rules)
    writer.vector = vector
    if any(t.incoming for t in writer.m.structs):
        stop("--example cannot yet place a struct at sp. Write Example.lean by hand")
    writer.loose = frozenset(opts.any_address)
    if writer.loose and (writer.m.assumes or writer.m.constants or writer.m.variables):
        stop("--example with --any-address and assumes, constants or variables is not supported")
    if writer.m.assumes:
        from tools.open_door import memory_ways
        fn, _, writer.assumes = memory_ways.assumed_calls(opts.elf, opts.function, opts.out, writer.m.assumes)
        image = {}
    writer.bytes = from_file(opts.elf, opts.function, writer.m.constants, writer.m.calls)
    if writer.m.variables:
        from tools.open_door import memory_variables
        writer.var_places = memory_variables.from_file(opts.elf, opts.function, writer.m, writer.bytes)
    writer.text()
    if not writer.m.assumes:
        from tools.open_door import memory_ways
        order, _, gone = paths.reached(opts.elf, opts.function, writer.m.calls, opts.never) if writer.m.calls or opts.never else ([], {}, {})
        image = memory_ways._load_fns(opts.elf, [*order, opts.function], vectors.decode if vector else None, frozenset(a for _, a in gone.values()) if opts.never else frozenset(),
                                      tables=table_options(description.constants) if description.anywhere else ())
        fn = image[opts.function]
    target = opts.out / "OpenDoor" / opts.function / "Example.lean"
    if slot := writer.m.indexed:
        i = asked.setdefault(slot.index, 0)
        if i >= slot.count:
            stop(f"{slot.index}: choose an index below {slot.count}")
        writer.thing(slot.target).of = (slot.table, f"slot{i}")
    text = memory_example.write(writer, fn, asked, others=[(c, image[c]) for c in writer.m.calls])
    if slot:
        text = text.replace("namespace Example", f"local instance : Selection := ⟨⟨{i}, by decide⟩⟩\nnamespace Example", 1)
        # `check` asks that the conditions can hold for some slot, so the choice stands inside the statement.
        text = text.replace("theorem Example.can_hold : ¬ ∀ (plan", "theorem Example.can_hold : ¬ ∀ [Selection] (plan", 1)
    target.write_text(text, encoding="utf-8")
    if writer.m.assumes or (writer.m.constants and not writer.m.anywhere) or writer.m.variables:
        print(f"wrote {target}\nIt holds `result`, the certificate, and expects your `model` and `theorem works : {writer.statement}` in Proof.lean, in the namespace OpenDoor.{opts.function}.")
        return
    param = " [Selection]" if slot else ""
    print(f"wrote {target}\nIt expects your `model` and `theorem result{param} : {writer.statement}` in Proof.lean, in the namespace OpenDoor.{opts.function}.")


def assumable(name, m):
    """Refuse a description that can't be assumed. `Assumed.sound` in the library asks for the same; here the message says it in time."""
    if any(t.incoming for t in m.structs):
        stop(f"{name}: an assumed function with arguments at sp is not supported yet")
    if m.calls or m.assumes:
        stop(f"{name}: what is assumed of a function covers all that it calls. Leave out `calls` and `assumes`")
    if any(t.fill for t in m.structs):
        stop(f"{name}: an outStruct of a function that is only assumed is not supported yet")
    if m.position or m.requires:
        stop(f"{name}: `position` and `requires` are not supported for a function that is only assumed")
    if m.arrays:
        stop(f"{name}: an assumed function that gets an array is not supported yet")
    if m.constants:
        stop(f"{name}: `constants` are not supported for a function that is only assumed")
    if m.variables:
        stop(f"{name}: `variables` are not supported for a function that is only assumed")
    held = {t.reg for t in [*m.structs, *m.arrays] if t.reg is not None}
    for n, _, r in m.numbers:
        if r in held:
            stop(f"{name}: x{r} holds both an address and the number {n}. In an assumed function each register has one role")


def assumed(opts, description, source):
    if opts.elf or opts.example or opts.cut:
        stop("--assumed goes without --elf, --example and --cut: nothing is read from the program")
    if not description.structs and not description.arrays:
        stop("no struct and no array. An assumed function that gets only numbers is not supported yet")
    assumable(opts.function, description)
    writer = Writer(opts.function, description, source, opts.rules, assumed=True)
    target = opts.out / "OpenDoor" / opts.function / "Memory.lean"
    text = writer.text()
    target.parent.mkdir(parents=True, exist_ok=True)
    target.write_text(text, encoding="utf-8")
    print(f"wrote {target}\nWrite down what {opts.function} is assumed to do, as a model in OpenDoor/{opts.function}/Model.lean:\n"
          f"module\npublic import OpenDoor.{opts.function}.Memory\n@[expose] public noncomputable section\nnamespace OpenDoor.{opts.function}\ndef model : {writer.model} := fun m ... => ...\nend OpenDoor.{opts.function}\n"
          "Nobody checks it against the program. If it is wrong, the theorem of the caller says nothing.")


def uses_vectors(elf, function, callees=None):
    """The numbers of the instructions of this function that use vector registers."""
    from tools.open_door import check
    return check.uses_vectors(elf.read_bytes(), function, callees=callees)     # None: any function of the file may be called. `paths` asks for their names.


def no_vectors(elf, calls, callees=None):
    """What `Works` says of vector registers does not hold for a function that calls one which writes them."""
    for c in calls:
        try:
            used = uses_vectors(elf, c, callees)
        except SystemExit:      # No such function: `maker` says more about it.
            continue
        if used:
            stop(f"calls {c}: it uses vector registers, first at instruction {used[0]}. With --elf this command can't call such a function yet. "
                 "Without --elf it writes the statement and the rules for the memory, see docs/by-hand/vector-registers.md for the rest by hand")


def main():
    from tools.open_door import cut_long
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("--function", required=True)
    parser.add_argument("--callee", action="append", default=[], help="as for paths, with your own name behind calls")
    parser.add_argument("--memory", required=True, type=pathlib.Path)
    parser.add_argument("--out", required=True, type=pathlib.Path)
    parser.add_argument("--elf", type=pathlib.Path, help="the program: write its ways as theorems about values, too. The file then needs Paths.lean")
    parser.add_argument("--any-address", action="append", default=[], type=int, metavar="N",
                        help="load N may start at any address; give listing and paths the same numbers")
    parser.add_argument("--cut", type=int, action="append", default=[], help="the same cuts as for paths")
    parser.add_argument(cut_long.OPTION, action="store_true", help=cut_long.HELP)
    parser.add_argument("--never", action="append", default=[], metavar="NAME", help="the same names as for paths: the ways to a call of this function are left out, and your proof must show that no run takes them")
    parser.add_argument("--example", action="store_true", help="with --elf: write Example.lean, one call that meets every condition, instead")
    parser.add_argument("--assumed", action="store_true", help="for a function without a proof: write only the words in which another theorem assumes something about it")
    parser.add_argument("--value", action="append", default=[], metavar="l.cap=5", help="with --example: a number in this call")
    parser.add_argument("--rules", default=RULES, help=argparse.SUPPRESS)
    opts = parser.parse_args()
    source = opts.memory.read_text(encoding="utf-8")
    if opts.any_address and not opts.elf:
        parser.error("--any-address needs --elf")
    if opts.cut and not opts.elf:
        parser.error("--cut needs --elf")
    if opts.never and not opts.elf:
        parser.error("--never needs --elf")
    from tools.open_door import listing, naming
    if opts.elf:
        data = opts.elf.read_bytes()
        opts.function = naming.parse(opts.function, "--function")
        if isinstance(opts.function, naming.Named) and not isinstance(opts.function, naming.Span):
            naming.choose(data, opts.function)
        description = read(source)
        opts.function, calls, *_ = naming.bind(data, opts.function, opts.callee, description.calls)
        description.calls[:] = calls
        from tools.open_door import memory_ways, shifted
        movable = shifted.movable(data)
        tables = table_options(description.constants) if movable else []
        if description.constants and (movable != description.anywhere):
            stop("this file has no fixed address: write `anywhere` behind the tables" if movable else "this file has fixed addresses: take `anywhere` away behind the tables")
        if tables and opts.any_address:
            stop("a table with `anywhere` can't be used together with --any-address")
        memory_ways.never_alone(opts.never, description.assumes, movable)
        named_in_file(data, description, opts.function)
        try:
            report, _ = listing.describe(opts.elf, opts.function, asked=tables, selected=calls)
            if memory_until.present(description.arrays):
                memory_until.instructions(report, stop)
            for fn in calls:
                if isinstance(fn, naming.Named):
                    listing.read(opts.elf, fn, selected=calls)
        except ValueError as exc:
            stop(str(exc) + (f". But this command does not take --never for such a file yet. {memory_ways.BY_HAND}" if movable and "with --never" in str(exc) else ""))
        if opts.any_address:
            rows, _ = listing.rows_of(opts.function, listing.read(opts.elf, opts.function)[2])
            try:
                listing.any_address(rows, opts.any_address)
            except ValueError as e:
                parser.error(str(e))
        for line in naming.lines(data, [opts.function, *calls]):
            print(line)
        spans = calls if any(isinstance(c, naming.Span) for c in calls) else None
        no_vectors(opts.elf, calls, spans)
        if tables:
            rows, _ = listing.rows_of(opts.function, listing.read(opts.elf, opts.function, tables)[2])
            if any(listing.is_vector(row) for row in rows):
                stop("`constants` with `anywhere` can't be used in a function that uses vector registers yet")
            vector = False
        else:
            vector = bool(uses_vectors(opts.elf, opts.function, spans))
    else:
        if opts.callee:
            parser.error("--callee needs --elf")
        opts.function = naming.parse(opts.function, "--function")
        description = read(source)
    if opts.example:
        if not opts.elf:
            parser.error("--example needs --elf")
        example(opts, source, description, vector)
        return
    ways = None
    if opts.elf and not opts.assumed:
        opts.cut, more_cuts = cut_long.ask(opts.function, listing.read(opts.elf, opts.function, tables, selected=calls)[2], opts.cut, opts.only_my_cuts)
        if more_cuts:
            print(more_cuts)
    if description.variables:
        from tools.open_door import check
        check.claim_open("CertifiedVars", "`variables`")             # Not every version of check takes such a statement. Then don't write one.
    if opts.assumed:
        assumed(opts, description, source)
        return
    if description.constants and not opts.elf:
        stop("a function with `constants` needs --elf: the claim holds the bytes from the program file")
    if description.variables and not opts.elf:
        stop("a function with `variables` needs --elf: the claim holds the address and size of each variable from the program file")
    if description.assumes and not opts.elf:
        stop("a function that `assumes` another one needs --elf: the claim names the addresses of its calls")
    if opts.elf and vector:
        if opts.never:
            stop("--never does not go together with a function that uses vector registers itself")
        from tools.open_door import memory_vectors
        print(memory_vectors.SCREEN)
        ways = memory_vectors.maker(opts.elf, opts.function, opts.cut)
    elif opts.elf:
        from tools.open_door import memory_ways
        ways = memory_ways.maker(opts.elf, opts.function, opts.cut, opts.out, description.calls, description.assumes, signed=description.signed, anywhere=description.anywhere, never=opts.never, tables=tables)
    try:
        writer = Writer(opts.function, description, source, opts.rules)
        writer.vector = opts.elf is not None and vector
        writer.loose = frozenset(opts.any_address)
        writer.assumes = getattr(ways, "assumes", {})
        writer.bytes = from_file(opts.elf, opts.function, description.constants, description.calls)
        if description.variables:
            from tools.open_door import memory_variables
            writer.var_places = memory_variables.from_file(opts.elf, opts.function, description, writer.bytes)
        text = writer.text(ways)
    except Exception as e:
        if type(e).__name__ != "Gap":
            raise
        stop(f"the ways through the function: {e}\n" + (f"If this comes from a cut that the tools have set: give {cut_long.OPTION} here and to paths\n" if opts.elf and more_cuts else "") + "Without --elf the same command writes the claim and the memory rules alone. They need no ways")
    target = opts.out / "OpenDoor" / opts.function / "Memory.lean"
    target.parent.mkdir(parents=True, exist_ok=True)
    target.write_text(text, encoding="utf-8")
    if description.assumes:
        print(f"wrote {target}\nIt holds the statement `Claim` and rules for its proof. The statement itself is not proved yet, and it ASSUMES something about "
              f"{', '.join(description.assumes)}: the models in " + ", ".join(f"OpenDoor/{c}/Model.lean" for c in description.assumes) + ".\n"
              f"In Proof.lean write the statement in full (it is `Claim model`):\n  theorem works : {writer.statement} := ...")
        return
    if description.variables:
        from tools.open_door import memory_variables
        print(f"wrote {target}\nIt holds the statement `Claim` and rules for its proof. The statement itself is not proved yet.\n"
              f"In Proof.lean write the statement in full (it is `Claim model`):\n  theorem works : {writer.statement} := ...\n"
              f"`check` takes the certificate `CertifiedVars` about it, with {memory_variables.cli_hint(writer)}")
        return
    if description.indexed:
        print(f"wrote {target}\nProve it for every slot:\n  theorem result [Selection] : {writer.statement} := ...")
        return
    if description.constants and not description.anywhere:
        asked = " ".join(f"--constant {t.name if t.source == t.name else f'{t.name}={writer.bytes[t.name][0]:#x}:{t.size * t.count}'}" for t in description.constants)
        callees = "".join(" " + naming.option("--callee", c) for c in description.calls)
        print(f"wrote {target}\nIt holds the statement `Claim` and rules for its proof. The statement itself is not proved yet.\n"
              f"In Proof.lean write the statement in full (it is `Claim model`):\n  theorem works : {writer.statement} := ...\n"
              f"`check` takes the certificate `CertifiedWith` about it, with {asked}{callees}")
        return
    print(f"wrote {target}\nIt holds the statement `Claim` and rules for its proof. The statement itself is not proved yet.\n"
          f"In Proof.lean write the statement in full, because `check` wants to see the code in it (it is `Claim model`):\n"
          f"  theorem result : {writer.statement} := ..." +
          (f"\nand beside it, for the positions that the function writes:\n  theorem position : Within model := within ..." if writer.within else ""))


if __name__ == "__main__":
    main()
