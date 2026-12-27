# SPDX-License-Identifier: Apache-2.0
"""Every premise of a generated statement must be named in the pass message.

The premises come from the `Spec` and `Input` text of the generator and from the
CertiFFI structures they mention, read from their Lean source, and from two
definitions of IsaWitness, read from a copy beside this file. Each is compared
in full, with its ranges, the conditions before an arrow, its sizes and its
registers. A premise that is new or changed has no entry below, so it fails
until someone reads it and names it in the message.

NOT CHECKED:
- Other definitions in IsaWitness, such as S3HypFullG, CfgScope, CycleReadyKept,
  ReadDescDisjoint and NormalLeaf. They hold the processor and system setup. The
  message sends the reader to the guide for it, and the guide's list has to be
  compared with those definitions by hand.
- The meaning of helper names inside a condition, such as Apart, Words, Present,
  addr, lane, dest and InFoot. Their arguments are compared, their bodies are not.
- Whether a phrase explains its condition well. That needs a reader.
"""
from pathlib import Path
from hashlib import sha256
import re
import unittest
from unittest.mock import patch

from ..compose_cases import copy, fill, listing
from . import certification, linked, matrix, test_known_call, typed_spec
from .compose import ENCODINGS
from .test_add_fold import Arrays, forward
from .test_array_fold import sized
from .test_exit_fold import countdown, find
from .test_fixed_fold import pairs
from .test_local_values import LOAD as PICK, MASK, loop, program
from .test_map_fold import compare, walk, xor
from .test_scalar_frame import down, restore, save, up

ROOT = Path(__file__).resolve().parents[3]
CARD = ROOT / "CertiFFI/Card"
# Where each opened name is declared. A generated declaration takes precedence.
LIBRARY = {
    "Placed": "Entry/CallSafety/Layout.lean", "InputAt": "Entry/CallSafety/Table.lean",
    "Input": "Entry/CallSafety/Table.lean", "Env.Safe": "Walk/Region.lean", "At": "Walk/Region.lean",
    "Cursor": "Walk/Cursor.lean", "Ready": "Walk/Ready.lean", "FetchAt": "Walk/Advance.lean",
    "ReadOK": "Walk/OpStep.lean", "WriteOK": "Walk/OpStep.lean", "WriteNormalOK": "Walk/OpStep.lean",
    "StoreAccess": "Walk/Memory.lean",
    "ByteBudget": "Walk/ByteBudget.lean", "StackBudget": "Walk/CalleeFrame.lean"}

# Two opened names are declared in IsaWitness. The gate runs this test without the packages, so their text stands here
# as a copy, and test_copy_is_the_package compares it wherever the package is.
BELOW = Path(__file__).with_name("premises_below.lean.txt")
PACKAGE = ROOT / ".lake/packages/IsaWitness"

HEAD = "layout Demo from image using AAPCS64\n"
WRITTEN = ("map", "overlap", "fixed")
READ = "The array must be readable"
BOUND = "The bound register must hold the element count in all 64 bits, or the end address if the header says endAt"
LOADED = "with exactly the bytes in the file"
PLAN = "a matching access plan"
VALID = "every call that meets the conditions"
SAFE = "Safe requires code in the allowed region"
POINTER = 'read "What a pass means and assumes" in docs/MATRIX.md'
ONCE = "readable by the program at one address only, apart from tagged forms"
TABLES = "hold no page-table entries"
REACHED = "assumes that the code of all of them is in memory exactly as in this program file"
MODEL = None  # Names a model argument. It restricts no caller.

LOW = {"array": "with exclusive end at most 2^55", "values": "with exclusive end at most 2^55",
       "search": "with exclusive end at most 2^55", "table": "end at or below 2^55",
       "record": "full span including padding must end at or below 2^55",
       "map": "The destination, and every source element, must end at or below 2^55",
       "overlap": "four-byte aligned and end at or below 2^55", "fixed": "four-byte aligned and end at or below 2^55"}
ALIGNED = {"array": "aligned to its element size", "values": "aligned to its element size",
           "search": "Each must be aligned to its element size",
           "table": "Every other table must be aligned to its element size",
           "record": "aligned to the largest field size",
           "map": "Each pointer must be aligned to its own element size",
           "overlap": "four-byte aligned", "fixed": "four-byte aligned"}
COUNT = {"array": BOUND, "values": BOUND, "search": BOUND, "map": BOUND,
         "table": "readable at its declared extent", "record": "The count register must hold the number of records",
         "overlap": "The count register must hold the common word count", "fixed": "four initialized read/write words"}
BYTES = {"array": READ, "values": READ, "search": "Every declared array must be readable over its full length",
         "table": "The tables' contents are inputs of the model", "record": "Every declared field must be readable",
         "map": "readable sources", "overlap": "readable source"}
CELLS = {"map": "its old contents if the header says rwArray", "overlap": "Both arrays must be initialized",
         "fixed": "four initialized read/write words"}

WRITABLE = "Every destination byte must be writable"
UNREADABLE = "page tables that EL0 cannot read"
SEEN = "el0ReadPA? s (va + BitVec.ofNat 64 j) = some pa"
# Conditions of every form, each with its phrase.
COMMON = {text: phrase for phrase, texts in {
    LOADED: ["Loaded img plan E",
             "i < t.count ⊢ E.code (pc base t i) (t.words i)", "E.code pc w", "pc.toNat % 4 = 0",
             "codeWord b0 b1 b2 b3 = w", "CodeAtPC (seeReset s) pc b0 b1 b2 b3", "code p v ⊢ FetchAt s p v",
             "LineCert.WordStatic w", "Step.CodeImg (seeReset s) pc 4 img",
             "codeWord (img 0) (img 1) (img 2) (img 3) = w",
             "__FetchInstr (seeReset s).regs._PC (seeReset s) = .ok (.__A64, w) sF"],
    PLAN: ["i < t.count ⊢ plan (pc base t i) = some (t.op i, width i)", "i < t.count ⊢ 0 < width i",
           "i < t.count ⊢ t.ValidAt i"],
    SAFE: ["E.Safe", "E.code p w ⊢ E.region p"],
    # A caller names it in its own bullet, with the code of the called functions (attack-a548 K6).
    ("does not contain the return address", "the return address in X30 lies outside the code of this function"):
        ["E.code p w ⊢ p ≠ E.ret"],
    "It ends at or below 2^55": ["E.code p w ⊢ p.toNat + 4 ≤ 2 ^ 55"],
    "does not overlap the code, also not through a tagged address":
        ["E.code p w, j < 4 ⊢ ¬ TagClosed E.writes (p + BitVec.ofNat 64 j)"],
    "CodeDet requires a unique instruction at each code address": ["CodeDet E.code"],
    VALID: ["At E (site img 0) s", "s.regs._PC = pc", "Cursor E.code s pc w", "Ready s pc w"],
    "Entry requires EL0": ["s.regs.PSTATE.EL = 0#2"],
    "no pending interrupt": ["QuietPend s.regs"],
    # A direct call gives BTYPE = 0 (R3 4d53): the bullet in the message is stronger than the premise.
    "The function is called directly": ["Register.BTypeNext.get (seeReset s).regs = 0#2"],
    "covered only if the first page of the function is not BTI-guarded": ["BranchOk s"],
    "well-formed address translation": ["i < 4 ⊢ Step.FetchBacked (seeReset s) (pc + BitVec.ofNat 64 i)"],
    POINTER: ["IsaWitness.Release.Export.S3Rebuild.Start Rat fullInventory s c acc w f", "CfgScope (seeReset s)", "userP (seeReset s)",
              "S3HypFullG IsaWitness.Release.Export.FormInventory.fullInventory inv (seeReset s) c acc",
              "WitnessedRetry inv (seeReset s) c acc", "S3RunScope real @LandScopeQ357S inv (seeReset s)",
              "S3RetryScope real @LandScopeQ357S inv (seeReset s)", "CycleReadyKept (seeReset s)"],
    "physical addresses of fewer than 56 bits": ["Small s"],
    UNREADABLE: ["IsaWitness.Cycle.Proof.User.Translation.ReadDescDisjoint (seeReset s)"],
    "X30 below 2^55": ["E.ret.toNat < 2^55"],
    "returns to the address in X30": ["s.regs.gpr[30] = E.ret"],
}.items() for text in texts}
# message-4 (R3 067f and 2eb2, boss D3990): these phrases of the old message stand only in the guide's section
# "What a pass means and assumes", in the guide's own words. Every other premise must be named in the message.
GUIDE_ONLY = {
    PLAN: "A **matching access plan** gives the checked operation at each instruction address",
    SAFE: "**Safe** means instruction addresses are in the allowed region",
    "CodeDet requires a unique instruction at each code address":
        "**CodeDet** means each instruction address has only one possible instruction word",
    "Entry requires EL0": "The processor is at EL0 with a well-formed address translation",
    "well-formed address translation": "The processor is at EL0 with a well-formed address translation",
    "no pending interrupt": "No interrupt is pending",
    UNREADABLE: "The program cannot read the page tables, and they share no 4 KiB page with memory it can write",
    "physical addresses of fewer than 56 bits": "Physical addresses have fewer than 56 bits",
    "X30 below 2^55": "The return address is below 2^55"}


def guide_section():
    """The section that CONDITIONS names, with its whitespace made single."""
    text = (ROOT / "docs/MATRIX.md").read_text()
    start = text.index("## What a pass means and assumes")
    end = text.find("\n## ", start + 5)
    return " ".join(text[start:end if end > 0 else None].split())


NORMAL = "j < n ⊢ IsaWitness.Release.Export.ReadReadyView.NormalLeaf (seeReset s₀) (b + BitVec.ofNat 64 j)"
# Conditions of every load and of every store, for the bytes at b or va.
LOAD = {"j < n ⊢ V (b + BitVec.ofNat 64 j) = some (d.extractLsb' (8 * j) 8)": BYTES,
        NORMAL: "No device memory, such as GPU memory, is mapped anywhere in the process", "b.toNat + n ≤ 2 ^ 55": LOW}
# What every written byte needs, for the bytes at b or va.
ALIAS = {
    "WriteNoAlias (seeReset s) b n": ONCE,
    f"x.getLsbD 55 = false, j < n, {SEEN}, el0ReadPA? s x = some pa ⊢ InFoot va n x": ONCE,
    f"j < n, {SEEN}, cfgAt s y = some c, d ∈ (translate c (memOf s) acc y).reads ⊢ ¬ (d ≤ pa ∧ pa < d + 8)": TABLES,
    "x.getLsbD 55 = false, el0ReadPA? s x = some pa, j < n, cfgAt s (va + BitVec.ofNat 64 j) = some c, "
    "d ∈ (translate c (memOf s) acc (va + BitVec.ofNat 64 j)).reads, i < 8 ⊢ pa ≠ d + i": UNREADABLE}
STORE = {
    "WriteOK E s₀ b n": WRITABLE, "StoreAccess s₀ b n": WRITABLE,
    "j < n ⊢ (el0Write? (seeReset s) (b + BitVec.ofNat 64 j)).isSome": WRITABLE,
    NORMAL: "ordinary (non-device) memory", "b.toNat + n ≤ 2^55": LOW,
    "InFoot b n q ⊢ TagClosed E.writes q": "separate from the code"} | ALIAS


def frame_phrase(size, fn=None):
    """matrix.conditions: "The 16 bytes ..." for one function, "For f, the 16 bytes ..." for each of several."""
    return f"{f'For {fn}, the' if fn else 'The'} {size} bytes below SP must be readable and writable"


def stack(size, fn=None):
    """The conditions on the bytes below SP, for a declared frame of this size. `fn` names it among several."""
    use = frame_phrase(size, fn)
    top, aligned = f"at least {size} and at most 2^55", "SP must be a multiple of 16"
    apart, normal = "separate from the code", "ordinary (non-device) memory"
    bottom, slot = f"s.regs.SP_EL0 - BitVec.ofNat 64 {size}", "spBot + BitVec.ofNat 64 (16 * k)"
    return {f"ByteBudget E s ({bottom}) {size}": use, "StackBudget E s p size": use,
            "j < size ⊢ StoreAccess s (p + BitVec.ofNat 64 j) 1": use,
            f"16 * k + 16 ≤ size ⊢ StoreAccess s ({slot}) 16": use,
            "j < size ⊢ NormalLeaf (seeReset s) (spBot + BitVec.ofNat 64 j)": normal,
            "InFoot spBot size q ⊢ TagClosed E.writes q": apart,
            "Mem.Store.isAligned spBot 16 = true": aligned,
            f"16 * k ≤ size ⊢ ({slot} != ArmFull.Functions.Align_bits ({slot}) 16) = false": aligned,
            "s.regs.SP_EL0.toNat % 16 = 0": aligned, f"{size} ≤ s.regs.SP_EL0.toNat": top,
            "s.regs.SP_EL0.toNat ≤ 2^55": top, "spBot.toNat + size ≤ 2 ^ 55": top,
            "j < n ⊢ (el0Write? (seeReset s) (b + BitVec.ofNat 64 j)).isSome": use,
            "b.toNat + n ≤ 2^55": top} | ALIAS


def bits(name):
    return {"U": 64}.get(name) or int(name[1:])


def contracts(header):
    """Each certified name, with the header up to its certify line. A caller comes after its callees."""
    start, *lines = header.split("certify ")
    return [(line.split()[0].removeprefix("Demo."), "certify ".join([start, *lines[:i]]))
            for i, line in enumerate(lines, 1)]


def expected(kind, name, header, several=False):
    """The conditions one certified function may have, each with its phrase. `several`: the message is for several."""
    return COMMON | {f"Layout.Placed plan E img.{name}PC listing width": LOADED} | declared(kind, header, several)


def declared(kind, header, several=False):
    """The conditions on the arguments, written from the certify line and not from the generator."""
    *others, line = header.split("certify ")[1:]
    names = [other.split()[0] for other in others]
    facts = {f"_root_.Check.{name}.Loaded img plan E": REACHED for name in names}
    facts |= {f"Layout.Placed plan E img.{name[5:]}PC listing width": REACHED for name in names}
    if others:
        facts["Linked img plan E"] = REACHED
    if frame := int(re.search(r" frame (\d+) ", line)[1]):
        facts |= stack(frame, line.split()[0].removeprefix("Demo.") if several else None)
    # A caller with an array (call_paths.py) also has the conditions of its array, and the array lies apart.
    if facts and not (kind == "array" and "Array " in line):
        return facts
    if kind == "struct":
        # The premise is a definition of the library, `Claim.All`. `test_struct_premise` below names its parts.
        # The function writes nothing, so a user of the theorem can choose an `E.writes` that is never true.
        return {"E.code p w, j < 4 ⊢ ¬ TagClosed E.writes (p + BitVec.ofNat 64 j)":
                    "The call itself leaves every byte that the program can read as it was",
                "Claim.All s blocks xs": "The caller must supply for t (x0): 0, or the address of 24 readable bytes"}
    reached = facts
    # `sameLength a` takes the length of the first array.
    arrays = [(view, 0 if name == "Row" else bits(name) // 8, f"s.regs.gpr[{reg}]", rule, int(size or 0))
              for view, name, reg, rule, size in
              re.findall(r": (ro|rw|wo)(?:Array|Table) (\w+) @ x(\d+) (?:(length|endAt|fixed) x?(\d+)|sameLength \w+)\)",
                         line)]
    scalars = [(bits(name), f"s.regs.gpr[{reg}]") for name, reg in re.findall(r": (U\d*) @ x(\d+)\)", line)]
    if not arrays:
        return {f"{reg} = a{i}": MODEL for i, (_, reg) in enumerate(scalars)} if kind == "values" else {}
    view, size, base, rule, bound = arrays[0]
    count, limit = f"s.regs.gpr[{bound}]", LOW
    if kind in ("array", "values"):
        name = "a0" if kind == "values" else "xs"
        facts = {f"Input s {name}": BYTES,
                 (f"{count} = addr {base} xs.length" if rule == "endAt" else f"{count}.toNat = xs.length"): COUNT,
                 f"{base}.toNat + {size} * xs.length ≤ 2^55": limit, f"{base}.toNat % {size} = 0": ALIGNED,
                 f"i < xs.length ⊢ ReadOK s (initial s).V (addr {base} i) {size} xs[i]": BYTES}
        if kind == "values":
            facts |= {f"BitVec.setWidth {w} {reg} = a{i}": MODEL for i, (w, reg) in enumerate(scalars, 1)}
        if frame:
            function = line.split()[0].removeprefix("Demo.")
            facts[f"Versions.Apart (s.regs.SP_EL0 - BitVec.ofNat 64 {frame}) {frame} {base} ({size} * xs.length)"] = (
                f"No byte of the array of {function} may lie in those {frame} bytes")
        return reached | facts | LOAD
    if kind == "table":
        table = "CertiFFI.Card.Entry.CallSafety.Table."
        whole = ({f"{table}InputAt s {base} {size} {bound} 1 xs0": "may start at any address"} if bound == 4 else
                 {f"{table}Input s {base} {size} {bound} xs0": BYTES, "InputAt s base size extent size": BYTES})
        return whole | {
            "xs.length = extent": COUNT, "base.toNat + size * extent ≤ 2^55": limit,
            "base.toNat % alignment = 0": ALIGNED,
            "i < xs.length ⊢ ReadOK s (Translate.el0ReadByte? (seeReset s)) (addr base size i) size xs[i]": BYTES,
        } | LOAD
    if kind == "record":
        stride = int(re.search(r"stride (\d+)", header)[1])
        cells = [(int(at), bits(name) // 8) for name, at in re.findall(r": (U\d+) @ (\d+)[,\]]", header)]
        (width, key), = scalars
        return {"Input s xs key": BYTES, f"{count}.toNat = xs.length": COUNT,
                f"{base}.toNat + {stride} * xs.length ≤ 2^55": limit,
                f"{base}.toNat % {max(w for _, w in cells)} = 0": ALIGNED,
                f"{key}.extractLsb' 0 {width} = k": MODEL,
                **{f"i < xs.length ⊢ ReadOK s (initial s).V (addr {base} i{f' + {at}#64' if at else ''}) {w} "
                   f"xs[i].f{at}": BYTES for at, w in cells}} | LOAD
    if kind == "search":
        names = ["xs", "ys"][:len(arrays)]
        facts = {f"Input s {' '.join(names)}": BYTES,
                 (f"{count} = Exit.elem {size} (base0 s) xs.length" if rule == "endAt"
                  else f"{count}.toNat = xs.length"): COUNT}
        if len(arrays) == 2:
            facts["xs.length = ys.length"] = "must both have the number of elements in"
        for i, (name, (_, w, *_)) in enumerate(zip(names, arrays)):
            facts |= {f"(base{i} s).toNat + {w} * xs.length ≤ 2^55": limit, f"(base{i} s).toNat % {w} = 0": ALIGNED,
                      f"i < {name}.length ⊢ ReadOK s (initial s).V (Exit.elem {w} (base{i} s) i) {w} {name}[i]": BYTES}
        return facts | LOAD
    if kind == "fixed":
        whole = size * bound
        return {"FixedLoop.Input E s xs": CELLS, f"xs.length = {bound}": COUNT,
                f"(ptr s).toNat + {whole} ≤ 2^55": limit, f"(ptr s).toNat % {size} = 0": ALIGNED,
                f"Words (initial s).V (ptr s) {size} xs": CELLS,
                f"i + n ≤ {whole}, (n = 4 ∨ n = 8), i % 4 = 0 ⊢ WriteNormalOK E s (ptr s + BitVec.ofNat 64 i) n":
                    WRITABLE} | STORE
    if kind == "overlap":
        return {"WordLoop.Input E s xs": CELLS, f"{count}.toNat = xs.length": COUNT,
                "(dest s).toNat + 4 * xs.length ≤ 2^55": limit, "(source s).toNat + 4 * xs.length ≤ 2^55": limit,
                "(dest s).toNat % 4 = 0": ALIGNED, "(source s).toNat % 4 = 0": ALIGNED,
                "Words (initial s).V (dest s) 4 xs": CELLS, "Present (initial s).V (source s) (4 * xs.length)": BYTES,
                "i < xs.length ⊢ ReadOK s (initial s).V (wordAt (source s) i) 4 d": BYTES,
                "i < xs.length ⊢ WriteNormalOK E s (wordAt (dest s) i) 4": WRITABLE} | LOAD | STORE
    facts = {"MapLoop.Input E s xs": "The entry requires a writable destination",
             (f"{count} = dest s + BitVec.ofNat 64 ({size} * xs.count)" if rule == "endAt"
              else f"{count}.toNat = xs.count"): COUNT,
             f"(dest s).toNat + {size} * xs.count ≤ 2^55": limit, f"(dest s).toNat % {size} = 0": ALIGNED,
             f"i < xs.count ⊢ WriteNormalOK E s (StoreLoop.lane (dest s) {size} i) {size}": WRITABLE} | STORE
    if view == "rw":
        facts[f"StoreLoop.Words (initial s).V (dest s) {size} xs.l0"] = CELLS
    for i, (_, w, *_) in enumerate(arrays[1:], 1):
        apart = (f"StoreLoop.ApartOrSame (dest s) (source{i} s) ({size} * xs.count)" if "disjointOrSame" in line else
                 f"Versions.Apart (dest s) ({size} * xs.count) (source{i} s) ({w} * xs.count)")
        facts |= {apart: "placed as the relations say", f"(source{i} s).toNat % {w} = 0": ALIGNED,
                  f"i < xs.count ⊢ ReadOK s (initial s).V (StoreLoop.lane (source{i} s) {w} i) {w} "
                  f"(xs.l{i}[i]?.getD 0)": BYTES} | LOAD
        if view == "rw":
            facts[f"xs.l{i}.length = xs.count"] = "All arrays have that many elements"
    return facts | {f"{reg}.setWidth {w} = xs.v{i}": MODEL for i, (w, reg) in enumerate(scalars, len(arrays))}


TYPE = re.compile(r"BitVec \d+|Nat|Cfg|Access|Translate\.Cfg|AccessDescriptor")


def split(text, sep):
    """Split outside brackets."""
    depth, parts, start = 0, [], 0
    for i, c in enumerate(text):
        depth += (c in "([{⟨") - (c in ")]}⟩")
        if depth == 0 and text.startswith(sep, i):
            parts.append(text[start:i].strip())
            start = i + len(sep)
    return [*parts, text[start:].strip()]


def flat(text):
    return " ".join(text.split())


def within(text, space):
    """The part of a generated module that belongs to one function."""
    root, name = map(re.escape, space.split(".", 1))
    # A module opens the root first, or names it together with the function.
    return "\n\n".join(m[0] for m in re.finditer(rf"(?ms)^namespace ((?:{root}\.)?{name})$.*?^end \1$", text))


def declaration(name, generated, head=""):
    """The text of one structure or definition, up to the next blank line."""
    pattern = rf"(?m)^(?:structure|def|abbrev) {re.escape(name)}\b"
    own, whole = generated
    generated = within(whole, head[7:].rsplit(".", 1)[0]) if head.startswith("_root_.") else own
    for text in (generated, (CARD / LIBRARY[name]).read_text() if name in LIBRARY else "", BELOW.read_text()):
        if found := re.search(pattern, text):
            return re.split(r"\n\s*\n", text[found.start():])[0]
    return None


def fields(text):
    """Each field type, then each parent. An unknown line is an error, not a gap."""
    head, body = re.split(r"\bwhere\b", text, maxsplit=1)
    found = []
    for line in body.strip("\n").splitlines():
        if re.match(r"  [^\s(){}\[\]:/-][^(){}\[\]:]* : ", line):
            found.append(line.split(" : ", 1)[1])
        elif line.startswith("   ") and found:
            found[-1] += " " + line.strip()
        else:
            raise AssertionError(f"unread structure line: {line!r}")
    parents = re.search(r"\bextends (.*)", flat(head))
    return found + (split(parents[1].removesuffix(": Prop").strip(), ",") if parents else [])


def atoms(prop, generated):
    """Open one premise until only undivided conditions remain.

    Each keeps the ranges and conditions in front of it, as `range ⊢ condition`.
    An opened name is listed with its arguments before the conditions it holds.
    """
    prop, given = flat(prop), []
    while True:
        if re.match(r"[∀∃]", prop):
            # `∀ i < n, P` and `∀ i (h : i < n), P` restrict i. `∀ i : T, P` does not.
            bound, *rest = split(prop[1:].strip(), ",")
            prop = ", ".join(rest)
            given += limits(bound)
        elif prop.startswith("(") and closes(prop):
            prop = prop[1:-1]
        elif len(parts := split(prop, "→")) > 1:
            given.append(parts[0])
            prop = " → ".join(parts[1:])
        else:
            break
    front = ", ".join(given) + " ⊢ " if given else ""
    parts = split(prop, " ∧ ")
    if len(parts) > 1:
        # A quantifier reaches to the end of the conjunction.
        for i, part in enumerate(parts):
            if re.match(r"[∀∃]", part):
                parts[i:] = [" ∧ ".join(parts[i:])]
                break
        return [front + a for part in parts for a in atoms(part, generated)]
    head = prop.split(" ")[0]
    name = "Env.Safe" if prop == "E.Safe" else head.split(".")[-1]
    if re.fullmatch(r"[A-Za-z_][A-Za-z0-9_.]*", head) and (text := declaration(name, generated, head)):
        inner = fields(text) if text.startswith("structure") else [split(flat(text), ":=")[1]]
        return [front + prop, *(a for part in inner for a in atoms(part, generated))]
    return [front + prop]


def limits(bound):
    """The restrictions in a list of bound variables."""
    if found := re.fullmatch(r"\S+ (?:<|∈) .*", bound):
        return [found[0]]
    groups = re.findall(r"\(([^:()]+) : ((?:[^()]|\([^()]*\))+)\)", bound)
    if groups:
        return [kind for _, kind in groups if not TYPE.fullmatch(kind)]
    names, _, kind = bound.partition(" : ")
    if not re.fullmatch(r"[\w₀-₉ ]+", names) or kind and not TYPE.fullmatch(kind):
        raise AssertionError(f"unread variables: {bound}")
    return []


def closes(text):
    """Whether the first bracket ends at the last character."""
    depth = 0
    for i, c in enumerate(text):
        depth += (c == "(") - (c == ")")
        if depth == 0:
            return i == len(text) - 1


def premises(modules, name="f"):
    """All conditions before the promised run in the certified `Spec` of one function, the one with a shape."""
    space = f"Check.Demo.{name}"
    whole = modules["Paths"] + "\n" + modules["Image"]
    image = within(modules["Image"], space)
    spec, = re.findall(r"(?ms)^def Spec [^\n]*\(shape : .*?(?=\n\s*\n|\ntheorem )", image)
    statement = flat(spec).split(":=", 1)[1].split("∀", 1)[1]
    binders, *rest = split(statement, ",")
    # A hypothesis may not hide among the variables.
    types = re.findall(r"\([^:()]+ : ((?:[^()]|\([^()]*\))+)\)", binders)
    if len(types) != binders.count(" : ") or not all(re.fullmatch(
            r"AccessPlan|Env|State|\w+\.Request|Claim\.Ins blocks|BitVec \d+|List (?:Record|\(BitVec \d+\))", t) for t in types):
        raise AssertionError(f"unknown variables: {binders}")
    *given, promise = split(", ".join(rest), "→")
    if not promise.startswith("∃") or "Run E" not in promise:
        raise AssertionError(f"unread conclusion: {promise[:80]}")
    # The frame size and the lowest stack address are names here. Compare what they stand for.
    size = re.search(r"(?m)^def abi : .* (\d+)⟩$", image)
    bottom = re.search(r"(?m)^abbrev bottom \(s : State\) : BitVec 64 := (.*)$", image)
    given = [p.replace("(bottom s)", f"({bottom[1]})") if bottom else p for p in given]
    given = [p.replace("abi.frame", size[1]) if size else p for p in given]
    generated = image + "\n\n" + within(modules["Paths"], space), whole
    return [a for p in given for a in atoms(p, generated)]


def missing(modules, name, text):
    """The conditions of any certified function that are not listed or that the message does not name."""
    kind, header, _ = SHAPES[name]
    bad = []
    several = header.count("certify ") > 1
    for function, lines in contracts(header):
        known = expected(kind, function, lines, several)
        for premise in premises(modules, function):
            phrase = known.get(premise, "")
            if isinstance(phrase, dict):
                phrase = phrase[kind]
            if phrase is MODEL:
                continue
            where, look = (guide_section(), GUIDE_ONLY[phrase]) if phrase in GUIDE_ONLY else (text, phrase)
            if not phrase or not any(one in where for one in (look if isinstance(look, tuple) else (look,))):
                bad.append(premise)
    return list(dict.fromkeys(bad))


def message(name, **more):
    """The pass message for one shape, from a report as matrix.run_case fills it."""
    kind, header, _ = SHAPES[name]
    names = [function for function, _ in contracts(header)]
    size = int(re.search(r" frame (\d+) ", header.split("certify ")[-1])[1])
    apart = [] if len(names) == 1 else [fn for fn, a in typed_spec.interfaces(HEAD + header, strict=True)[1].items()
                                         if getattr(a, "calls", False)]
    return matrix.summary(dict(
        stage="complete", status="pass", layout="Demo", symbol="f", abi=kind, by_hand=kind == "hand",
        structs=matrix.struct_text.record("f", matrix.interfaces_for(HEAD + header, kind)[1]["f"]) if kind == "struct" else {},
        value_array=name == "values over array", calls=len(names) > 1, frames={"f": size} if size else {},
        apart=apart, reaches={"f": [n for n in names if n != "f"]} if len(names) > 1 else {},
        accepted={"certificates": [{"theorem": f"Demo.{n}.certified", "model": n} for n in names],
                  "claims": [f"{n}: compared" for n in names],
                  "interface": [re.sub(r"\s", "", line) for line in header.split("\n") if line.startswith("certify")]},
        **more))


def generate(header, ops, by_hand=False):
    text = HEAD + header
    if isinstance(ops, dict):
        # Several functions, each with its address and words.
        made = test_known_call.KnownCallTests().generate(ops, header)
        return {key: re.sub(r"\bTest\b", "Check", text) for key, text in made.items()}
    rows = listing(*ops, encodings=ENCODINGS) if isinstance(ops[0], tuple) else tuple(ops)
    fn = linked._function("f", 0x80001000, tuple(row.word for row in rows), ())
    with patch.object(linked, "load_image", return_value={"f": fn}):
        return certification.generate(None, text, "Check", by_hand=by_hand)


def modules(name):
    """The generated modules of one shape."""
    kind, header, ops = SHAPES[name]
    return generate(header, ops, by_hand=True) if kind == "hand" else generate(header, ops)


KEEP = " frame 0 keeps abi "
FOLD = KEEP + "loop xs.prefix p => f p models f\n"
FRAMED = " frame 16 keeps abi models f\n"
LOOP = KEEP + "loop (i j) invariant (True) decreases (j) models f\n"
PAIR = "(a : roArray U8 @ x0 length x2) (b : roArray U8 @ x1 length x2)"
UP = [("movz", 1, 0, 0, 0), ("cbz", 1, 4, 1), ("addImm", 1, 0, 0, 1, 0), ("subImm", 1, 1, 1, 1, 0),
      ("jump", -3), ("ret", 30)]
DOUBLED = [("addShift", 0, 0, 0, 0, 0, 0), ("subImm", 1, 1, 1, 1, 0), ("cbnz", 1, -1, 1), ("ret", 30)]
RECORD = [("orr", 1, 0, 0, 0, 31, 3), ("movz", 1, 0, 0, 0), ("cbz", 1, 10, 1),
          ("ldrU", 0, 1, 3, 6), ("subsShift", 0, 0, 2, 0, 6, 31), ("condBranch", 4, 1),
          ("ldrU", 0, 0, 3, 7), ("ldrU", 1, 1, 3, 8), ("madd", 1, 7, 0, 8, 0), ("addImm", 1, 3, 3, 16, 0),
          ("subsImm", 1, 1, 1, 1, 0), ("condBranch", -8, 1), ("ret", 30)]
WIDEN = [("cbz", 1, 5, 2), ("ldrbPost", 1, 1, 8), ("subsImm", 1, 2, 2, 1, 0), ("strPost", 0, 4, 0, 8),
         ("condBranch", -3, 1), ("ret", 30)]
TO_END = [compare(2, 0), ("condBranch", 4, 0), ("strPost", 0, 4, 0, 1), compare(2, 0),
          ("condBranch", -2, 1), ("ret", 30)]
FIND_TO_END = [compare(0, 1), ("condBranch", 7, 0), ("ldrU", 0, 0, 0, 8), ("subsShift", 0, 0, 2, 0, 8, 31),
               ("condBranch", 5, 0), ("addImm", 1, 0, 0, 4, 0), compare(0, 1), ("condBranch", -5, 1),
               ("ret", 30), ("ret", 30)]


def ending(ops, null):
    """Two returns: the first after a full scan, the second for an element that was found."""
    return [*ops, *([("movz", 1, 0, 0, 0)] if null else [("nop",)]), ("ret", 30), ("ret", 30)]


def find_word(null):
    """The first word equal to W2 among X1 words."""
    return ending([("cbz", 1, 7, 1), ("ldrU", 0, 0, 0, 8), ("subsShift", 0, 0, 2, 0, 8, 31), ("condBranch", 6, 0),
                   ("addImm", 1, 0, 0, 4, 0), ("subsImm", 1, 1, 1, 1, 0), ("condBranch", -5, 1)], null)


def find_difference(null):
    """The first place where two arrays of X2 words differ."""
    return ending([("cbz", 1, 9, 2), ("ldrU", 0, 0, 0, 8), ("ldrU", 0, 0, 1, 9), ("subsShift", 0, 0, 9, 0, 8, 31),
                   ("condBranch", 7, 1), ("addImm", 1, 0, 0, 4, 0), ("addImm", 1, 1, 1, 4, 0),
                   ("subsImm", 1, 2, 2, 1, 0), ("condBranch", -7, 1)], null)


FIND_OR_NULL = ending([compare(0, 1), ("condBranch", 7, 0), ("ldrU", 0, 0, 0, 8), ("subsShift", 0, 0, 2, 0, 8, 31),
                       ("condBranch", 6, 0), ("addImm", 1, 0, 0, 4, 0), compare(0, 1), ("condBranch", -5, 1)], True)
COMPARED = [("movz", 1, 0, 0, 0), ("cbz", 1, 6, 5), ("ldrPost", 1, 8, 3, 4), ("subsShift", 1, 0, 6, 0, 4, 31),
            ("csinc", 1, 0, 1, 0, 0), ("subsImm", 1, 5, 5, 1, 0), ("condBranch", -4, 1), ("ret", 30)]
SPILL = [down, ("addShift", 1, 0, 1, 0, 0, 0), ("strU", 1, 1, 31, 0), ("movz", 1, 0, 7, 0),
         ("ldrU", 1, 1, 31, 0), up, ("ret", 30)]
CALLS = test_known_call.KnownCallTests.NESTED
CALLS = {"bump": CALLS["bump"], "thrice": CALLS["thrice"], "f": CALLS["again"]}
# some_total of example/w2-O2.elf: `if (n == 0) return 7; return total(a, n) + 1;`. Words as in SomeTotal.lean.
# `total` (at 0x1000110) folds its array. f (at 0x140) has a CBZ around a BL to it and a frame of 16 bytes on one path.
TOTAL = (0x1000110, (0xB4000121, 0xAA0003E2, 0xD2800000, 0x8B010C43, 0xF8408441, 0x8B010000, 0xEB03005F, 0x54FFFFA1,
                    0xD65F03C0, 0xD2800000, 0xD65F03C0))
SOME_TOTAL = {"total": TOTAL, "f": (0x1000140, (0xB40000E1, 0xA9BF7BFD, 0x910003FD, 0x97FFFFF1, 0x91000400, 0xA8C17BFD,
                                              0xD65F03C0, 0xD28000E0, 0xD65F03C0))}
ONE_ARRAY = "(xs : roArray U @ x0 length x1) returns x0"
PAIR_OF_WORDS = "certify Demo.f (x : U @ x0) (y : U @ x1) returns x0" + KEEP + "models f\n"


def selects(n):
    """Add one to X1 for each of n limits below X0, and return it."""
    return [op for k in range(n) for op in (("subsImm", 1, 31, 0, k + 1, 0), ("csinc", 1, 1, 8, 1, 1))] + [
        ("orr", 1, 0, 1, 0, 31, 0), ("ret", 30)]


# name: (form, certify line, listing)
SHAPES = {
    "scalar": ("scalar", "certify Demo.f (x : U @ x0) returns x0" + KEEP + "models f\n",
               [("addImm", 1, 0, 0, 1, 0), ("ret", 30)]),
    "two scalars": ("scalar", "certify Demo.f (x : U @ x2) (y : U @ x0) returns x0" + KEEP + "models f\n",
                    [("subShift", 1, 0, 0, 0, 2, 0), ("ret", 30)]),
    "several branches": ("scalar", "certify Demo.f (x : U @ x0) (y : U @ x1) returns x0" + KEEP + "models f\n",
                         [("cbz", 1, 4, 0), ("tbnz", 0, 3, 3, 1), ("addImm", 1, 0, 0, 1, 0), ("ret", 30),
                          ("addImm", 1, 0, 1, 2, 0), ("ret", 30)]),
    "branch and selects": ("scalar", PAIR_OF_WORDS, [("cbz", 1, 2, 0), ("addImm", 1, 1, 1, 5, 0), *selects(3)]),
    "selects": ("scalar", PAIR_OF_WORDS, selects(4)),
    "saved pair": ("scalar", "certify Demo.f (x : U @ x0) returns x0" + FRAMED, [save, restore, ("ret", 30)]),
    "spill": ("scalar", "certify Demo.f (x : U @ x0) (y : U @ x1) returns x0" + FRAMED, SPILL),
    "stack lookup": ("scalar", "certify Demo.f (x : U @ x0) (y : U @ x1) returns x0" + FRAMED,
                     program(*loop(), MASK, PICK)[0]),
    "tail calls": ("scalar", "".join(f"certify Demo.{name} (x : U @ x0){more} returns x0" + KEEP + "models f\n"
                                     for name, more in (("bump", ""), ("thrice", ""), ("f", " (y : U @ x1)"))), CALLS),
    # call_paths.py. With several functions matrix.run_case reads no form (matrix.py:1833): abi "array".
    "branching caller": ("array", f"certify Demo.total {ONE_ARRAY}" + FOLD.replace("f p", "total p")
                         .replace("models f", "models total") + f"certify Demo.f {ONE_ARRAY}" + FRAMED, SOME_TOTAL),
    "array": ("array", "certify Demo.f (xs : roArray U @ x0 length x1) returns x0" + FOLD,
              sized(8, False, False).rows),
    "array to end": ("array", "certify Demo.f (xs : roArray U32 @ x0 endAt x1) returns x0" + FOLD,
                     sized(4, True, True).rows),
    "array and scalar": ("array", "certify Demo.f (xs : roArray U @ x3 length x5) (v : U @ x6) returns x0"
                         + FOLD.replace("f p", "f p v"), COMPARED),
    "values": ("values", "certify Demo.f (x : U @ x1) returns x0" + LOOP, UP),
    "values over array": ("values", "certify Demo.f (xs : roArray U32 @ x0 length x1) (k : U32 @ x2) returns x0"
                          + LOOP, UP),
    "table": ("table", "certify Demo.f (t : roTable U @ x0 fixed 256) (x : U @ x1) returns x0" + KEEP + "models f\n",
              [("andImm", 1, 1, 0, 7, 1, 2), ("ldrReg", 1, 2, 3, 1, 0, 0), ("ret", 30)]),
    "table at any address": ("table", "certify Demo.f (t : roTable U @ x0 fixed 4) returns x0" + KEEP + "models f\n",
                             [("ldrU", 1, 0, 0, 0), ("ret", 30)]),
    "record": ("record", "  record Row stride 16 [scale : U32 @ 0, tag : U32 @ 4, value : U64 @ 8]\n"
               "certify Demo.f (rows : roArray Row @ x0 length x1) (k : U32 @ x2) returns x0" + KEEP + "models f\n",
               RECORD),
    "struct": ("struct", "  struct Token size 24 [kind : U8 @ 0, len : U32 @ 4, pos : U64 @ 8, line : U16 @ 16]\n"
               "certify Demo.f (t : roStruct Token @ x0 or null) returns U32 @ x0" + KEEP + "models f\n",
               [("cbz", 1, 3, 0), ("ldrU", 0, 1, 0, 0), ("ret", 30), ("ret", 30)]),
    "search": ("search", "certify Demo.f " + PAIR + " returns U32 @ x0" + KEEP + "models f\n", countdown()),
    "search with key": ("search", "certify Demo.f (a : roArray U8 @ x0 length x1) (k : U8 @ x2) returns x0"
                        + KEEP + "models f\n", find()),
    "search to end": ("search", "certify Demo.f (a : roArray U32 @ x0 endAt x1) (k : U32 @ x2) returns ptr a @ x0"
                      + KEEP + "models f\n", FIND_TO_END),
    "search to end or null": ("search", "certify Demo.f (a : roArray U32 @ x0 endAt x1) (k : U32 @ x2) "
                              "returns ptr a @ x0 or null" + KEEP + "models f\n", FIND_OR_NULL),
    "search for place": ("search", "certify Demo.f (a : roArray U32 @ x0 length x1) (k : U32 @ x2) returns ptr a @ x0"
                         + KEEP + "models f\n", find_word(False)),
    "search for place or null": ("search", "certify Demo.f (a : roArray U32 @ x0 length x1) (k : U32 @ x2) "
                                 "returns ptr a @ x0 or null" + KEEP + "models f\n", find_word(True)),
    "search in two of one length": ("search", "certify Demo.f (a : roArray U32 @ x0 length x2) "
                                   "(b : roArray U32 @ x1 sameLength a) returns ptr a @ x0" + KEEP + "models f\n",
                                   find_difference(False)),
    "search in two": ("search", "certify Demo.f (a : roArray U32 @ x0 length x2) (b : roArray U32 @ x1 length x2) "
                      "returns ptr a @ x0" + KEEP + "models f\n", find_difference(False)),
    "search in second or null": ("search", "certify Demo.f (a : roArray U32 @ x1 length x2) "
                                 "(b : roArray U32 @ x0 length x2) returns ptr b @ x0 or null" + KEEP + "models f\n",
                                 find_difference(True)),
    "fill": ("map", "certify Demo.f (d : woArray U8 @ x4 length x7) (v : U8 @ x3) returns ptr d @ x4"
             + KEEP + "models f\n", fill()),
    "fill to end": ("map", "certify Demo.f (d : woArray U32 @ x0 endAt x2) (v : U32 @ x1) returns void"
                    + KEEP + "models f\n", TO_END),
    "copy": ("map", "certify Demo.f (d : woArray U8 @ x7 length x3) (s : roArray U8 @ x6 length x3) "
             "returns ptr d @ x7 disjoint d s" + KEEP + "models f\n", copy()),
    "update": ("map", "certify Demo.f (d : rwArray U32 @ x0 length x1) returns void" + KEEP + "models f\n",
               walk(lambda x: ("addImm", 0, x, x, 7, 0))),
    "combine": ("map", "certify Demo.f (d : rwArray U8 @ x0 length x2) (s : roArray U8 @ x1 length x2) "
                "returns void disjoint d s" + KEEP + "models f\n", xor()),
    "combine in place": ("map", "certify Demo.f (d : rwArray U8 @ x0 length x2) (s : roArray U8 @ x1 length x2) "
                         "returns void disjointOrSame d s" + KEEP + "models f\n", xor()),
    "mixed widths": ("map", "certify Demo.f (d : woArray U32 @ x0 length x2) (s : roArray U8 @ x1 length x2) "
                     "returns void disjoint d s" + KEEP + "models f\n", WIDEN),
    "overlap": ("overlap", "certify Demo.f (d : rwArray U32 @ x0 length x2) (s : roArray U32 @ x1 length x2) "
                "returns void overlap d s" + KEEP + "models f\n", forward(Arrays(0, 1, 2))),
    "fixed": ("fixed", "certify Demo.f (d : rwArray U32 @ x6 fixed 4) returns void" + KEEP + "models f\n",
              [*pairs(6), ("ret", 30)]),
    # With --by-hand. The loop has no line in the header.
    "by hand": ("hand", "certify Demo.f (x : U @ x0) (n : U @ x1) returns x0" + KEEP + "models f\n", DOUBLED),
}


class PremiseTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.made = {name: modules(name) for name in SHAPES}

    def test_every_premise_is_named(self):
        for name, (kind, header, _) in SHAPES.items():
            with self.subTest(shape=name):
                # The branching caller has no form of its own: with several functions matrix.run_case reads no form
                # (matrix.py:1833), and certification.form would take the source for a search.
                if name != "branching caller":
                    self.assertEqual(matrix.form(HEAD + header) or kind, kind)
                self.assertEqual(missing(self.made[name], name, message(name)), [],
                                 "Read each premise, name it in matrix._summary and docs/MATRIX.md, "
                                 "then list its exact text here with that phrase.")

    def test_statement_text_with_selects(self):
        """The statement that was published before the block proofs, letter by letter."""
        branch = "def branchTaken (x0 _x1 : BitVec 64) : Bool :=\n  decide (x0 = 0#64)\n\n"
        count = "abbrev steps (s : State) : Nat := if branchTaken s.regs.gpr[0] s.regs.gpr[1] then 9 else 10"
        for shape, prelude, total, steps in (("branch and selects", branch, count, "(steps s)"),
                                             ("selects", "", "abbrev steps : Nat := 10", "steps")):
            text = generate(*SHAPES[shape][1:])["Image"]
            text = text[text.index("def abi "):]
            self.assertTrue(text.startswith(f"""def abi : Certify.MultiShape := ⟨[0, 1], 0, 0⟩

{prelude}{total}

def Same (s : State) (g : Vector (BitVec 64) 31) : Prop :=
  ∀ j (hj : j < 31), 2 ≤ j → g[j] = s.regs.gpr[j]

def Done (s : State) (acc : BitVec 64) (u : State) : Prop :=
  ∃ g : Vector (BitVec 64) 31, atState s g s.regs.SP_EL0 none (initial s).V u ∧
    Same s g ∧ g[0] = acc

def Spec (img : Image) (shape : Certify.MultiShape) (f : BitVec 64 → BitVec 64 → BitVec 64) : Prop :=
  shape = abi ∧ ∀ (plan : AccessPlan) (E : Env) (s : State),
    Loaded img plan E → E.Safe → CodeDet E.code → At E (site img 0) s →
    E.ret.toNat < 2^55 → s.regs.gpr[30] = E.ret →
    ∃ dst, Run E {steps} s dst ∧ Recorded plan E (fun _ => False) {steps} s dst ∧
      dst.regs._PC = E.ret ∧ Done s (f s.regs.gpr[0] s.regs.gpr[1]) dst

"""), text[:1800])

    def test_statements_before_the_block_proofs(self):
        """Statement and count of 27 shapes with zero to eight selects, as they were before the block proofs."""
        end = selects(0)
        texts = []
        for n in range(9):
            steps = selects(n)[:-2]
            for ops in ([*steps, *end], [("cbz", 1, 2, 0), ("addImm", 1, 1, 1, 5, 0), *steps, *end],
                        [("subsImm", 1, 31, 0, 7, 0), ("condBranch", 2*n + 2, 8), *steps, ("addImm", 1, 1, 1, 5, 0), *end]):
                text = generate(PAIR_OF_WORDS, ops)["Image"]
                spec = text[text.index("def abi "):]
                proved = text[text.index("theorem prove "):]
                texts += [spec[:spec.index("\n\n", spec.index("def Spec "))], proved[:proved.index(":= by")]]
        self.assertEqual(sha256("\n".join(texts).encode()).hexdigest(),
                         "cfcc9236da81dcb771856dc6ea847c1b1b75d4ee4cd56c9effc40928137a3665")

    def test_copy_is_the_package(self):
        """The copied definitions are the text of the package. The gate has no package, so there this test skips itself."""
        parts = re.split(r"(?m)^-- (\S+)\n", BELOW.read_text())[1:]
        for file, text in zip(parts[::2], parts[1::2]):
            name = re.match(r"(?:structure|def|abbrev) (\w+)", text)[1]
            self.assertNotIn(name, LIBRARY)
            if not (PACKAGE / file).exists():
                self.skipTest("build CertiFFI.Card.Rules.Release.Export.KitMemDefs first")   # that fetches the package
            source = (PACKAGE / file).read_text()
            found = re.search(rf"(?m)^(?:structure|def|abbrev) {name}\b", source)
            self.assertEqual(re.split(r"\n\s*\n", source[found.start():])[0], text.strip("\n"), name)

    def test_every_listed_premise_exists(self):
        for name, (kind, header, _) in SHAPES.items():
            with self.subTest(shape=name):
                for function, lines in contracts(header):
                    self.assertEqual(expected(kind, function, lines).keys()
                                     - set(premises(self.made[name], function)), set(), function)

    def test_stronger_premise_fails(self):
        """A longer range, a larger size or a dropped condition asks more of the caller."""
        read, write = "read1 : ∀ i < xs.count", "write : ∀ i < xs.count"
        changes = [
            ("copy", read, read + " + 100"), ("copy", write, write + " + 100"),
            ("copy", "(dest s) (1 * xs.count) (source1 s) (1 * xs.count)", "(dest s) 4096 (source1 s) 4096"),
            ("array", "read : ∀ i (hi : i < xs.length)", "read : ∀ i (hi : i < xs.length + 1)"),
            ("array", "(addr s.regs.gpr[0] i) 8 xs[i]", "(addr s.regs.gpr[0] i) 16 xs[i]"),
            ("fill", "(StoreLoop.lane (dest s) 1 i) 1", "(StoreLoop.lane (dest s) 1 i) 2"),
            ("fixed", "i % 4 = 0 →\n    WriteNormalOK", "\n    WriteNormalOK"),
            ("mixed widths", "(source1 s).toNat % 1 = 0", "(source1 s).toNat % 4 = 0"),
            ("search", "gpr[2].toNat = xs.length", "gpr[3].toNat = xs.length"),
            ("overlap", "(dest s).toNat + 4 * xs.length ≤ 2^55", "(dest s).toNat + 4 * xs.length ≤ 2^54"),
            ("array", "s.regs.gpr[0].toNat % 8 = 0", "s.regs.gpr[0].toNat % 4096 = 0"),
            ("array to end", "s.regs.gpr[0].toNat % 4 = 0", "s.regs.gpr[0].toNat % 64 = 0"),
            ("overlap", "(dest s).toNat % 4 = 0", "(dest s).toNat % 16 = 0"),
            ("fixed", "(ptr s).toNat % 4 = 0", "(ptr s).toNat % 16 = 0"),
            ("array", "s.regs.gpr[0].toNat + 8 * xs.length ≤ 2^55", "s.regs.gpr[0].toNat + 64 * xs.length ≤ 2^55"),
            ("array", "E.ret.toNat < 2^55 →", "E.ret.toNat < 2^55 → xs.length = 7 →"),
            ("array", "E.ret.toNat < 2^55 →", "E.ret.toNat < 2^55 → s.regs.gpr[9].toNat % 4096 = 0 →"),
            ("two scalars", "E.ret.toNat < 2^55 →", "E.ret.toNat < 2^55 → s.regs.gpr[9] = k →"),
            ("spill", "s.regs.SP_EL0.toNat ≤ 2^55", "s.regs.SP_EL0.toNat ≤ 2^54"),
            ("spill", "s.regs.SP_EL0.toNat % 16 = 0", "s.regs.SP_EL0.toNat % 32 = 0"),
            ("spill", "(abi.frame ≤ s.regs", "(4096 ≤ s.regs"),
            ("spill", "ByteBudget E s (bottom s) abi.frame", "ByteBudget E s (bottom s) 4096"),
            ("branching caller", "s.regs.gpr[0] (8 * xs.length) →", "s.regs.gpr[0] (16 * xs.length) →"),
            ("tail calls", "    Loaded img plan E ∧", "    Loaded img plan E ∧ E.ret = 0#64 ∧"),
            ("tail calls", "    Loaded img plan E ∧",
             "    Loaded img plan E ∧ _root_.Check.Demo.g.Loaded img plan E ∧")]
        for name, old, new in changes:
            with self.subTest(shape=name, new=new):
                made, kind = self.made[name], SHAPES[name][0]
                self.assertIn(old, made["Image"])
                changed = {**made, "Image": made["Image"].replace(old, new)}
                self.assertEqual(len(missing(changed, name, message(name))), 1)

    def test_larger_frame_fails(self):
        """The message names the declared size, so the statement may not use another one."""
        for name in ("saved pair", "spill", "stack lookup"):
            made = self.made[name]
            image, count = re.subn(r"(?m)^(def abi : .*), 16⟩$", r"\1, 32⟩", made["Image"])
            with self.subTest(shape=name):
                self.assertEqual(count, 1)
                self.assertEqual(missing({**made, "Image": image}, name, message(name)),
                                 ["ByteBudget E s (s.regs.SP_EL0 - BitVec.ofNat 64 32) 32",
                                  "32 ≤ s.regs.SP_EL0.toNat"])

    def test_every_statement_is_covered(self):
        """A new form, or a new module that states a contract, needs a shape above."""
        here = Path(__file__).parent
        readers = [(here / f).read_text().split("def form(")[1].split("\ndef ")[0]
                   for f in ("certification.py", "write_spec.py")]
        forms = set(re.findall(r'return "(\w+)"', "".join(readers)))
        forms |= {"overlap", "fixed", "search", "array", "scalar", "hand"}
        self.assertEqual({kind for kind, _, _ in SHAPES.values()}, forms)
        self.assertEqual({p.name for p in here.glob("*.py")
                          if not p.name.startswith("test_") and "def Spec (img" in p.read_text()},
                         {"typed_spec.py", "value_spec.py", "table_spec.py", "record_spec.py", "exit_fold.py",
                          "map_fold.py", "add_fold.py", "fixed_fold.py", "known_call.py", "call_paths.py", "struct_flow.py",
                          "hand.py"})

    def test_new_premise_fails(self):
        extra = "s.regs.gpr[5] = 0#64"
        for name in SHAPES:
            text = message(name)
            made = self.made[name]
            image = re.sub(r"(At E \(site img 0\) s →)", rf"\1 {extra} →", made["Image"])
            with self.subTest(shape=name, place="Spec"):
                self.assertEqual(missing({**made, "Image": image}, name, text), [extra])
            image, count = re.subn(r"(structure Input .* where\n)", rf"\1  extra : {extra}\n", made["Image"])
            if count:
                with self.subTest(shape=name, place="Input"):
                    self.assertEqual(missing({**made, "Image": image}, name, text), [extra])
        # The message speaks for every certified function, so each statement is read.
        made = self.made["tail calls"]
        for function in ("bump", "thrice", "f"):
            space = f"Check.Demo.{function}"
            own = within(made["Image"], space)
            changed = own.replace("At E (site img 0) s →", f"At E (site img 0) s → {extra} →")
            with self.subTest(function=function):
                self.assertNotEqual(own, changed)
                image = made["Image"].replace(own, changed)
                self.assertEqual(missing({**made, "Image": image}, "tail calls", message("tail calls")), [extra])
        # A library structure counts as well.
        source = (CARD / LIBRARY["StoreAccess"]).read_text()
        self.assertIn(" where\n  alias :", source)
        changed = source.replace(" where\n  alias :", f" where\n  extra : {extra}\n  alias :")
        read = Path.read_text
        with patch.object(Path, "read_text",
                          lambda p, *a, **k: changed if p.name == "Memory.lean" else read(p, *a, **k)):
            self.assertEqual(missing(self.made["fill"], "fill", message("fill")), [extra])

    def test_struct_premise(self):
        """What the library demands for one struct. A new field of `BlockGiven` needs a phrase here."""
        file = CARD / "Entry/CallSafety/StructClaim.lean"
        if not file.is_file():
            self.skipTest("StructClaim.lean is not in the tree")
        found = fields(re.search(r"(?ms)^structure BlockGiven .*?(?=\n\n)", file.read_text())[0])
        phrases = {"arg 64 s b.reg ≠ 0": "For 0 the model gets none",
                   "(arg 64 s b.reg).toNat % b.align = 0": "a multiple of 8",
                   "Access.ReadGrant s (arg 64 s b.reg) b.size": "24 readable bytes of ordinary memory",
                   "Holds (memory s) (arg 64 s b.reg) b.parts x": "kind 0, len 4-7, pos 8-15, line 16-17."}
        self.assertEqual(set(found), set(phrases))
        for phrase in phrases.values():
            self.assertIn(phrase, message("struct"))

    def test_only_structs_leave_memory_unchanged(self):
        """Other forms may write to an array or to the stack. Only `ReadsBlocks` fixes all of the memory."""
        for name, (kind, _, _) in SHAPES.items():
            with self.subTest(shape=name):
                self.assertEqual(matrix.struct_text.UNCHANGED in message(name), kind == "struct")

    def test_every_form_says_that_it_rests_on_a_proof(self):
        """After pass 2, once, in the message of every form. After pass 1 never."""
        summary, more = matrix.summary, dict(proof_size=dict(lines=2, theorems=0))
        for name in SHAPES:
            for attempt in (1, 2):
                with self.subTest(shape=name, attempt=attempt), patch.object(
                        matrix, "summary", lambda report: summary(report | more | dict(attempt=attempt))):
                    self.assertEqual(message(name).count("This pass rests on a proof in the author file. This proof has 2 lines after `by`."),
                                     attempt - 1)

    def test_lost_phrase_fails(self):
        for name, (kind, header, _) in SHAPES.items():
            text = message(name)
            framed, calls = FRAMED in header, header.count("certify ") > 1
            phrases = [POINTER, VALID]
            phrases += [ONCE, TABLES] if kind in WRITTEN or framed else []
            phrases += ["SP must be a multiple of 16", "at least 16 and at most 2^55", "separate from the code",
                        frame_phrase(16, "f" if calls else None)] if framed else []
            phrases += [REACHED] if calls else []
            for phrase in phrases:
                with self.subTest(shape=name, phrase=phrase):
                    self.assertIn(phrase, text)
                    self.assertTrue(missing(self.made[name], name, text.replace(phrase, "")))
            if kind not in WRITTEN and not framed:
                self.assertNotIn(ONCE, text)

    def test_lost_phrase_of_branching_caller_fails(self):
        """The array of a caller and its lent stack bytes: each phrase is needed."""
        name = "branching caller"
        text = message(name)
        for phrase, premise in (("No byte of the array of f may lie in those 16 bytes",
                                 "Versions.Apart (s.regs.SP_EL0 - BitVec.ofNat 64 16) 16 s.regs.gpr[0] (8 * xs.length)"),
                                (READ, "Input s xs")):
            with self.subTest(phrase=phrase):
                self.assertEqual(text.count(phrase), 1)
                self.assertIn(premise, missing(self.made[name], name, text.replace(phrase, "")))

    def test_guide_has_the_section_of_conditions(self):
        self.assertIn(f"read {matrix.SECTION} in docs/MATRIX.md", matrix.UNCHECKED)
        self.assertIn(f"## {matrix.SECTION.strip(chr(34))}", (ROOT / "docs/MATRIX.md").read_text())

    def test_each_guide_phrase_stands_in_the_section(self):
        """The fixed list keeps its mesh: each phrase once in the section, and a premise whose phrase is lost there
        is reported."""
        section = guide_section()
        for old, phrase in GUIDE_ONLY.items():
            with self.subTest(phrase=phrase):
                self.assertEqual(section.count(phrase), 1)
        name = "scalar"
        lost = GUIDE_ONLY["no pending interrupt"]
        with patch(f"{__name__}.guide_section", lambda: section.replace(lost, "")):
            self.assertEqual(missing(self.made[name], name, message(name)), ["QuietPend s.regs"])


if __name__ == "__main__":
    unittest.main()


class TimeTests(unittest.TestCase):
    """D4008 (B1): the line on time stands in every pass, whatever the form: a key comparison can leave early."""

    def test_every_form(self):
        self.assertEqual(len({kind for kind, _, _ in SHAPES.values()}), 11)
        for name in SHAPES:
            plain = message(name)
            interrupted = message(name, interrupted=dict(symbols=["f"], missing={}))
            for text in (plain, interrupted):
                with self.subTest(name, interrupted=text is interrupted):
                    self.assertEqual(text.count(matrix.TIME), 1)
                    self.assertLess(text.index(matrix.TIME), text.index("WHAT IS PROVED"))


PASSES = dict(stage="complete", status="pass", layout="Demo", symbol="f")


class NineTests(unittest.TestCase):
    """D3990, D4023: only these nine conditions stand in the guide alone; any other must be named in the message."""

    def test_the_list_is_fixed(self):
        self.assertEqual(set(GUIDE_ONLY), {
            PLAN, SAFE, "CodeDet requires a unique instruction at each code address", "Entry requires EL0",
            "well-formed address translation", "no pending interrupt", UNREADABLE,
            "physical addresses of fewer than 56 bits", "X30 below 2^55"})
