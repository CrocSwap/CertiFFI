# SPDX-License-Identifier: Apache-2.0
"""Read declared functions from a single linked little-endian AArch64 image."""
from dataclasses import dataclass
from pathlib import Path
import re
import struct

from ..encodings import Row, decode, require
from ..render import cases, operand
from . import flags, loader
from .transfer import memory


@dataclass(frozen=True)
class Function:
    name: str
    pc: int
    words: tuple[int, ...]
    rows: tuple[Row, ...]
    widths: tuple[int, ...]
    calls: tuple = ()


def _ident(name):
    require(isinstance(name, str) and name != "_" and re.fullmatch(r"[A-Za-z_][A-Za-z0-9_]*", name),
            f"unsupported identifier {name!r}")
    return name


def _slice(data, start, size):
    require(start + size <= len(data), "truncated ELF range")
    return data[start:start + size]


def _tables(data, loader_read=False):
    """Sections and load segments. `loader_read`: the caller has read all that the loader writes in this file (tools/open_door/constants.py, `Fixed`). Only
    tools/open_door says so. The tool for certificates takes no file that needs the loader."""
    require(data[:7] == b"\x7fELF\x02\x01\x01", "expected little-endian ELF64")
    header = struct.unpack("<HHIQQQIHHHHHH", _slice(data, 16, 48))
    typ, machine, version, _, ph, sh, _, ehsize, ps, pn, ss, sn, _ = header
    require((typ, machine, version) == (2, 183, 1), "expected linked AArch64 executable")
    require((ehsize, ps, ss) == (64, 56, 64) and pn and sn, "invalid ELF tables")
    sections = list(struct.iter_unpack("<IIQQQQIIQQ", _slice(data, sh, ss * sn)))
    segments = []
    for kind, flags, off, va, _, size, memsz, align in struct.iter_unpack(
            "<IIQQQQQQ", _slice(data, ph, ps * pn)):
        require(loader_read or kind not in (2, 3), "expected static ELF without runtime relocation")
        if kind == 1:
            # A segment with no bytes in the file, only variables that start as 0: its offset names nothing and may lie behind the end.
            require(size <= memsz and (not size or off + size <= len(data)) and va + memsz <= 2**64,
                    "invalid load segment")
            require(align <= 1 or (align & (align - 1) == 0 and (va - off) % align == 0),
                    "incongruent load segment")
            segments.append((va, va + memsz, va + size, off, flags))
    for _, kind, mark, _, _, size, _, target, _, _ in sections:
        if kind in (4, 9, 19) and size and not (loader_read and mark & 2):     # A table in memory is one for the loader.
            require(0 < target < sn and not sections[target][2] & 4,
                    "unresolved text relocation")
    return sections, segments


def _choose(data, sections, name):
    """The one function that `name` means, if it carries a choice: `symbol`, the name in the symbol table, letter by letter, and at most one of
    `file` (the FILE entry before a local symbol) and `at` (the address where the function begins). `name` itself is the author's own word and
    says nothing about the file. tools/open_door/check.py chooses with a reader of its own. Neither may use the code of the other."""
    symbol, file, at = name.symbol, getattr(name, "file", None), getattr(name, "at", None)
    require(isinstance(symbol, str) and symbol and (file is None or isinstance(file, str) and file) and (at is None or type(at) is int),
            f"{name}: the choice of the function can't be read")
    require(file is None or at is None, f"{name}: a source file and an address, only one of them can choose the function")
    hits, picked_at_start = set(), False
    for _, kind, _, _, off, size, link, _, _, stride in sections:
        if kind != 2:
            continue
        require(stride == 24 and size % stride == 0, "invalid symbol table")
        require(link < len(sections) and sections[link][1] == 3, "missing string table")
        strings, source = _slice(data, *sections[link][4:6]), None
        for pos, info, _, idx, pc, length in struct.iter_unpack("<IBBHQQ", _slice(data, off, size)):
            end = strings.find(b"\0", pos)
            require(end >= 0, "invalid symbol name")
            text, binding, sort = strings[pos:end], info >> 4, info & 15
            if sort == 4:  # A FILE entry: the local symbols behind it come from this source file, up to the next entry.
                source = text
                continue
            if text != symbol.encode() or not idx or sort not in (2, 10):  # Undefined, or no function: data can have the same name.
                continue
            if file is not None and (binding != 0 or source != file.encode()) or at is not None and pc != at:
                continue
            picked_at_start |= sort == 10
            hits.add((pc, length, idx))
    where = f" under {file}" if file is not None else f" at {at:#x}" if at is not None else ""
    require(hits, f"{name}: the program has no function {symbol!r}{where}")
    require(not picked_at_start, flags.ifunc(symbol))
    require(len(hits) == 1, f"{name}: the program has {len(hits)} functions {symbol!r}{where}")
    (pc, length, idx), = hits
    require(idx < len(sections), f"{name}: {symbol!r} lies in no section")
    return pc, length, sections[idx]


def _symbols(data, sections, wanted, entries=None, chosen=None):
    """Extents of the wanted functions. `entries` collects every function name by address. A name that carries a choice (`symbol`) is found by
    `_choose`, and a function that is really called like it is not meant."""
    choices = [name for name in wanted if getattr(name, "symbol", None) is not None]
    if choices:
        wanted = {name for name in wanted if getattr(name, "symbol", None) is None}
    found, other = {}, set()
    for _, kind, _, _, off, size, link, _, _, stride in sections:
        if kind != 2:  # SHT_SYMTAB. Dynamic symbols may mirror the same definitions.
            continue
        require(stride == 24 and size % stride == 0, "invalid symbol table")
        require(link < len(sections) and sections[link][1] == 3, "missing string table")
        strings = _slice(data, *sections[link][4:6])
        for pos, info, _, idx, pc, length in struct.iter_unpack(
                "<IBBHQQ", _slice(data, off, size)):
            end = strings.find(b"\0", pos)
            require(end >= 0, "invalid symbol name")
            name = strings[pos:end].decode("ascii", errors="replace")
            if entries is not None and idx and info & 15 == 2:
                entries.setdefault(pc, set()).add(name)
            if chosen is not None and idx and info & 15 == 10:
                chosen.setdefault(pc, set()).add(name)
            if name not in wanted or not idx:
                continue
            if info & 15 in (1, 3, 4, 5, 6):  # Data, a section, a file, common or thread-local data. A function can have the same name.
                other.add(name)
                continue
            require(name not in found, f"ambiguous symbol {name}")
            require(info & 15 != 10, flags.ifunc(name))
            require(info & 15 == 2 and idx < len(sections), f"not a function: {name}")
            found[name] = pc, length, sections[idx]
    for name in sorted(other - found.keys()):
        require(False, f"not a function: {name}")
    for name in choices:
        require(name not in found, f"ambiguous name {name}")
        found[name] = _choose(data, sections, name)
    return found


def _stub(data, sections, segments, chosen, address):
    """The names of the IFUNC whose linker stub starts at `address`. The stub loads its target from a slot. An
    R_AARCH64_IRELATIVE entry ties the slot to the function that picks the target, whose address the symbol has."""
    base = next((off - va for va, _, end, off, _ in segments if va <= address and address + 20 <= end), None)
    if base is None:
        return ()
    words = struct.unpack("<5I", _slice(data, address + base, 20))
    skip = words[0] == 0xD503245F  # BTI C
    adrp, ldr = words[skip:skip + 2]
    if adrp & 0x9F00001F != 0x90000010 or ldr & 0xFFC003FF != 0xF9400211:  # ADRP X16; LDR X17, [X16, #n]
        return ()
    page = (adrp >> 5) % 2**19 << 2 | adrp >> 29 & 3
    page -= (page & 1 << 20) << 1
    slot = (address + 4 * skip & ~0xFFF) + (page << 12) + (ldr >> 10 & 0xFFF) * 8
    for _, kind, _, _, off, size, *_ in sections:
        if kind == 4:  # SHT_RELA
            for at, info, addend in struct.iter_unpack("<QQQ", _slice(data, off, size - size % 24)):
                if at == slot and info == 1032:
                    return chosen.get(addend, ())
    return ()


def _page_row(name, i, word, *, call=False, by_hand=False, other=None):
    # Diagnose unsupported envelopes and calls before the generic CFG checks.
    from .compose import BY_HAND, ENCODINGS, Gap, by_hand_gap
    from .step_table import TABLE
    if other and (row := other(i, word)) is not None:
        return row
    row = decode(name, i, word, ENCODINGS, allow_dit_sys=True)
    if row.tag in ("br", "blr"):
        raise Gap(i, row.tag, "control", "indirect transfer needs a proven target set")
    entry = TABLE.get(row.tag)
    if entry is None:
        raise Gap(i, row.tag, "step", "no recorded step theorem")
    if entry.mode == "system":
        raise Gap(i, row.tag, "step", "system step requires DIT/SSBS envelope")
    if entry.mode == "call" and not call:
        raise Gap(i, row.tag, "control", "call requires a callee contract")
    if row.tag in BY_HAND and not by_hand:
        raise by_hand_gap(i, row, name)
    return row


def _words(data, name, extent, segments):
    pc, size, section = extent
    _, kind, flags, va, off, length, *_ = section
    end = pc + size
    require(size and (pc | size) % 4 == 0 and end <= 2**55, f"invalid extent: {name}")
    require(kind == 1 and flags & 6 == 6 and va <= pc and end <= va + length,
            f"outside executable section: {name}")
    writable = (f"the code of {name} is loaded writable. The certificate assumes code that nobody can write to. "
                "Link without -N, so that no segment is both writable and executable (RWX)")
    require(not flags & 1, writable)
    hits = [s for s in segments if s[0] < end and pc < s[1]]
    require(len(hits) == 1, f"missing or ambiguous mapping: {name}")
    base, _, limit, start, perms = hits[0]
    file = off + pc - va
    require(perms & 1 and base <= pc and end <= limit and file == start + pc - base,
            f"outside executable mapping: {name}")
    require(not perms & 2, writable)
    require(perms & 4, f"the load segment with the code of {name} can be executed but not read. The certificate assumes that "
            "the program can also read its own code. Link the program so that this segment has the flags R and E in "
            "`readelf -lW`, for example without --execute-only")
    return tuple(w for w, in struct.iter_unpack("<I", _slice(data, file, size)))


def _function(name, pc, words, calls, by_hand=False, other=None):
    leaving = {call.word: call for call in calls}
    rows = tuple(_page_row(name, i, w, call=i in leaving, by_hand=by_hand, other=other) for i, w in enumerate(words))
    require(any(row.tag == "ret" for row in rows) or any(c.tail for c in calls), f"missing RET: {name}")
    for i, row in enumerate(rows):
        if row.tag == "ret":
            require(row.fields == (30,), f"expected RET X30: {name}[{i}]")
            continue
        if i in leaving:
            continue
        require(row.flow not in ("call", "indirect") and
                all(0 <= j < len(rows) for j in row.targets),
                f"unsupported control edge: {name}[{i}]")
    # A pre-indexed pair on SP is checked for 16 bytes. Other accesses are checked per lane.
    widths = tuple(1 if (access := memory(row)) is None else
                   16 if row.tag == "stpPre" else access[1] for row in rows)
    return Function(name, pc, words, rows, widths, tuple(calls))


def _calls(found, words, entries, stub, never=frozenset(), other=None):
    """Resolve direct calls before the instruction checks, so that a message names the callee."""
    from . import call_graph
    from .compose import ENCODINGS
    declared = {name: found[name][0] for name in words}
    graph = {}
    for name, code in words.items():
        rows = [other and other(i, w) or decode(name, i, w, ENCODINGS, allow_dit_sys=True) for i, w in enumerate(code)]
        graph[name] = call_graph.calls(name, rows, declared[name], declared, entries, stub, never)
    call_graph.check(graph)
    return graph


def load_image(path, symbols, never=frozenset(), *, by_hand=False, other=None, loader_read=False):
    """Resolve static function symbols in declaration order, independent of ELF order. `never`: see call_graph.calls.
    `by_hand` lets the instructions of `compose.BY_HAND` in. Only the step proofs for a proof by hand may ask for that.
    `other`: a second decoder, asked first, for instructions that the tool for certificates does not know. Same rule.
    `loader_read`: see `_tables`. Same rule."""
    names = tuple(_ident(name) for name in symbols)
    require(names and len(names) == len(set(names)), "empty or duplicate declarations")
    data = Path(path).read_bytes()
    sections, segments = _tables(data, loader_read)
    entries, chosen = {}, {}
    found = _symbols(data, sections, set(names), entries, chosen)
    missing = set(names) - found.keys()
    require(not missing, f"unresolved symbols: {sorted(missing)}")
    spans = sorted((pc, pc + size) for pc, size, _ in found.values())
    require(all(a[1] <= b[0] for a, b in zip(spans, spans[1:])), "overlapping functions")
    words = {name: _words(data, name, found[name], segments) for name in names}
    graph = _calls(found, words, entries, lambda address: _stub(data, sections, segments, chosen, address), never, other)
    functions = {name: _function(name, found[name][0], words[name], graph[name], by_hand, other) for name in names}
    for name, fn in functions.items():
        loader.check(data, name, fn.pc, fn.words)
    return functions


def manifest(functions):
    return {name: {"pc": fn.pc, "words": list(fn.words),
                   "returns": [fn.pc + 4*i for i, row in enumerate(fn.rows) if row.tag == "ret"]}
            for name, fn in functions.items()}


def _listing(fn, layout):
    scope = f"{layout}.{_ident(fn.name)}"
    ops = cases("ops", "Listing.Op", [operand(row) for row in fn.rows]).rstrip()
    words = ", ".join(f"{word:#010x}" for word in fn.words)
    widths = "".join(f"if i = {i} then {w} else "
                     for i, w in enumerate(fn.widths) if w != 1)
    arg = "i" if widths else "_"
    field = f"{fn.name}PC"
    return f"""namespace {scope}

{ops}

def listing : Listing.Text where
  entry := 0
  count := {len(fn.rows)}
  words i := (ops i).encode
  op := ops
  flow i := (ops i).indices i

theorem decoded : (List.range listing.count).map listing.words = [{words}] := by
  decide +kernel

def width ({arg} : Nat) : Nat := {widths}1
abbrev site (img : Image) := Layout.pc img.{field} listing
abbrev Loaded (img : Image) (plan : AccessPlan) (E : Env) :=
  Layout.Placed plan E img.{field} listing width

def accessPlan := Layout.plan (fun _ => image.{field}) (fun _ => width) [listing]

theorem loaded {{E : Env}}
    (h : ∀ i < listing.count, E.code (site image i) (listing.words i)) :
    Loaded image accessPlan E :=
  Layout.placed (base := fun _ => image.{field}) (width := fun _ => width)
    (ts := [listing]) (by decide +kernel) (by simp) h (by decide +kernel)

end {scope}
"""


def emit_image(functions, namespace, layout):
    """Emit the body of a module importing CallSafety.LayoutPlan and Return."""
    for component in namespace.split("."):
        _ident(component)
    _ident(layout)
    require(functions and all(key == fn.name for key, fn in functions.items()),
            "inconsistent function names")
    fields = "\n".join(f"  {fn.name}PC : BitVec 64" for fn in functions.values())
    pcs = ", ".join(hex(fn.pc) for fn in functions.values())
    listings = "\n".join(_listing(fn, layout) for fn in functions.values())
    return f"""namespace {namespace}
open CertiFFI.Card.Entry CertiFFI.Card.Entry.CallSafety
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep
open CertiFFI.Card.Walk.CalleeFrame CertiFFI.Card.Rules.Release.Export
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 2000000

structure Image where
{fields}

def image : Image := ⟨{pcs}⟩

{listings}
end {namespace}
"""
