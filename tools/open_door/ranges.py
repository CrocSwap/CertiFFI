# SPDX-License-Identifier: Apache-2.0
"""Explicit half-open ranges. Never infer an end from the next symbol or from padding."""
from dataclasses import replace
from pathlib import Path
import struct
from types import SimpleNamespace

from . import exceptions, naming, shifted, stack_guard


IRELATIVE = 1032


def refuse(message):
    raise SystemExit(f"ERROR: {message}")


def destination(word, pc):
    """Return (kind, address) for every immediate A64 branch, including BC.cond."""
    if word & 0x7c000000 == 0x14000000:
        kind, field, bits = ("call" if word >> 31 else "jump"), word, 26
    elif word >> 24 == 0x54 or word & 0x7e000000 == 0x34000000:
        kind, field, bits = "branch", word >> 5, 19
    elif word & 0x7e000000 == 0x36000000:
        kind, field, bits = "branch", word >> 5, 14
    else:
        return None, None
    sign = 1 << (bits - 1)
    return kind, pc + 4 * ((field & (sign - 1)) - (field & sign))


def section_names(data, heads):
    index, = struct.unpack_from("<H", data, 62)
    if not index:
        return [""] * len(heads)
    base, length = heads[index][4:6]
    strings = data[base:base + length]
    return [strings[h[0]:strings.index(b"\0", h[0])].decode("ascii", "replace") for h in heads]


def loaded(data):
    """A program with fixed addresses that uses shared libraries, with all that the loader writes in it read and checked, as for a function with a name. None for every other file."""
    from . import constants
    return constants.Fixed(data) if constants.with_loader(data) else None


def imported(data):
    """The names that a file wants from other libraries."""
    try:
        file = shifted.File(data) if shifted.movable(data) else loaded(data)
        if file is None:
            return frozenset()
        return {stack_guard.symbol(file, number) for number in {n for _, _, n, _ in file.relocations if n}}
    except (ValueError, KeyError, IndexError, struct.error) as why:
        refuse(why)


def confirmed(data, name, found, choosers):
    """True if the unwind table has an entry with exactly these ends, else the reason why nothing confirms them. Stops if a name that is left in the file, or the table, contradicts them."""
    start, end = name.at, name.end
    rows = [(symbol, f.address, f.size) for some in (found, choosers) for symbol, group in some.items() for f in group if symbol and f.section]
    for symbol, at, _ in rows:
        if start < at < end:
            refuse(f"{naming.shown(symbol)} begins at {at:#x}, inside the range {start:#x} to {end:#x}")
    if here := sorted(symbol for symbol, at, size in rows if at == start and size):       # A name without a length, as in assembly, can't be given itself.
        refuse(f"the function at {start:#x} has a name in the file, {naming.shown(here[0])}. Give that name in place of the range")
    if any(symbol == name for symbol, _, _ in rows) or str(name) in imported(data):
        refuse(f"the program has another function {name}. Choose a name of your own for the range {start:#x} to {end:#x}")
    try:
        pieces = exceptions.pieces(data, start, end)
    except ValueError as why:
        return f"its unwind table can't be read ({why})"
    if pieces is None:
        return "it has no unwind table that this script can find"
    if not pieces:
        return "its unwind table has no entry there"
    if len(pieces) > 1 or pieces[0][:2] != (start, end):
        refuse(f"the unwind table of the file contradicts the range {start:#x} to {end:#x}. It has {'entries' if len(pieces) > 1 else 'an entry'} for "
               + ", ".join(f"{a:#x} to {b:#x}" for a, b, _ in pieces[:naming.SHOWN]))
    if not pieces[0][2]:
        refuse(f"no function begins at {start:#x}: by the unwind table of the file a stack frame stands there already. It is a part of a function that the compiler moved away")
    return True


def choose(data, name):
    """First reader. Check every instruction, including places not reached on a path from the first."""
    start, end = name.at, name.end
    if (start | end) % 4 or start >= end:
        refuse("the start and end must be multiples of 4, with the end after the start")
    try:
        name.marks = name.same = ()
        found, choosers = naming.table(data)
        off, = struct.unpack_from("<Q", data, 40)
        width, count = struct.unpack_from("<HH", data, 58)
        heads = [struct.unpack_from("<IIQQQQIIQQ", data, off + i * width) for i in range(count)]
        sections = section_names(data, heads)
        names = list(naming.definitions(SimpleNamespace(sections=heads, data=data)))
        chosen = {goes for h in heads if h[1] == 4 and h[9] == 24 for _, info, goes in struct.iter_unpack("<QQq", data[h[4]:h[4] + h[5]]) if info & 0xffffffff == IRELATIVE}
        choices = [(i, h) for i, h in enumerate(heads) if h[1] == 1 and h[2] & 7 == 6
                   and h[3] <= start < end <= h[3] + h[5]]
        if len(choices) != 1:
            refuse(f"{start:#x} to {end:#x} does not lie in one code section")
        index, head = choices[0]
        pos = head[4] + start - head[3]
        if pos + end - start > len(data):
            refuse("the code is cut off")
        file = shifted.File(data) if shifted.movable(data) else None
        if not file:
            from ..walk_gen.safety import linked
            started = loaded(data)
            tables, segments = linked._tables(data, loader_read=started is not None)
    except (IndexError, ValueError, struct.error) as why:
        refuse(f"cannot read the range of {name}: {why}")
    # `found` and `choosers` have the names of one table only: a file can name a function in the table for other files alone, and `choose` can't take that name. A name without a type can be a function in
    # assembly, or a mark inside of one; `$x` and the like say only that code begins. At the start every other name counts, too: another file could take it over.
    known = {(text, f.address, f.size) for some in (found, choosers) for text, group in some.items() for f in group if f.size or f.address != start}
    for text, at, size, kind in sorted({(text, at, size, kind) for text, kind, at, size, _ in names if text and text[0] != "$" and (text, at, size) not in known}, key=lambda x: (x[1:], x[0])):
        if kind == naming.CHOOSER and start <= at < end:
            refuse(f"the range contains a chooser (GNU_IFUNC), {naming.shown(text)} at {at:#x}")
        if kind not in (0, naming.FUNCTION) and at != start:
            continue
        if size and at < end and start < at + size and (at, at + size) != (start, end):
            refuse(f"the file has the name {naming.shown(text)} for {at:#x} to {at + size:#x}. That contradicts the range {start:#x} to {end:#x}")
        if (at, at + size) == (start, end):
            name.same += (text, kind == naming.FUNCTION),
        elif start <= at < end:
            name.marks += (at, text),
    entries, picks = {}, {}
    for group, entries_at in ((found, entries), (choosers, picks)):
        for symbol, rows in group.items():
            for f in rows:
                if not f.section or not symbol:
                    continue
                section = heads[f.section]
                if section[1] == 1 and section[2] & 6 == 6 and section[3] <= f.address < section[3] + section[5]:
                    entries_at.setdefault(f.address, set()).add(symbol)
                for edge in (start, end):
                    if f.address < edge < f.address + f.size:
                        refuse(f"{edge:#x} lies inside {naming.shown(symbol)} at {f.address:#x} ({f.size} bytes)")

    def safe(at, where, out=False):
        """`out`: a way out of the range. In a file for any address it may be a plain stub, never a chooser. Whether that function may be called is for the reader of the calls,
        `shifted.File.called`, as for a function with a name. True for such a stub."""
        if file:
            try:
                if file.guard(at, where, None if out else ()):
                    return True
            except ValueError as why:
                refuse(why)
        else:
            picked = picks.get(at) or linked._stub(data, tables, segments, picks, at)
            if picked:
                from ..walk_gen.safety import flags
                refuse(flags.ifunc(naming.shown(sorted(picked)[0])))
            if at in chosen:
                refuse(f"{where} the code at {at:#x}, a function chosen by the loader (GNU_IFUNC)")
            if started:
                from . import stubs
                try:
                    stub = stubs.name(started, at)
                except ValueError as why:
                    refuse(why)
                if stub and out:
                    return True
                if stub:
                    refuse(f"{where} a linker stub (@plt) at {at:#x}, for {naming.shown(stub)}")
            if any(label in shifted.STUBS and h[3] <= at < h[3] + h[5] for h, label in zip(heads, sections)):
                refuse(f"{where} a linker stub (@plt) at {at:#x}")
        if any(n.endswith("@plt") for n in entries.get(at, ())):
            refuse(f"{where} a linker stub (@plt) at {at:#x}")
        return False

    from . import own_names
    own = None                                                      # The linker's stub for a function of this file. Whether a claim has room for it is for shifted.File.called and stack_guard.check_adrp.
    if file and end - start == own_names.SIZE:
        try:
            own = own_names.stub(file, start)
        except ValueError as why:
            refuse(why)
    if not own:
        safe(start, "the range begins at")
    if any(start <= pc < end for pc in (*picks, *chosen)):
        refuse("the range contains a chooser (GNU_IFUNC)")
    if start in entries:
        naming.extent(found, start)
        if any(f.address == start and f.size and f.size != end - start for group in found.values() for f in group):
            refuse(f"the range at {start:#x} has a different size from the named function")
    if sections[index] in shifted.STUBS and not own:
        refuse("the range contains a linker stub (@plt)")
    name.found, name.stub = (None, own[1]) if own else (confirmed(data, name, found, choosers), None)
    for i, (word,) in enumerate(struct.iter_unpack("<I", data[pos:pos + end - start])):
        pc = start + 4 * i
        kind, to = destination(word, pc)
        leaves = word & 0xfffffc1f in (0xd65f0000, 0xd61f0000) or word in (0xd65f0bff, 0xd65f0fff)
        if kind and not start <= to < end:
            where = f"instruction {i} of {name} calls" if kind == "call" else f"instruction {i} of {name} jumps to"
            stub = safe(to, where, True)
            naming.extent(found, to)
            if kind != "call":
                if not stub and to not in entries and to not in name.starts:
                    refuse(f"{where} {to:#x}, which is not the start of another function in the table of names. "
                           + (f"This command doesn't support that. If a function begins there, `listing` and `paths` take it with --assumed 'NAME at {to:#x}'" if not name.described else
                              f"If a function begins there, give --assumed 'NAME at {to:#x}' or --callee 'NAME at {to:#x} to 0xEND'"))
                leaves = kind == "jump"
            elif pc + 4 == end:
                # This classifies a boundary only. No proof gets an assumption about the call.
                leaves = any(n in ("abort", "__stack_chk_fail", "__assert_fail", "_exit", "_Exit", "exit")
                             and len(found[n]) == 1 for n in entries.get(to, ()))
        # Compilers also end a function with a jump back into it. Without a name only the unwind table can say that this is the end.
        if pc + 4 == end and not leaves and name.found is not True:
            refuse(f"the instruction before {end:#x} does not leave the function")
    return naming.Found(index, start, end - start, ())


def independent(sections, name):
    """Second reader. Use the already checked tables of linked or shifted, never the first reader's section."""
    hits = [i for i, (_, kind, flags, addr, _, length, *_) in enumerate(sections)
            if kind == 1 and flags & 4 and 0 <= name.at - addr < name.end - addr <= length]
    if len(hits) != 1:
        raise naming.Differ(name)
    return name.at, name.end - name.at, hits[0]


def symbols(linked, data, sections, names, entries, chosen=None):
    manual = [n for n in names if isinstance(n, naming.Span)]
    found = linked._symbols(data, sections, names - set(manual), entries, chosen)
    for name in manual:
        start, length, index = independent(sections, name)
        found[name] = start, length, sections[index]
    return found


def load_image(linked, elf, names, never, *, by_hand=True, other=None, loader_read=False, leaves=None, ends={}):
    """Use linked's checks unchanged. Only the source of a manually supplied extent differs. `leaves`: optional test for the words that call or jump to an address in a register. Such an
    instruction leaves the function, as a call of a named one does, and nobody writes the step over it. `ends`: {function: the calls at which the statement ends (--exit)}: they do for a
    function without a return."""
    if leaves is None and not ends and not any(isinstance(n, naming.Span) for n in names):
        return linked.load_image(elf, names, never, by_hand=by_hand, other=other, loader_read=loader_read)
    data = Path(elf).read_bytes()
    sections, segments = linked._tables(data, loader_read)
    entries, chosen = {}, {}
    names = [linked._ident(n) for n in names]
    if len(names) != len(set(names)):
        refuse("duplicate declarations")
    found = symbols(linked, data, sections, set(names), entries, chosen)
    if set(names) != found.keys():
        refuse(f"unresolved symbols: {sorted(set(names) - found.keys())}")
    spans = sorted((pc, pc + size) for pc, size, _ in found.values())
    if any(a[1] > b[0] for a, b in zip(spans, spans[1:])):
        refuse("overlapping functions")
    words = {n: linked._words(data, n, found[n], segments) for n in names}
    for n, code in words.items():
        naming.agree(data, n, found[n][0], len(code))
        linked.loader.check(data, n, found[n][0], code)
    graph = linked._calls(found, words, entries, lambda at: linked._stub(data, sections, segments, chosen, at), never, other)
    behind = {n: [SimpleNamespace(word=i, tail=not word & 1 << 21) for i, word in enumerate(code) if leaves and leaves(word)] + [SimpleNamespace(word=i, tail=True) for i in ends.get(n, ())] for n, code in words.items()}
    return {n: replace(linked._function(n, found[n][0], words[n], (*graph[n], *behind[n]), by_hand, other), calls=tuple(graph[n])) for n in names}
