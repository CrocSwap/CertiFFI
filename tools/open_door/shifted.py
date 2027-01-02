# SPDX-License-Identifier: Apache-2.0
"""What is trusted when a program or library may be loaded at any address.

Linux and the loader place the whole file moved by one distance, a multiple of 4,096. They write only to the places that
the file names for this: in its relocation tables, the start of its table of addresses for calls, and the loader's own
table. This script has read them all, and each lies in a segment that is not code.

`check` quotes these lines. Everything below only reads the file and refuses. It uses the standard library alone."""
import functools
import struct

from tools.open_door import code_address, naming, stack_guard, stubs
TRUST = " ".join(__doc__.split("\n\n")[1].split())
HOW = ("Linux may load this file at any address. Read docs/by-hand/any-address.md first: the statement begins with `Claim.Anywhere`, and for a function that signs its "
       "return address there are the claims FrameSigned and Memory.WorksSigned, which the list of claim texts does not name.")
LOAD, DYNAMIC, INTERP, NOTE, RELRO, PROPERTY = 1, 2, 3, 4, 0x6474e552, 0x6474e553
LOADERS = (b"/lib/ld-linux-aarch64.so.1\0", b"/lib/ld-musl-aarch64.so.1\0")
R, W, X = 4, 2, 1
# The entries that a loader for AArch64 may meet, with the number of bytes that it writes. COPY: the size of the symbol.
SIZES = {0: 0, 257: 8, 1025: 8, 1026: 8, 1027: 8, 1028: 8, 1029: 8, 1030: 8, 1031: 16, 1032: 8}
COPY = 1024
RELA, RELASZ, RELAENT, REL, RELSZ, RELENT = 7, 8, 9, 17, 18, 19
PLTRELSZ, PLTREL, JMPREL, RELRSZ, RELR, RELRENT = 2, 20, 23, 35, 36, 37
SYMTAB, TEXTREL, FLAGS = 6, 22, 30
# Older loaders write three addresses to PLTGOT and one to TLSDESC_GOT. No relocation names these places.
PLTGOT, TLSDESC_GOT = 3, 0x6ffffef7
# Every other tag that may be there says nothing about bytes that change: names, versions, hashes, functions to call.
HARMLESS = {1, 4, 5, 10, 11, 12, 13, 14, 15, 16, 21, 24, 25, 26, 27, 28, 29, 32, 33, 0x6ffffef5, 0x6ffffef6, 0x6ffffff0, 0x6ffffff9,
            0x6ffffffa, 0x6ffffffb, 0x6ffffffc, 0x6ffffffd, 0x6ffffffe, 0x6fffffff, 0x70000001, 0x70000003, 0x70000005}
ONCE = {RELA, RELASZ, RELAENT, REL, RELSZ, RELENT, PLTRELSZ, PLTREL, JMPREL, RELRSZ, RELR, RELRENT, SYMTAB, FLAGS, PLTGOT,
        TLSDESC_GOT}


def need(true, what):
    if not true:
        raise ValueError(what)


def movable(data):
    """Whether this is a file that is loaded at an address of the loader's choice (ELF type 3)."""
    return data[:7] == b"\x7fELF\x02\x01\x01" and len(data) >= 64 and struct.unpack_from("<H", data, 16)[0] == 3


def table(data, start, stride, count, form):
    need(start + stride * count <= len(data), "a table of the file is cut off")
    return [struct.unpack_from(form, data, start + stride * i) for i in range(count)]


def segments(data):
    heads, = struct.unpack_from("<Q", data, 32)
    stride, count = struct.unpack_from("<HH", data, 54)
    need(stride == 56, "the file has no usable table of segments")
    return table(data, heads, 56, count, "<IIQQQQQQ")


def starts_loader(data):
    """Whether the program names a loader. A shared library and a static program don't."""
    return any(s[0] == INTERP for s in segments(data))


def library(data):
    """Whether this is a shared library, or may be one: a table for the loader, and neither the name of a loader nor the mark of a program (DF_1_PIE)."""
    marks = [dict(table(data, s[2], 16, s[5] // 16, "<QQ")).get(0x6ffffffb, 0) for s in segments(data) if s[0] == DYNAMIC]
    return bool(marks) and not starts_loader(data) and not any(mark & 0x8000000 for mark in marks)


def bti(data):
    """Whether a note says that the file is built for BTI. Then Linux or the loader guards the pages of its code."""
    return any([File.guarded(data[s[2]:s[2] + s[5]], s[7]) for s in segments(data) if s[0] in (NOTE, PROPERTY)])


class File:
    def __init__(self, data):
        need(movable(data), "not a little-endian ELF64 file that can be loaded at any address")
        machine, version, _, heads, sections, _, size, stride, count, wide, many, _ = struct.unpack_from("<HIQQQIHHHHHH", data, 18)
        need((machine, version, size, stride, wide) == (183, 1, 64, 56, 64), "not an ELF64 file for AArch64")
        need(0 < count < 0xffff and many, "the file has no usable tables of segments and sections")
        self.data = data
        segments = table(data, heads, 56, count, "<IIQQQQQQ")
        self.sections = table(data, sections, 64, many, "<IIQQQQIIQQ")
        # (address, bytes in the file, bytes in memory, place in the file, flags)
        self.loads = [(at, size, room, place, flags) for kind, flags, place, at, _, size, room, _ in segments if kind == LOAD]
        need(self.loads and self.loads[0][0] < 4096, "the first load segment doesn't begin in the first page")
        end = 0
        for at, size, room, place, flags in self.loads:
            need(at >= end and size <= room and at + room < 2**54 and (not size or place + size <= len(data)) and (at - place) % 4096 == 0,
                 "the load segments overlap, are out of order or don't fit the file")
            need(not flags & X or not flags & W, "a load segment can be written and executed")
            end = at + room
        for kind, _, place, at, _, _, _, align in segments:
            need(kind != LOAD or align >= 4096 and align & align - 1 == 0 and (at - place) % align == 0,
                 "a load segment has an alignment that Linux can't keep")
        # The loader takes the right to write, and to execute, from these ranges when it is done.
        self.closed = [(s[3], s[6]) for s in segments if s[0] == RELRO]
        named = [data[s[2]:s[2] + s[5]] for s in segments if s[0] == INTERP]
        need(len(named) < 2 and all(n in LOADERS for n in named), "the file names a loader that this script does not know")
        self.loader = named[0][:-1].decode() if named else None
        self.bti = any([self.guarded(data[s[2]:s[2] + s[5]], s[7]) for s in segments if s[0] in (NOTE, PROPERTY)])
        self.changed(segments)

    @staticmethod
    def guarded(raw, align):
        """Whether a note says that the file is built for BTI. Its pages are guarded then: an indirect jump must meet a landing."""
        at, found, step = 0, False, 8 if align == 8 else 4
        while at < len(raw):
            need(at + 12 <= len(raw), "a note of the file is cut off")
            name, size, kind = struct.unpack_from("<III", raw, at)
            begin = at + (12 + name + step - 1) // step * step
            need(begin + size <= len(raw), "a note of the file is cut off")
            if kind == 5 and raw[at + 12:at + 12 + name] == b"GNU\0":
                inner = begin
                while inner < begin + size:
                    need(inner + 8 <= begin + size, "a note of the file is cut off")
                    what, length = struct.unpack_from("<II", raw, inner)
                    need(inner + 8 + length <= begin + size, "a note of the file is cut off")
                    if what == 0xc0000000:
                        need(length == 4, "a note of the file has a wrong size")
                        found |= bool(raw[inner + 8] & 1)
                    inner += 8 + (length + 7) // 8 * 8
            at = begin + (size + step - 1) // step * step
        return found

    def bytes(self, at, size):
        """`size` bytes from address `at`, as Linux maps them from the file."""
        for start, length, _, place, _ in self.loads:
            if start <= at and at + size <= start + length:
                return self.data[place + at - start:place + at - start + size]
        raise ValueError("the file has no bytes for an address that it names")

    def changed(self, segments):
        """Refuse unless each entry of the relocation tables, found as the loader finds them, lies in a segment without code."""
        self.again = False                  # May a function call itself, also through others? Only the joint claim has room for that.
        self.signed = False                 # May a function that signs its return address use --constant or --variable? Only the joint claim has room for that.
        self.assumed = ()                   # Functions of this file that the joint claim assumes by a description. Their code is not read.
        self.anyone = False                 # `listing` without names: a call of any function of this file through the linker's stub may stand there, see own_names.
        self.outer, self.outside_names = None, ()      # {place: name} for outer.place, and the names given with --outer. `outer` None, as in `check`: every such place is refused.
        self.fronts = ()                   # The functions of --exit: the statement ends in front of their stubs.
        self.own = None                    # {place: own_names.Own}. None: the command doesn't tell its reader, so it is refused.
        self.taken = None                  # {(function, instruction, place): place} for `stack_guard.address_alone`. None: the command doesn't tell its reader, so it is refused.
        self.numbers = False                # May code take the address of a function of this file as a number, see code_address.py? Only a command that tells its reader sets it.
        self.late = False                   # May the loader fill the slot of a called function at the first call? Only the joint claim has room for that.
        self.relocations, self.written, self.tags = [], [], {}    # (place, kind, symbol, addend); (start, size) of all that the loader writes.
        self.jump_slots, self.irelative = set(), {}      # The places with the address of a function of another file, and {place: chooser}.
        found = [s for s in segments if s[0] == DYNAMIC]
        need(len(found) == 1, "the file needs exactly one table for the loader")
        tags, raw = {}, self.bytes(found[0][3], found[0][5] // 16 * 16)
        for tag, value in struct.iter_unpack("<QQ", raw):
            if tag == 0:
                break
            need(tag in ONCE or tag in HARMLESS, f"the table for the loader has the entry {tag:#x}, which this script does not know")
            need(tag not in ONCE or tag not in tags, f"the table for the loader has the entry {tag:#x} twice")
            tags[tag] = value
        else:
            raise ValueError("the table for the loader has no end")
        self.tags = tags
        self.outside(found[0][3], found[0][6])
        if PLTGOT in tags:
            self.outside(tags[PLTGOT], 24)
        if TLSDESC_GOT in tags:
            self.outside(tags[TLSDESC_GOT], 8)
        need(not tags.get(FLAGS, 0) & 4, "the loader changes the code of this file (TEXTREL)")
        need(not {REL, RELSZ, RELENT} & set(tags), "the file has a relocation table of the old form REL")
        need(tags.get(PLTREL, RELA) == RELA, "the file has a relocation table of the old form REL")
        for start, size, stride, wide in ((RELA, RELASZ, RELAENT, 24), (JMPREL, PLTRELSZ, None, 24), (RELR, RELRSZ, RELRENT, 8)):
            need((start in tags) == (size in tags) == ((stride or PLTREL) in tags) and tags.get(size, 0) % wide == 0 and
                 (stride is None or tags.get(stride, wide) == wide), "a relocation table has no size or a wrong one")
            if start not in tags:
                continue
            raw = self.bytes(tags[start], tags[size])
            if start == RELR:
                self.short(raw)
                continue
            for at, info, addend in struct.iter_unpack("<QQq", raw):
                kind = info & 0xffffffff
                self.relocations.append((at, kind, info >> 32, addend))
                need(kind in SIZES or kind == COPY, f"a relocation has the type {kind}, which this script does not know")
                if kind == COPY:
                    need(SYMTAB in tags, "a relocation copies a symbol, and there are none")
                    self.outside(at, struct.unpack("<Q", self.bytes(tags[SYMTAB] + 24 * (info >> 32) + 16, 8))[0])
                else:
                    self.outside(at, SIZES[kind])
                if kind == 1026:
                    self.jump_slots.add(at)
                elif kind == 1032:
                    self.irelative[at] = addend & 0xffffffffffffffff

    def short(self, raw):
        """The table RELR: an address, then words whose 63 upper bits stand for the 63 words behind it."""
        at = None
        for word, in struct.iter_unpack("<Q", raw):
            if not word & 1:
                self.outside(word, 8)
                at = word + 8
                continue
            need(at is not None, "the table RELR begins without an address")
            for bit in range(63):
                if word >> bit + 1 & 1:
                    self.outside(at + 8 * bit, 8)
            at += 63 * 8

    def outside(self, at, size):
        if size:
            self.written.append((at, size))
            need(any(start <= at and at + size <= start + room and flags & W for start, _, room, _, flags in self.loads),
                 f"the loader writes {size} bytes at {at:#x}, which is code or not in a segment that can be written")

    @functools.cached_property
    def symbols(self):
        """Read local file ownership independently of naming.table. Prefer the full table."""
        for wanted in (2, 11):
            rows = []
            tables = [h for h in self.sections if h[1] == wanted]
            for _, _, _, _, start, size, link, _, _, stride in tables:
                need(stride == 24 and size % 24 == 0 and link < len(self.sections), "a table of symbols has a wrong form")
                _, _, _, _, texts, length, *_ = self.sections[link]
                need(texts + length <= len(self.data), "a table of names is cut off")
                texts = self.data[texts:texts + length]
                source = None
                for label, info, _, section, at, size in table(self.data, start, 24, size // 24, "<IBBHQQ"):
                    end = texts.find(b"\0", label)
                    need(end >= 0, "invalid symbol name")
                    text = texts[label:end].decode("utf-8", "surrogateescape")
                    if info & 15 == 4:
                        source = text or None
                    elif info & 15 in (2, 10) and 0 < section < len(self.sections):
                        rows.append((text, at, size, section if info & 15 == 2 else None, source if info < 16 else None))
            if tables:
                return rows
        return []

    def names(self):
        """Function name, address, size and section (None for a chooser)."""
        return (row[:4] for row in self.symbols)

    def resolve(self, name):
        if isinstance(name, naming.Span):
            from .ranges import independent
            return independent(self.sections, name)
        symbol = getattr(name, "symbol", name)
        file, address = getattr(name, "file", None), getattr(name, "at", None)
        found = {(at, size, section) for n, at, size, section, source in self.symbols
                 if n == symbol and (file is None or source == file) and (address is None or address == at)}
        if isinstance(name, naming.Named):
            if len(found) != 1:
                naming.choose(self.data, name)
                raise naming.Differ(name)
            at, size, section = next(iter(found))
            if naming.choose(self.data, name)[:3] != (section, at, size):
                raise naming.Differ(name)
        need(len(found) == 1, f"the file has {len(found) or 'no'} function{'s' if len(found) > 1 else ''} named {name}")
        return found.pop()

    def section_names(self):
        """Section name for each entry of self.sections, or empty strings if unavailable."""
        shstrndx, = struct.unpack_from("<H", self.data, 62)
        if not 0 < shstrndx < len(self.sections):
            return [""] * len(self.sections)
        _, _, _, _, start, size, *_ = self.sections[shstrndx]
        if start + size > len(self.data):
            return [""] * len(self.sections)
        raw = self.data[start:start + size]
        out = []
        for head in self.sections:
            off = head[0]
            end = raw.find(b"\0", off) if off < len(raw) else -1
            out.append(raw[off:end].decode("utf-8", "replace") if end >= 0 else "")
        return out

    def objects(self):
        """(name, address, size, section) of each STT_OBJECT symbol with positive size in .symtab or .dynsym."""
        seen = set()
        for _, kind, _, _, start, size, link, _, _, stride in self.sections:
            if kind not in (2, 11):
                continue
            need(stride == 24 and size % 24 == 0 and link < len(self.sections), "a table of symbols has a wrong form")
            _, _, _, _, texts, length, *_ = self.sections[link]
            texts = self.data[texts:texts + length]
            for label, info, _, section, at, ssize in table(self.data, start, 24, size // 24, "<IBBHQQ"):
                if info & 15 == 1 and ssize > 0 and 0 < section < len(self.sections):
                    end = texts.find(b"\0", label)
                    if end >= 0:
                        item = (texts[label:end].decode("utf-8", "replace"), at, ssize, section)
                        if item not in seen:
                            seen.add(item)
                            yield item

    def describe_target(self, target, width, ranges, fn_name):
        """Classify a PC-relative target outside `ranges` for a helpful refusal message."""
        if any(s <= target < s + n for s, n in ranges):
            return "which reaches past the end of the given constant"
        snames = self.section_names()
        for sname, head in zip(snames, self.sections):
            if sname in (".got", ".got.plt") and head[5] and head[3] <= target < head[3] + head[5]:
                return "in the loader's table (GOT), which cannot be a constant"
        if any(start <= target < start + room for start, room in self.closed):
            return "in memory that the loader writes first and closes later (RELRO), which cannot be a constant"
        if any(start <= target < start + room and flags & W for start, _, room, _, flags in self.loads):
            return "in writable memory, which cannot be a constant"
        for other, fn_at, fn_size, _ in self.names():
            if fn_size and fn_at <= target < fn_at + fn_size:
                who = f"the function {other}" if other == fn_name else f"another function ({other})"
                return f"of {who}, which cannot be a constant"
        objs = sorted({(sym, sat, ssz) for sym, sat, ssz, _ in self.objects() if sat <= target < sat + ssz},
                      key=lambda x: (x[1], x[0]))
        if objs:
            if len(objs) == 1:
                sym, sat, ssz = objs[0]
                return (f"which lies in `{sym}` ({sat:#x}, {ssz} bytes) in the file's symbol table, "
                        f"not in any constant given with --constant. Give `--constant {sym}`, too")
            desc = ", ".join(f"`{sym}` ({sat:#x}, {ssz} bytes)" for sym, sat, ssz in objs)
            give = " or ".join(f"`--constant {sym}`" for sym, _, _ in objs)
            return (f"which lies in {desc} in the file's symbol table, "
                    f"not in any constant given with --constant. Give {give}, too")
        for head in self.sections:
            if head[1] == 1 and head[2] & 4 and head[5] and head[3] <= target < head[3] + head[5]:
                return "of code, which cannot be a constant"
        if any(start <= target < start + room for start, _, room, _, _ in self.loads):
            return "which does not lie in any constant given with --constant"
        return "which does not lie in any load segment of the file"

    def advice(self, target, joint):
        """Where an address lies that a function takes with ADR or ADRP, and which option names it. A size stands here only if a symbol says it.
        `joint`: the joint claim takes variables and calls that never come back in a file for any address, and the command can go on to it."""
        # The section says whether it is code: read-only data often stands in one segment with the code.
        inside = [(name, head[2]) for name, head in zip(self.section_names(), self.sections) if head[2] & 2 and head[3] <= target < head[3] + head[5]]
        flags = next((flags for start, _, room, _, flags in self.loads if start <= target < start + room), None)
        if flags is None or len(inside) != 1 or inside[0][1] & 4 or inside[0][0] in (".got", ".got.plt"):
            return ""
        named = sorted({(name, at, size) for name, at, size, _ in self.objects() if at <= target < at + size}, key=lambda x: (x[1], x[0]))
        place = f". The address is {target:#x}" + (", in " + " or ".join(f"`{name}` ({size} bytes)" for name, _, size in named) if named else "")
        if flags & W or any(start <= target < start + room for start, room in self.closed):
            option = f"--variable {named[0][0]}" if len(named) == 1 else "--variable with one of these names"
            unnamed = inside[0][0] in (".data", ".bss", ".data.rel.ro")          # Where variables.location takes one without a symbol.
            if not named and unnamed:
                option = f"--variable NAME={target:#x}:BYTES, with its number of bytes"
            return f"{place}, in memory that is written" + (f". If it is a variable, give {option}" if joint and (named or unnamed) else "")
        option = f"--constant {named[0][0]}" if len(named) == 1 else f"--constant NAME={target:#x}:BYTES, with its number of bytes" if not named else "--constant with one of these names"
        never = ". If only calls that your claim leaves out need it, such as the text of an error message, name what they call with --never" if joint else ""
        return f"{place}. If it is a table or text that is only read, give {option}{never}"

    def stub_slot(self, address):
        """The place that a linker stub at `address` (`[bti c;] adrp x16; ldr x17, [x16, #off]`) reads its target from, or None."""
        try:
            words = struct.unpack("<3I", self.bytes(address, 12))
        except ValueError:
            return None
        skip = words[0] == 0xD503245F
        adrp, ldr = words[skip:skip + 2]
        if adrp & 0x9F00001F != 0x90000010 or ldr & 0xFFC003FF != 0xF9400211:
            return None
        page = (adrp >> 5) % 2**19 << 2 | adrp >> 29 & 3
        page -= (page & 1 << 20) << 1
        return ((address + 4 * skip) & ~0xFFF) + (page << 12) + ((ldr >> 10) & 0xFFF) * 8

    @functools.cached_property
    def known(self):
        """What `called` asks for at every call: names of functions, of choosers, addresses of stubs with a name."""
        return self.entries(), self.choosers(), {at for name, at, _, _ in self.names() if name.endswith("@plt")}

    @functools.cached_property
    def skipped(self):
        """{(function, number)}: the calls that `alone` would refuse, if a way through the code led to them."""
        return set()

    def section_at(self, address):
        for name, head in zip(self.section_names(), self.sections):
            if head[1] == 1 and head[2] & 4 and head[3] <= address < head[3] + head[5]:
                return name
        return ""

    def entries(self):
        """{address: names} of the functions that this file defines, without linker stubs and choosers."""
        out, sections = {}, self.section_names()
        for name, at, _, section in self.names():
            if section and name and not name.endswith("@plt") and sections[section] not in STUBS:
                out.setdefault(at, set()).add(name)
        return out

    def choosers(self):
        """{address: names} of the choosers (GNU_IFUNC) that this file defines."""
        out = {}
        for name, at, _, section in self.names():
            if section is None and name:
                out.setdefault(at, set()).add(name)
        return out

    def chooser_at(self, address):
        """The names of the chooser behind a stub at `address`, if there is one."""
        slot = self.stub_slot(address)
        return tuple(sorted(self.choosers().get(self.irelative[slot], ()))) if slot in self.irelative else ()

    def guard(self, target, begin, library=()):
        """Refuse a chooser, and a stub unless `library` allows it, before any name is looked up. True: a stub that may be called.
        `library`: the functions of other libraries that may be called through a stub, None for any; `called` compares the name."""
        end = "For a file that is loaded at any address this is not supported yet"
        slot, section = self.stub_slot(target), self.section_at(target)
        _, choosers, known_stubs = self.known
        by_chooser = slot in self.irelative or section == ".iplt" or target in choosers or target in self.irelative.values()      # In a stripped file only the entry for the loader names the chooser.
        who = self.chooser_at(target) or sorted(choosers.get(target, ()))
        need(not by_chooser, f"{begin} {' or '.join(map(naming.shown, who)) or (f'the code at {target:#x}' if target in self.irelative.values() else f'the stub at {target:#x}')}, a function chosen by the loader (GNU_IFUNC). {end}")
        by_stub = slot in self.jump_slots or section in STUBS or target in known_stubs
        if by_stub and (library is None or library):
            return True
        if by_stub and stubs.here(self, target):
            other = stubs.name(self, target) or "a function without a name"
            raise ValueError(f"{begin} {other} through the linker's stub at {target:#x}. This file defines {other} itself, but another file may take over that name. With the joint claim (--joint) you can describe what it does: give --assumed {other}. "
                             f"Or prove its code: give --callee {other} and --callee '{other}_stub at {target:#x} to {target + 16:#x}'")
        need(not by_stub,
             f"{begin} a stub for another library (@plt) at {target:#x}. For a file that is loaded at any address, only a direct call of a function in the same file is supported")
        return False

    def begins(self, begin, target, who, names):
        """Why the unwind table can't be read, or None. ValueError if it shows that no function begins at `target`, to which a function jumps and which nobody compares. A part that the compiler moved away stands on the frame of the function, so
        it doesn't follow the rules for calls. `names`: those in the file for this place; with one, an entry that begins earlier says nothing, for in assembly one entry can hold several functions."""
        from . import exceptions
        try:
            pieces = exceptions.pieces(self.data, target, target + 4) or ()
        except ValueError as why:
            if naming.by_address(who):
                who.unread = str(why)
            return str(why)                                     # Then only the person or the name says what stands there, and the answer tells it.
        for first, stop, fresh in pieces:
            need(first == target or names, f"{begin} {target:#x}, which lies inside the piece of code from {first:#x} to {stop:#x} by the unwind table of the file. No function begins there")
            need(fresh or first != target, f"{begin} {target:#x}. By the unwind table of the file a stack frame stands there already, so this is a part of a function that the compiler moved away, and no function begins there")

    def called(self, name, at, i, count, target, callees, path=(), library=(), tail=False):
        """The function of this file that instruction `i` of `name` calls with a plain BL, one of `callees`. With `callees` None any function of
        the file will do. ValueError for every other target. `path`: the calls that lead to `name`, itself last.
        `tail`: the instruction is a plain B out of the function, a tail call: what it reaches returns to the caller of `name`.
        `library`: the functions of other libraries that may be called through a stub, None for any. For such a call the answer is a Stub."""
        begin, end = f"instruction {i} of {name} " + ("leaves the function by a plain branch (a tail call) to" if tail else "calls"), "For a file that is loaded at any address this is not supported yet"
        from . import own_names
        mine = [n for n in callees or () if isinstance(n, naming.Span) and n.at == target and self.own is not None and own_names.compared(self, n)]
        if mine:
            need(tail or i + 1 < count, f"instruction {i} of {name} is a call at the end of the function, so nothing comes back to it")
            return mine[0]
        if self.guard(target, begin, library):
            try:
                stub = stubs.at(self, target)
            except ValueError as why:
                raise ValueError(f"{begin} {'the linker' + chr(39) + 's stub of a function' if stubs.here(self, target) else 'a function of another library'}: {why}") from None
            need(library is None or any(stub.name == n for n in library if not naming.by_address(n)), f"{begin} {stub}, which was not given with --library. Give --library {stub.name} to allow this call")
            need(tail or i + 1 < count, f"instruction {i} of {name} is a call at the end of the function, so nothing comes back to it")
            return stub
        entries = self.known[0]
        names = sorted(entries.get(target, ()))
        if not names:
            names = [n for n in callees or () if isinstance(n, naming.Span) and n.at == target]
        manual = [n for n in self.assumed if naming.by_address(n) and n.target == target]
        need(names or manual, f"{begin} {target:#x}, an address without a function name in this file. "
             f"To assume its behaviour in the joint claim, give --assumed 'NAME at {target:#x}'. If it never comes back and the statement ends there, give --exit 'NAME at {target:#x}'")
        if manual:
            need(tail or i + 1 < count, f"instruction {i} of {name} is a call at the end of the function, so nothing comes back to it")
            return stubs.Inside(manual[0], target, False, self.begins(begin, target, manual[0], names) if tail else None)
        naming.extent(naming.table(self.data)[0], target)
        again = [n for n in path if self.resolve(n)[0] == target]
        back = target == at or bool(again)
        need(not back or self.again or callees is None, f"{begin} {(again or [name])[0]}, so the function calls itself ({' -> '.join([*path, (again or [name])[0]])}). This is not supported")
        need(tail or i + 1 < count, f"instruction {i} of {name} is a call at the end of the function, so nothing comes back to it")
        if back:
            return (again or [name])[0]
        if callees is None:
            return names[0]
        if assumed := [n for n in self.assumed if not naming.by_address(n) and n in names]:
            return stubs.Inside(assumed[0], target, False, self.begins(begin, target, assumed[0], names) if tail else None)
        given = [n for n in callees if (self.resolve(n)[0] == target if isinstance(n, naming.Named) else n in names)]
        if not given:
            how = naming.hint(self.data, target, (*path, *callees))
            need(how, f"{begin} {target:#x}, which has no usable function name")
            raise ValueError(f"{begin} {' or '.join(map(naming.shown, names))}, which was not given with --callee. Give {how} to allow this call")
        need(len(given) == 1, f"{begin} {target:#x}, which has the names {', '.join(given)}: give only one of them with --callee")
        return given[0]

    def on_code_pages(self, name, at, size):
        """Refuse unless each page that `size` bytes at `at` touch holds code only, and the loader does not make it read-only. Another segment on such a page would replace it."""
        for page in (4096, 65536):
            touched = [load for load in self.loads if load[0] // page <= (at + size - 1) // page and (load[0] + max(load[2], 1) - 1) // page >= at // page]
            need(len(touched) == 1 and touched[0][4] & 7 == R | X, f"{name} shares a page of {page} bytes with something that is not code")
            need(not any(start // page <= (at + size - 1) // page and (start + max(room, 1) - 1) // page >= at // page for start, room in self.closed),
                 f"the loader makes the pages of {name} read-only (RELRO), so the function could not run")

    def read_one(self, name):
        """Address and words of one function whose bytes in memory are those in the file, before its instructions are read."""
        at, size, section = self.resolve(name)
        naming.extent(naming.table(self.data)[0], at)
        need(section, f"{name} is not a function but a chooser (GNU_IFUNC): the loader calls it to learn which function runs")
        from . import own_names
        if not own_names.compared(self, name):          # The stub of a function of this file is code like any other. `alone` decides whether a command may take it.
            need(self.section_names()[section] not in STUBS, f"{name} is a linker stub ({self.section_names()[section]}), not a function")
            self.guard(at, f"the entry of {name} is")
        need(size, naming.no_length(name))
        need(size % 4 == 0 and at % 4 == 0, f"{name} does not consist of whole instructions")
        self.on_code_pages(name, at, size)
        raw = self.bytes(at, size)
        head = self.sections[section]
        need(head[1] == 1 and head[2] & 4 and head[3] <= at and at + size <= head[3] + head[5] and
             self.data[head[4] + at - head[3]:head[4] + at - head[3] + size] == raw, f"{name} does not lie in one code section")
        naming.agree(self.data, name, at, size // 4)
        return at, list(struct.unpack(f"<{size // 4}I", raw))

    def function(self, name, callees=(), ranges=(), library=(), never=(), links=None, registers=False, exits=()):
        """Address in the file and words of one function. A plain BL may go to a function of the same file that is in `callees`, and each function
        that is reached so passes every check of this file, too. `callees` None, for `listing`: any function of the file, and none is followed.
        `library`, `never`, `links`, `registers`, `exits`: see `alone`."""
        need(callees is None or stack_guard.FAIL not in callees,
             f"{stack_guard.FAIL} cannot be given with --callee; use --never {stack_guard.FAIL}")
        done, path = {}, []

        def visit(one):
            if one not in done:
                at, words = self.read_one(one)
                path.append(one)
                for other in alone(one, words, at, ranges, self, callees, tuple(path), library, never, links, registers or callees is None, exits):
                    if callees is not None and other not in path:
                        visit(other)
                path.pop()
                done[one] = at, words
            return done[one]

        result = visit(name)
        spans = sorted((at, at + 4 * len(words), one) for one, (at, words) in done.items())
        for (_, end, one), (start, _, other) in zip(spans, spans[1:]):
            need(end <= start, f"the code of {one} and of {other} overlap in the file")
        return result


STUBS = (".plt", ".plt.sec", ".iplt")
SIGNING_WORDS = {
    0xD503233F: "paciasp", 0xD503237F: "pacibsp",
    0xD50323BF: "autiasp", 0xD50323FF: "autibsp",
    0xD65F0BFF: "retaa", 0xD65F0FFF: "retab",
}


def raw_function(data, name):
    """Parsed File, address in the file, and 32-bit words of one function before checking instructions."""
    file = File(data)
    return file, *file.read_one(name)


def function(data, name, ranges=(), callees=()):
    """Address in the file and 32-bit words of one function whose bytes in memory are those in the file."""
    return File(data).function(name, callees, ranges)


def _adrp_use(word, rd):
    """If `word` is 64-bit `ADD Xm, Xrd, #imm` or an unsigned-offset load or store at `[Xrd, #off]`, return (kind, off, width).
    A store of the address itself is none: then the address is a value, and nobody follows it.
    A load into a vector register has a kind of its own: it may read a named constant, not the stack guard and no address from the loader."""
    if (word & 0xff800000) == 0x91000000 and ((word >> 5) & 31) == rd and (word & 31) < 31:
        off = ((word >> 10) & 0xfff) << (12 if (word >> 22) & 1 else 0)
        return "add", off, 1
    if (word & 0x3f000000) == 0x39000000 and ((word >> 5) & 31) == rd:
        size, opc = (word >> 30) & 3, (word >> 22) & 3
        if opc == 0 and word & 31 != rd:
            return "store", ((word >> 10) & 0xfff) << size, 1 << size
        if opc == 1 or (opc == 2 and size < 3) or (opc == 3 and size < 2):
            return "load", ((word >> 10) & 0xfff) << size, 1 << size
    if (word & 0x3f400000) == 0x3d400000 and ((word >> 5) & 31) == rd:       # LDR of B, H, S, D or Q, unsigned offset
        size = 4 if word >> 23 & 1 else word >> 30
        if size < 4 or word >> 30 == 0:
            return "vector load", ((word >> 10) & 0xfff) << size, 1 << size
    if (word & 0x3f400000) == 0x3d000000 and ((word >> 5) & 31) == rd:       # STR of the same
        size = 4 if word >> 23 & 1 else word >> 30
        if size < 4 or word >> 30 == 0:
            return "store", ((word >> 10) & 0xfff) << size, 1 << size
    return None


# Forms with a number in the instruction: (mask, value, first bits of the register fields). The other bits of the four fields belong to the number.
NUMBER_FORMS = ((0x1f000000, 0x10000000, (0,)),             # ADR, ADRP
                (0x1f800000, 0x12800000, (0,)),             # MOVZ, MOVN, MOVK
                (0x1f800000, 0x11000000, (0, 5)),           # ADD, SUB with a number
                (0x1f800000, 0x12000000, (0, 5)),           # AND, ORR, EOR with a number
                (0x1f800000, 0x13000000, (0, 5)),           # SBFM, BFM, UBFM: shifts and bit fields
                (0x1f000000, 0x0a000000, (0, 5, 16)),       # AND, ORR, EOR, BIC and their like with a shifted register, also MOV of a register: bits 10-15 are the shift
                (0x1f200000, 0x0b000000, (0, 5, 16)),       # ADD, SUB with a shifted register, also CMP and NEG
                (0x3b000000, 0x39000000, (0, 5)),           # load or store, unsigned offset
                (0x3b200000, 0x38000000, (0, 5)),           # load or store, signed offset, also with writeback
                (0x3a000000, 0x28000000, (0, 5, 10)),       # load or store of a pair
                (0x9ff80c00, 0x0f000400, ()))               # MOVI and its like: a number into a vector register, no general register


# Instructions that use a register which stands in none of the four places: CASP and RCWCASP (the second of each pair), LD64B, ST64B and their like (eight in a row),
# MRRS, MSRR and SYSP (pairs). (mask, value). The library has no name for those that were tried, so `listing` refuses them as well. Later extensions of the
# processor may have more of the kind: whoever gives the library a name for such an instruction looks here, too.
MORE_REGS = ((0xbfa07c00, 0x08207c00), (0xbf20fc00, 0x19200c00), (0xfffffc00, 0xf83fd000), (0xfffffc00, 0xf83f9000), (0xffe0ec00, 0xf820a000), (0xffc00000, 0xd5400000))


def _has_reg(word, rd):
    """Whether a register field of `word` equals `rd`: of the forms above only the fields that hold a register, of every other word
    all four places where one can stand (bits 0-4, 5-9, 10-14, 16-20). For the instructions in MORE_REGS always yes. A hint (NOP, BTI, PACIA1716, AUTIASP,
    XPACLRI and their like) has no such place: yes for x16, x17 and x30, which some of them use, and no for every other register. So it may say yes too often; no too often only for an instruction that MORE_REGS lacks."""
    if word & 0xfffff01f == 0xd503201f:
        return word != 0xd503201f and rd in (16, 17, 30)
    if any(word & mask == value for mask, value in MORE_REGS):
        return True
    fields = next((at for mask, value, at in NUMBER_FORMS if word & mask == value), (0, 5, 10, 16))
    return any((word >> at) & 31 == rd for at in fields)


def _control(word):
    """Whether `word` is a branch, call, return or exception instruction (top-level A64 group 101x, excluding 0xd5 system)."""
    return (word & 0x1c000000) == 0x14000000 and (word & 0xff000000) != 0xd5000000


def _outside(file, target, width, ranges, name, joint):
    """Why the code can't use this address, and for one that is written the option that the joint claim has. Without it a reader who has given one constant or variable would not hear of the next."""
    if file is None:
        return "which does not lie in any constant given with --constant"
    why = file.describe_target(target, width, ranges, name)
    option = file.advice(target, True).partition(". If it is a variable, ")[2] if joint and "which cannot be a constant" in why else ""
    return why + (f". If it is a variable, {option}" if option else "")


def _join_why(prefix, why):
    return f"{prefix}, {why}" if why.startswith("which ") else f"{prefix} {why}"


def left_out(words, stops):
    """The instructions from which every run comes to one of `stops`: only ways that a proof leaves out go through them."""
    count, goes = len(words), {}
    for i, word in enumerate(words):
        far = lambda bits, low: i + ((word >> low & (1 << bits) - 1 ^ 1 << bits - 1) - (1 << bits - 1))
        if word >> 26 == 0b000101:
            goes[i] = [far(26, 0)]
        elif word & 0xff000000 == 0x54000000 or word & 0x7e000000 == 0x34000000:       # B.cond, CBZ, CBNZ
            goes[i] = [i + 1, far(19, 5)]
        elif word & 0x7e000000 == 0x36000000:                                          # TBZ, TBNZ
            goes[i] = [i + 1, far(14, 5)]
        elif word & 0xfe000000 == 0xd6000000 and word >> 21 & 3 != 1:                  # RET, BR and what else leaves the function
            goes[i] = [count]
        else:
            goes[i] = [i + 1]
    out = set(stops)
    while more := {i for i in goes if i not in out and all(j in out for j in goes[i])}:
        out |= more
    return out


def strays(words, stops=frozenset(), lands={}):
    """The instructions to which no way through the code leads from the first one. A way ends at `stops`: calls behind which nothing is claimed. It ends at a BRK, too: no step goes
    through one, so a run that comes there is not covered, whatever a handler does then. This looks at the code alone, never at a
    table of the file. None are known (the empty set) if a way comes to a jump through a register or to a branch whose form is not known here, for it could lead anywhere.
    `lands`: {BR of a `switch`: the instructions to which it jumps}, as read from a table. How long the table is, only the author says. So what is found with it must not take a warning from the reader."""
    count, seen, todo = len(words), set(), [0]
    while todo:
        i = todo.pop()
        if i in seen or not 0 <= i < count:
            continue
        seen.add(i)
        if i in stops:
            continue
        word = words[i]
        far = lambda bits, low: i + ((word >> low & (1 << bits) - 1 ^ 1 << bits - 1) - (1 << bits - 1))
        if word >> 26 == 0b000101:                                                      # B
            todo.append(far(26, 0))
        elif word & 0xff000000 == 0x54000000 or word & 0x7e000000 == 0x34000000:        # B.cond, CBZ, CBNZ
            todo += [i + 1, far(19, 5)]
        elif word & 0x7e000000 == 0x36000000:                                           # TBZ, TBNZ
            todo += [i + 1, far(14, 5)]
        elif word in (0xD65F03C0, 0xD65F0BFF, 0xD65F0FFF) or word & 0xFFE0001F == 0xD4200000:       # RET, RETAA, RETAB, BRK
            pass
        elif i in lands and word & 0xFFFFFC1F == 0xD61F0000:                            # BR
            todo += lands[i]
        elif not _control(word) or word >> 26 == 0b100101 or word >> 24 == 0xD4 or word & 0xFFFFFC1F == 0xD63F0000:        # No branch, BL, SVC and its kind, BLR
            todo.append(i + 1)
        else:
            return frozenset()
    return frozenset(range(count)) - seen


def signed_adr(word):
    """The distance in ADR, and in pages in ADRP."""
    return (((word >> 5 & (1 << 19) - 1) << 2 | word >> 29 & 3) ^ 1 << 20) - (1 << 20)


def through_register(word):
    """Whether this is BLR or BR with one of x0 to x30, without a signature."""
    return word & 0xFFDFFC1F == 0xD61F0000 and word >> 5 & 31 != 31


def alone(name, words, at=0, ranges=(), file=None, callees=(), path=(), library=(), never=(), links=None, registers=False, exits=()):
    """The first step of this: a function that uses only its arguments, its stack, and (when `ranges` is given) the named constants.
    Refuse the rest by name. A plain BL, or a plain B out of the function, may go to one of `callees`: see File.called. The names of the called functions, each once.
    `library`: functions of other libraries that may be called through a stub; None for any. `never`: functions whose calls no way of the proof reaches.
    Code that leads only to such a call may take any address in the file. `links`: see stack_guard.check_adrp. `registers`: a plain BLR or BR may stand in the code. Only `listing` and
    `paths`, which judge nothing, and the joint claim, whose statement must say what happens there, ask for that. `exits`: functions at whose first instruction the statement may end. A call of one, or a jump
    into it, is left out here (paths.reached looks at it), but the code before it runs, so it passes every check."""
    called = []
    leaves = lambda i, word: word >> 26 == 0b000101 and not 0 <= i + ((word & 0x3ffffff) ^ 0x2000000) - 0x2000000 < len(words)
    goes = lambda i, word: stack_guard.target(at, i, word | 1 << 31 if leaves(i, word) else word)      # BL and B differ in the highest bit.
    into = lambda some: {i for i, word in enumerate(words) if some and file is not None and (to := goes(i, word)) is not None
                         and ({stubs.name(file, to), *file.known[0].get(to, ())} & {n for n in some if not naming.by_address(n)} or any(naming.by_address(n) and n.target == to for n in some))}
    stops, ends = into(never), into(exits)
    lost = left_out(words, stops) if stops else frozenset()
    # `registers`: not for the older claims. The caller must tell the reader of each call in `skipped`, see paths.reached.
    guards = {i for i, word in enumerate(words) if (to := stack_guard.target(at, i, word)) is not None and stack_guard.fails(file, to)} if file is not None else set()
    beyond = strays(words, stops | ends | guards) if registers and file is not None else frozenset()
    for i, word in enumerate(words):
        if ranges and word in SIGNING_WORDS and not (file is not None and file.signed):
            need(False, f"instruction {i} of {name} signs or checks its return address ({SIGNING_WORDS[word]}). "
                        "Only the joint claim (CertifiedJoint) has room for that together with --constant: give --joint, with `signs := true` in the header. "
                        "Or build without pointer authentication (-mbranch-protection=none), if you can change the build")
        if i in stops or i in ends or file is not None and (to := stack_guard.target(at, i, word)) is not None and stack_guard.fails(file, to):
            continue
        tail = leaves(i, word)
        plain = (word >> 26 == 0b100101 or tail) and file is not None and not (ranges and callees is not None and not callees and not library)
        if plain:
            try:
                other = file.called(name, at, i, len(words), goes(i, word), callees, path, library, tail)
            except ValueError:
                if i not in beyond:
                    raise
                file.skipped.add((name, i))
                continue
            if not isinstance(other, (stubs.Stub, stubs.Inside)) and other not in called:
                called.append(other)
        if not plain and i in beyond and (tail or word >> 26 == 0b100101):
            file.skipped.add((name, i))
            continue
        call = not plain and word >> 26 == 0b100101 or word & 0xfe000000 == 0xd6000000 and word >> 21 & 0b11 != 0b10
        call = call and not (registers and through_register(word))
        jump = not plain and tail
        pc_rel = word & 0x1f000000 == 0x10000000 and i not in lost
        used, unknown, left = (), None, ()
        if pc_rel:
            from tools.open_door import pages
            start = stack_guard.page(at, i, word)
            used, unknown = pages.uses(words, i, stops | ends | guards, ends)
            # The first use is told as the ADRP's, each further one by its own number.
            left = [(i if n == 0 else j, use) for n, (j, *use) in enumerate(used)]
            if file is not None:
                left = [(j, use) for j, use in left if not (stack_guard.check_adrp(file, name, j, use, start, ranges, links) if word >> 31 else stack_guard.check_adr(file, name, j, use, start))]
            if file is not None and file.numbers:            # The address of a function as a number: ADR takes it itself, ADRP with each ADD.
                left = [(j, use) for j, use in left if not (word >> 31 and use[0] == "add" and code_address.whose(file, start + use[1]))]
                if not word >> 31 and word & 31 != 31 and code_address.whose(file, start):
                    pc_rel = False
            if used and not left and unknown is None:
                pc_rel = False
        # `switch`: ADR takes the address of an instruction of this very function, to which BR then adds an entry of a table. Nothing is read there, and the step of ADR
        # gives the address for every load address. Where the jump lands is the statement's business (`lands`).
        if pc_rel and registers and word >> 31 == 0 and word & 31 != 31 and not (far := signed_adr(word)) & 3 and 0 <= i + far // 4 < len(words):
            pc_rel = False
        if pc_rel and ranges:
            rd = word & 31
            disp = signed_adr(word)
            if (word >> 31) == 0:
                target = at + 4 * i + disp
                need(rd < 31, f"instruction {i} of {name} (ADR) writes xzr, which is not supported")
                if not any(s <= target < s + n for s, n in ranges):
                    why = _outside(file, target, 1, ranges, name, registers)
                    need(False, _join_why(f"instruction {i} of {name} (ADR) takes the address {target:#x}", why))
            else:
                need(unknown is None, f"instruction {i} of {name} takes a page address (ADRP), and this command can't follow what the code does with it: {unknown}. "
                                      "For a file that is loaded at any address this is not supported yet")
                for n, (kind, off, width) in left:
                    target = start + off
                    if kind == "add":
                        if not any(s <= target < s + n_ for s, n_ in ranges):
                            why = _outside(file, target, 1, ranges, name, registers)
                            need(False, _join_why(f"instruction {n} of {name} (ADRP + ADD) takes the address {target:#x}", why))
                    elif not any(s <= target and target + width <= s + n_ for s, n_ in ranges):
                        why = _outside(file, target, width, ranges, name, registers)
                        need(False, _join_why(f"instruction {n} of {name} (ADRP + {kind}) {'writes' if kind == 'store' else 'reads'} {width} bytes at {target:#x}", why))
            pc_rel = False
        for found, what in ((pc_rel, "takes an address in the program file (ADR or ADRP)"),
                            (word & 0x3b000000 == 0x18000000, "loads from a place beside the code"),
                            (call, "calls a function or jumps through a register"), (jump, "leaves the function by a plain branch (a tail call)")):
            more = ""
            if found and pc_rel and file is not None and (target := start if not word >> 31 else start + left[0][1][1] if left else None) is not None:
                from tools.open_door import joint
                more = file.advice(target, registers and {"anywhere", "guard", "vars"} <= joint.opened())
            end = "an option must name it" if ", give --" in more else "this is not supported yet"
            need(not found, f"instruction {i} of {name} {what}. For a file that is loaded at any address {end}{more}")
    return called
