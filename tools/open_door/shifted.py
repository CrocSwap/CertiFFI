# SPDX-License-Identifier: Apache-2.0
"""What is trusted when a program or library may be loaded at any address.

Linux and the loader place the whole file moved by one distance, a multiple of 4,096. They write only to the places that
the file names for this: in its relocation tables, the start of its table of addresses for calls, and the loader's own
table. This script has read them all, and each lies in a segment that is not code.

`check` quotes these lines. Everything below only reads the file and refuses. It uses the standard library alone."""
import struct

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
            need(at >= end and size <= room and at + room < 2**54 and place + size <= len(data) and (at - place) % 4096 == 0,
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
            for at, info, _ in struct.iter_unpack("<QQq", raw):
                kind = info & 0xffffffff
                need(kind in SIZES or kind == COPY, f"a relocation has the type {kind}, which this script does not know")
                if kind == COPY:
                    need(SYMTAB in tags, "a relocation copies a symbol, and there are none")
                    self.outside(at, struct.unpack("<Q", self.bytes(tags[SYMTAB] + 24 * (info >> 32) + 16, 8))[0])
                else:
                    self.outside(at, SIZES[kind])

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
            need(any(start <= at and at + size <= start + room and flags & W for start, _, room, _, flags in self.loads),
                 f"the loader writes {size} bytes at {at:#x}, which is code or not in a segment that can be written")

    def names(self):
        """(name, address, size, section) of each function that the file defines, without a section for a chooser: from the table of all symbols, or, if it was
        removed, from the table of those that other files can use."""
        for wanted in (2, 11):
            for _, kind, _, _, start, size, link, _, _, stride in self.sections:
                if kind != wanted:
                    continue
                need(stride == 24 and size % 24 == 0 and link < len(self.sections), "a table of symbols has a wrong form")
                _, _, _, _, texts, length, *_ = self.sections[link]
                texts = self.data[texts:texts + length]
                for label, info, _, section, at, size in table(self.data, start, 24, size // 24, "<IBBHQQ"):
                    if info & 15 in (2, 10) and 0 < section < len(self.sections):
                        yield texts[label:texts.find(b"\0", label)].decode("utf-8", "replace"), at, size, section if info & 15 == 2 else None
                return


def function(data, name):
    """Address in the file and 32-bit words of one function whose bytes in memory are those in the file."""
    file = File(data)
    found = {(at, size, section) for n, at, size, section in file.names() if n == name}
    need(len(found) == 1, f"the file has {len(found) or 'no'} function{'s' if len(found) > 1 else ''} named {name}")
    (at, size, section), = found
    need(section, f"{name} is not a function but a chooser (GNU_IFUNC): the loader calls it to learn which function runs")
    need(size and size % 4 == 0 and at % 4 == 0, f"{name} does not consist of whole instructions")
    for page in (4096, 65536):
        touched = [load for load in file.loads if load[0] // page <= (at + size - 1) // page and (load[0] + max(load[2], 1) - 1) // page >= at // page]
        need(len(touched) == 1 and touched[0][4] & 7 == R | X, f"{name} shares a page of {page} bytes with something that is not code")
        need(not any(start // page <= (at + size - 1) // page and (start + max(room, 1) - 1) // page >= at // page for start, room in file.closed),
             f"the loader makes the pages of {name} read-only (RELRO), so the function could not run")
    raw = file.bytes(at, size)
    head = file.sections[section]
    need(head[1] == 1 and head[2] & 4 and head[3] <= at and at + size <= head[3] + head[5] and
         data[head[4] + at - head[3]:head[4] + at - head[3] + size] == raw, f"{name} does not lie in one code section")
    words = list(struct.unpack(f"<{size // 4}I", raw))
    alone(name, words)
    return at, words


def alone(name, words):
    """The first step of this: a function that uses only its arguments and the stack. Refuse the rest by name."""
    for i, word in enumerate(words):
        call = word >> 26 == 0b100101 or word & 0xfe000000 == 0xd6000000 and word >> 21 & 0b11 != 0b10
        jump = word >> 26 == 0b000101 and not 0 <= i + ((word & 0x3ffffff) ^ 0x2000000) - 0x2000000 < len(words)
        for found, what in ((word & 0x1f000000 == 0x10000000, "takes an address in the program file (ADR or ADRP)"),
                            (word & 0x3b000000 == 0x18000000, "loads from a place beside the code"),
                            (call, "calls a function or jumps through a register"), (jump, "leaves the function by a plain branch (a tail call)")):
            need(not found, f"instruction {i} of {name} {what}. For a file that is loaded at any address this is not supported yet")
