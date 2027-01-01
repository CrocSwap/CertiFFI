# SPDX-License-Identifier: Apache-2.0
"""Variables of a program, read with the standard library alone.
In a movable file a variable without a name can be given by address and size. It may be one that is only read.

A named variable is one symbol of type OBJECT with a size, in .data or .bss, or in .rodata if it is only read. A variable that is written must lie in a segment that can be
written, and share no 64 KiB page with another segment or with memory that the program closes after its start (RELRO). What is not clear is refused, with a sentence that says why:
thread-local variables (`errno`: they stand at no fixed address), slots of the loader (.got), symbols without a size.
"""
from dataclasses import dataclass
import re
import struct

from tools.open_door import naming, shifted
from tools.open_door.constants import END, PAGE
from tools.open_door.shifted import DYNAMIC, INTERP, LOAD, R, RELRO, W, X, need, table

SHT_PROGBITS = 1
SHT_SYMTAB = 2
SHT_STRTAB = 3
SHT_NOBITS = 8

SHF_WRITE = 1
SHF_ALLOC = 2
SHF_EXECINSTR = 4
SHF_TLS = 0x400

STT_NOTYPE = 0
STT_OBJECT = 1
STT_SECTION = 3
STT_FILE = 4
STT_TLS = 6

SHN_LORESERVE = 0xFF00


@dataclass(frozen=True)
class Variable:
    name: str
    at: int
    size: int
    section: str
    flags: int
    can_write: bool
    written: bool | None = None
    manual: bool = False
    filled: tuple = ()                # (address, length) of what the loader writes into it before the program starts
    closed: bool = False              # It lies whole in RELRO: closed for writing after the start.
    beside: bool = False              # It only shares a 64 KiB page with RELRO: nobody says whether it is closed.
    until: int | None = None          # Only for `manual`: up to here the file shows nothing else.


def rights(flags):
    """Human-readable segment rights from ELF `p_flags`, e.g. 'RW', 'R', 'RX'."""
    out = ("R" if flags & R else "") + ("W" if flags & W else "") + ("X" if flags & X else "")
    return out or "none"


def _cstr(blob, offset, what):
    need(0 <= offset < len(blob), f"an offset in {what} lies outside its table")
    end = blob.find(b"\0", offset)
    need(end >= 0, f"a name in {what} has no end")
    return blob[offset:end].decode("utf-8", errors="replace")


class StaticFile:
    """A `-static -no-pie` AArch64 ELF64 executable (`ET_EXEC`, no `PT_INTERP`, no `PT_DYNAMIC`)."""

    def __init__(self, data):
        need(data[:7] == b"\x7fELF\x02\x01\x01" and len(data) >= 64,
             "not a little-endian ELF64 file")
        need(not shifted.movable(data),
             "only programs with fixed addresses (-static -no-pie) are supported, not position-independent files (ET_DYN)")
        kind, machine, version, _, heads, sections, _, size, stride, count, wide, many, shstrndx = struct.unpack_from(
            "<HHIQQQIHHHHHH", data, 16)
        need((kind, machine, version, size, stride) == (2, 183, 1, 64, 56),
             "not an ELF64 program for AArch64 with fixed addresses")
        need(0 < count < 0xFFFF, "the file has no usable table of segments")
        need(many > 0 and wide == 64, "the file has no table of sections")
        self.data = data
        segments = table(data, heads, 56, count, "<IIQQQQQQ")
        need(not any(s[0] == INTERP for s in segments),
             "the file names a dynamic loader (PT_INTERP); link with -static -no-pie")
        need(not any(s[0] == DYNAMIC for s in segments),
             "the file has a dynamic section (PT_DYNAMIC); link with -static -no-pie")
        self.loads = [(at, fsz, msz, place, flags)
                      for what, flags, place, at, _, fsz, msz, _ in segments if what == LOAD]
        need(self.loads, "the file has no load segment")
        end = 0
        for at, fsz, msz, place, flags in self.loads:
            need(at >= end and fsz <= msz and at + msz < END and (not fsz or place + fsz <= len(data))
                 and (at - place) % 4096 == 0,
                 "the load segments overlap, are out of order or don't fit the file")
            need(not (flags & X and flags & W), "a load segment can be written and executed")
            end = at + msz
        self.closed = [(s[3], s[6]) for s in segments if s[0] == RELRO]
        self.sections = table(data, sections, 64, many, "<IIQQQQIIQQ")
        need(0 < shstrndx < len(self.sections), "the file has no valid section name table (.shstrtab)")
        _, sh_type, _, _, sh_off, sh_sz, *_ = self.sections[shstrndx]
        need(sh_type == SHT_STRTAB and sh_off + sh_sz <= len(data),
             "the section name table (.shstrtab) is missing or truncated")
        self._shstr = data[sh_off:sh_off + sh_sz]
        self.section_names = [_cstr(self._shstr, s[0], ".shstrtab") for s in self.sections]
        self.symtabs = [s for s in self.sections if s[1] == SHT_SYMTAB]
        need(self.symtabs, "the file has no symbol table (.symtab)")

    def symbol(self, name, address=None):
        """Look up `name` in `.symtab`. Returns `(at, size, shndx)`. Two C files can each have a `static int count`: `address` says which one is meant.
        Refuses missing symbols, duplicate symbols of the same name, non-object / untyped symbols,
        thread-local symbols, symbols with size 0, and symbols outside real sections."""
        matches = []
        raw_name = name.encode("utf-8")
        for _, _, _, _, start, size, link, _, _, stride in self.symtabs:
            need(stride == 24 and size % 24 == 0 and start + size <= len(self.data)
                 and 0 < link < len(self.sections),
                 "the symbol table (.symtab) has a wrong form")
            _, str_type, _, _, texts_off, texts_len, *_ = self.sections[link]
            need(str_type == SHT_STRTAB and texts_off + texts_len <= len(self.data),
                 "the string table of .symtab has a wrong form")
            texts = self.data[texts_off:texts_off + texts_len]
            for label, info, _, shndx, at, sym_size in table(self.data, start, 24, size // 24, "<IBBHQQ"):
                sym_type = info & 0xF
                if sym_type in (STT_SECTION, STT_FILE):
                    continue
                need(label < len(texts), "a name in .symtab lies outside .strtab")
                end = texts.find(b"\0", label)
                need(end >= 0, "a name in .symtab has no end")
                if texts[label:end] == raw_name:
                    matches.append((at, sym_size, sym_type, shndx))
        need(matches, f"the file has no symbol named {name} in .symtab")
        places = ", ".join(f"{at:#x}" for at, *_ in sorted(matches))
        if address is not None:
            matches = [m for m in matches if m[0] == address]
            need(matches, f"no symbol named {name} stands at {address:#x}. The file has it at {places}")
        need(len(matches) == 1, f"the file has {len(matches)} symbols named {name}, at {places}. Say which one: {name}=ADDRESS")
        at, sym_size, sym_type, shndx = matches[0]
        need(sym_type != STT_TLS, f"{name} is a thread-local variable (STT_TLS), not at one fixed address")
        need(sym_type != STT_NOTYPE,
             f"{name} is an untyped symbol without a variable size in .symtab (STT_NOTYPE, size {sym_size})")
        need(sym_type == STT_OBJECT,
             f"{name} is not a variable (symbol type {sym_type}, expected STT_OBJECT)")
        need(sym_size > 0, f"{name} has size 0 in .symtab")
        need(0 < shndx < len(self.sections) and shndx < SHN_LORESERVE,
             f"{name} does not lie in a section of the file (section index {shndx})")
        return at, sym_size, shndx


class MovedFile(StaticFile):
    """A file that Linux may load at any address, read by shifted.File. Every address here is the one in the file, so a distance from the load address.

    Linux moves the whole file by a multiple of the page size of the running system, and PAGE is a multiple of each such size. So two places on different pages of PAGE
    bytes in the file are on different pages in memory. The loader may write into a variable before the program starts: nothing is said about its content anyway."""

    def __init__(self, file):
        self.data, self.sections, self.loads, self.closed = file.data, file.sections, file.loads, file.closed
        self.section_names = file.section_names()
        self.symtabs = [s for s in file.sections if s[1] == SHT_SYMTAB]
        self.written = file.written
        self.copied = {at for at, kind, _, _ in file.relocations if kind == shifted.COPY}
        # What the loader may write while the program runs, at the first use of a function or of a thread's variable. Normally all of it lies in .got.
        self.later = [(at, shifted.SIZES[kind]) for at, kind, _, _ in file.relocations if kind in (1026, 1031)]
        self.later += [(file.tags[tag], size) for tag, size in ((shifted.PLTGOT, 24), (shifted.TLSDESC_GOT, 8)) if tag in file.tags]

    def symbol(self, name, address=None):
        if self.symtabs:
            at, size, section = super().symbol(name, address)
        else:
            # A stripped file may still export this object.
            hits = {(at, size, i) for n, typ, at, size, i in naming.definitions(self)
                    if n == name and typ == STT_OBJECT and size and 0 < i < len(self.sections)
                    and (address is None or at == address)}
            need(hits, f"the file has no symbol table (.symtab) and no matching variable {name} in .dynsym")
            need(len(hits) == 1, f"the file has several variables named {name}. Say which one: {name}=ADDRESS")
            (at, size, section), = hits
        need(not any(at <= place < at + size for place in self.copied),
             f"{name} is a variable of another library: the loader makes a copy of it in this file, and the library uses the copy, too. This is not supported yet")
        return at, size, section


def _overlaps_relro(file, at, size):
    lo_page = at // PAGE
    hi_page = (at + size - 1) // PAGE
    for start, room in file.closed:
        if start // PAGE <= hi_page and (start + max(room, 1) - 1) // PAGE >= lo_page:
            return True
    return False


def _on_its_pages(file, at, size):
    """The load segments on the 64 KiB pages of the variable, its own included: the rights of each of them can hold there."""
    return [load for load in file.loads
            if load[0] // PAGE <= (at + size - 1) // PAGE and (load[0] + max(load[2], 1) - 1) // PAGE >= at // PAGE]


def location(file, name, at, size):
    """A manually named variable must occupy unclaimed bytes in one section: .data or .bss, or .data.rel.ro, which can only be read.
    The loader may have written addresses into it, as into a variable with a name: nothing is said about its content. Each such word lies in it whole or not at all."""
    need(isinstance(file, MovedFile), f"{name}: NAME=ADDRESS:BYTES is only for a file loaded at any address")
    need(at is not None and at > 0 and size > 0 and at + size <= END, f"{name}: give a positive address and size ending at or below 2^54")
    sections = [i for i, h in enumerate(file.sections) if h[2] & SHF_ALLOC and at < h[3] + h[5] and h[3] < at + size and h[5]]
    need(len(sections) == 1 and file.section_names[sections[0]] in (".data", ".bss", ".data.rel.ro"),
         f"{name} ({at:#x}, {size} bytes) must lie inside one .data, .bss or .data.rel.ro section")
    for start, length in file.later:
        need(at + size <= start or start + length <= at, f"{name} overlaps {length} bytes at {start:#x}, which the loader may write while the program runs")
    for start, length in file.written:
        if at + size <= start or start + length <= at:
            continue
        need(start not in file.copied, f"{name} overlaps a variable of another library at {start:#x}: the loader makes a copy of it in this file, and the library uses the copy, too. This is not supported yet")
        need(at <= start and start + length <= at + size,
             f"{name} overlaps only a part of the {length} bytes that the loader writes at {start:#x}. Give the address and size of the whole variable")
    for symbol, kind, start, length, index in naming.definitions(file):
        if symbol and not (kind == STT_NOTYPE and symbol.startswith("$")) and index < SHN_LORESERVE and at < start + max(1, length) and start < at + size:
            raise ValueError(f"{name} overlaps the symbol {naming.shown(symbol)} at {start:#x}. Give the variable by name")
    return sections[0]


def one(file, name, written=None, address=None, length=None):
    """Inspect one variable `name` in `file`.
    `written`: True (must be writable), False (read-only access), or None (read-only or writable,
    recording `can_write` for kernel comparison against the statement)."""
    if length is None:
        at, size, shndx = file.symbol(name, address)
    else:
        at, size, shndx = address, length, location(file, name, address, length)
    need(at > 0, f"{name} begins at address 0")
    need(at + size <= END, f"{name} ends above 2^54")
    if size in (1, 2, 4, 8):
        need(at % size == 0, f"{name} at {at:#x} is not aligned to its size {size}")

    sec_name = file.section_names[shndx]
    _, sh_type, sh_flags, sh_addr, _, sh_size, *_ = file.sections[shndx]
    need(sh_addr <= at and at + size <= sh_addr + sh_size,
         f"{name} ({at:#x}, {size} bytes) does not fit inside section {sec_name}")
    need(sh_flags & SHF_ALLOC, f"{name} lies in section {sec_name}, which is not loaded into memory (missing SHF_ALLOC)")
    need(not (sh_flags & SHF_TLS), f"{name} lies in thread-local section {sec_name} (SHF_TLS), not at one fixed address")
    need(not (sh_flags & SHF_EXECINSTR), f"{name} lies in executable section {sec_name} (SHF_EXECINSTR)")
    need(sh_type in (SHT_PROGBITS, SHT_NOBITS),
         f"{name} lies in section {sec_name} of unsupported type {sh_type} (expected .data or .bss)")
    need(sec_name not in (".got", ".got.plt", ".plt") and not sec_name.startswith(".got."),
         f"{name} lies in loader table section {sec_name}")

    home = [load for load in file.loads if load[0] <= at and at + size <= load[0] + load[2]]
    need(len(home) == 1, f"{name} does not lie in one load segment")
    (seg_start, seg_fsz, _, _, flags), = home
    need(flags & R, f"{name} lies in a load segment that cannot be read")
    if sh_type == SHT_PROGBITS:
        need(at + size <= seg_start + seg_fsz,
             f"{name} goes beyond the file bytes of its load segment")

    in_relro = _overlaps_relro(file, at, size)
    whole = any(start <= at and at + size <= start + room for start, room in file.closed)
    near = _on_its_pages(file, at, size)
    need(all(load[4] & R for load in near), f"{name} shares a page of {PAGE} bytes with a segment that cannot be read, so it may be that it cannot be read")
    shared = len(near) != 1
    is_rodata = sec_name == ".rodata" or sec_name.startswith(".rodata.")
    is_relro_sec = sec_name == ".data.rel.ro" or sec_name.startswith(".data.rel.ro.")
    is_data_or_bss = (
        sec_name in (".data", ".bss")
        or (sec_name.startswith(".data.") and not is_relro_sec)
        or sec_name.startswith(".bss.")
    )
    can_write = (
        is_data_or_bss
        and bool(sh_flags & SHF_WRITE)
        and bool(flags & W)
        and not bool(flags & X)
        and not in_relro
        and not is_relro_sec
        and not shared
    )

    if written is True or length is not None and not (in_relro or is_relro_sec):          # In RELRO it can be read, as with a name: `can_write` is false.
        need(not is_rodata, f"{name} lies in {sec_name}, which is read-only and cannot be written")
        need(not (is_relro_sec or in_relro),
             f"{name} lies in or shares a {PAGE}-byte page with RELRO ({sec_name}), which cannot be written")
        need(sh_flags & SHF_WRITE, f"{name} lies in section {sec_name}, which is not writable (missing SHF_WRITE)")
        need(is_data_or_bss, f"{name} lies in section {sec_name}, not in .data or .bss")
        need(flags & W, f"{name} lies in a load segment without write permission ({rights(flags)})")
        need(not shared, f"{name} shares a page of {PAGE} bytes with another segment, so it may be that it cannot be written")
    else:
        need(is_data_or_bss or is_rodata or is_relro_sec,
             f"{name} lies in section {sec_name}, not in .data, .bss or .rodata")

    filled = tuple(sorted({(start, n) for start, n in file.written if at < start + n and start < at + size})) if isinstance(file, MovedFile) else ()
    until = min([sh_addr + sh_size, *(start for symbol, kind, start, _, index in naming.definitions(file)
                                      if symbol and not (kind == STT_NOTYPE and symbol.startswith("$")) and index == shndx and start >= at + size)]) if length is not None else None
    return Variable(name=name, at=at, size=size, section=sec_name, flags=flags,
               can_write=can_write, written=written, manual=length is not None, filled=filled, closed=whole, beside=in_relro and not whole, until=until)


def filled_lines(found):
    """What the loader has written into the variables before the program starts."""
    out = []
    for v in found:
        if v.filled:
            places = ", ".join(f"{start:#x}" for start, _ in v.filled[:4]) + (f" and {len(v.filled) - 4} more" if len(v.filled) > 4 else "")
            out.append(f"  {v.name}: the loader writes {sum(n for _, n in v.filled)} bytes into it before the program starts, at {places}. If this is an address of the file, it moves with the load address: "
                       "a condition in `allowed` that gives it as a fixed number can hold for one load address only.")
        if v.closed:
            out.append(f"  {v.name}: closed for writing after the start (RELRO).")
        if v.beside:
            out.append(f"  {v.name}: it shares a 64 KiB page with memory that is closed after the start (RELRO), so the statement may only read it.")
    return out


def read(data, wanted, codes=()):
    """Read variables `wanted` from ELF `data`.
    `wanted`: `(name, written, address)` each, with a fourth item for a manual byte count; `written` is None if nobody has said it, `address` is None if the name is enough.
    `codes`: iterable of `(func_name, address, instruction_count)` to check disjointness from code."""
    file = MovedFile(shifted.File(data)) if shifted.movable(data) else StaticFile(data)
    out = []
    for item in wanted:
        new = one(file, *item)
        for old in out:
            if new.manual or old.manual:
                need(new.name != old.name, f"{new.name} is named twice")
            need((old.name, old.at) != (new.name, new.at), f"{new.name} is named twice")
            need(old.at + old.size <= new.at or new.at + new.size <= old.at,
                 f"{old.name} ({old.at:#x}, {old.size} bytes) and {new.name} ({new.at:#x}, {new.size} bytes) overlap")
        for code, start, count in codes:
            need(new.at + new.size <= start or start + 4 * count <= new.at,
                 f"{new.name} shares bytes with the code of {code}")
        out.append(new)
    return out


def asked(text):
    """NAME, NAME=ADDRESS or NAME=ADDRESS:BYTES. Only the last one supplies an extent."""
    manual = re.fullmatch(r"([A-Za-z_][A-Za-z0-9_.$]*)=(0x[0-9a-fA-F]{1,16}|[0-9]{1,20}):([0-9]{1,20})", text, re.A)
    if manual:
        return manual[1], None, int(manual[2], 16 if manual[2].startswith("0x") else 10), int(manual[3])
    form = re.fullmatch(r"([A-Za-z_][A-Za-z0-9_.$]*)(?:=(0x[0-9a-fA-F]+|0|[1-9][0-9]*))?", text, re.A)
    need(form, f"{text}: write NAME, NAME=ADDRESS if the file has several of that name, or NAME=ADDRESS:BYTES if unnamed")
    return form[1], None, int(form[2], 0) if form[2] else None


def lines(found, written):
    """What `check` says about the variables. `written`: for each one whether the statement says that it may change (judge.lean has read it there)."""
    if not found:
        return []
    notices = [f"  A person chose the name {v.name}, the address {v.at:#x} and the size ({v.size} bytes). No symbol table confirms this choice. "
               f"No symbol and no end of the section comes before {v.until:#x}, but that is no sign that the variable is that long." for v in found if v.manual]
    return ["VARIABLES OF THE PROGRAM. The kernel compared the names, addresses and sizes with the statement." if notices else
            "VARIABLES OF THE PROGRAM. This script read name, address and size from the symbol table, and the kernel compared them with the statement:",
            *notices,
            *(f"  {v.name} at {v.at:#x}, {v.size} byte{'s' if v.size != 1 else ''}, {v.section}, {'may change' if w else 'only read'}" for v, w in zip(found, written, strict=True)),
            *filled_lines(found),
            "The statement holds for every content of them that its own condition on the call (`allowed`) permits. It does not show the following. Say it in your answer:",
            "- It holds only if nothing else changes them during the call: no other thread, no signal handler, no device. A run that is interrupted is not covered;",
            "- What they contain when the program starts, and whether a content can occur;",
            "- It covers no call in which memory that the function may change, by an argument or on its stack, overlaps one of them, nor one with an argument that points into a variable that may change;",
            "- Whether the variable of this name is the one that you mean in the C code."]
