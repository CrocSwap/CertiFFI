# SPDX-License-Identifier: Apache-2.0
"""The constants of a program file: tables and texts that nobody changes while the program runs.

A constant lies in one load segment that cannot be written, and no other segment shares a page with it, so Linux maps its bytes from the file
as they stand there. The loader and the start code of the program write only to memory that can be written: they do not first make a page writable.

`read` takes the bytes from the file and refuses every place for which this is not sure. A proof never supplies them. Everything here only reads the
file and refuses. It uses the standard library alone."""
import struct
from dataclasses import dataclass

from tools.open_door import shifted
from tools.open_door.shifted import DYNAMIC, INTERP, LOAD, LOADERS, R, RELRO, W, X, need, table

END = 2**54             # A constant ends at or below this distance from the load address, as the claim asks.
PAGE = 65536            # The largest page of Linux on AArch64. The smaller ones, 4,096 and 16,384, divide it.


@dataclass(frozen=True)
class Constant:
    name: str
    at: int             # The distance from the load address. For a file with fixed addresses, the address itself.
    raw: bytes


class Fixed(shifted.File):
    """A program with fixed addresses (ELF type 2). It must keep the same rules for its segments, and for the tables for the loader if it has them."""

    def __init__(self, data):
        need(data[:7] == b"\x7fELF\x02\x01\x01" and len(data) >= 64, "not a little-endian ELF64 file")
        kind, machine, version, _, heads, sections, _, size, stride, count, wide, many, _ = struct.unpack_from("<HHIQQQIHHHHHH", data, 16)
        need((kind, machine, version, size, stride) == (2, 183, 1, 64, 56), "not an ELF64 program for AArch64 with fixed addresses")
        need(0 < count < 0xffff and (wide == 64 or not many), "the file has no usable table of segments")
        self.data = data
        segments = table(data, heads, 56, count, "<IIQQQQQQ")
        self.sections = table(data, sections, 64, many, "<IIQQQQIIQQ")
        self.loads = [(at, size, room, place, flags) for what, flags, place, at, _, size, room, _ in segments if what == LOAD]
        need(self.loads, "the file has no load segment")
        end = 0
        for at, size, room, place, flags in self.loads:
            need(at >= end and size <= room and at + room < END and (not size or place + size <= len(data)) and (at - place) % 4096 == 0,
                 "the load segments overlap, are out of order or don't fit the file")
            need(not flags & X or not flags & W, "a load segment can be written and executed")
            end = at + room
        self.closed = [(s[3], s[6]) for s in segments if s[0] == RELRO]
        named = [data[s[2]:s[2] + s[5]] for s in segments if s[0] == INTERP]
        need(len(named) < 2 and all(n in LOADERS for n in named), "the file names a loader that this script does not know")
        # A static program has no table for the loader. Its start code stores to its own table of addresses, and such a store can't change a read-only page.
        if named or any(s[0] == DYNAMIC for s in segments):
            self.changed(segments)


def with_loader(data):
    """Whether this is a program with fixed addresses that uses shared libraries: Linux starts a loader before it, and the loader writes into its memory."""
    if data[:7] != b"\x7fELF\x02\x01\x01" or len(data) < 64 or struct.unpack_from("<H", data, 16)[0] != 2:
        return False
    heads, = struct.unpack_from("<Q", data, 32)
    stride, count = struct.unpack_from("<HH", data, 54)
    need(stride == 56, "the file has no usable table of segments")
    return any(s[0] in (INTERP, DYNAMIC) for s in table(data, heads, 56, count, "<IIQQQQQQ"))


def code(data, name, at, words):
    """For a program with fixed addresses and shared libraries: refuse unless the loader leaves the code alone. `Fixed` has read every place that it writes, and each lies in a
    segment that can be written. What it closes when it is done (RELRO) loses the right to be executed, too. Any other file passes."""
    if not with_loader(data):
        return
    file, size = Fixed(data), 4 * len(words)
    need(file.bytes(at, size) == struct.pack(f"<{len(words)}I", *words), f"Linux maps other bytes at the place of {name}")
    for page in (4096, 16384, PAGE):
        touched = [s for s in file.loads if s[0] // page <= (at + size - 1) // page and (s[0] + max(s[2], 1) - 1) // page >= at // page]
        need(len(touched) == 1 and touched[0][4] & 7 == R | X, f"{name} shares a page of {page} bytes with something that is not code")
        need(not any(start // page <= (at + size - 1) // page and (start + max(room, 1) - 1) // page >= at // page for start, room in file.closed),
             f"the loader makes the pages of {name} read-only (RELRO), so the function could not run")


LOADED = ("the loader leaves this program at its addresses. It writes only to the places that the file names for this: in its relocation tables, the start of its table of addresses "
          "for calls, and the loader's own table. This script has read them all, and each lies in a segment that is not code.")


def opened(data):
    """The segments of the file, or ValueError. For a file that is loaded at any address, `shifted.File` has read all relocations, too."""
    return shifted.File(data) if shifted.movable(data) else Fixed(data)


def places(file, name):
    """{(place, size)} of all variables and tables with this name in the file's tables of symbols."""
    found = set()
    for _, kind, _, _, start, size, link, _, _, stride in file.sections:
        if kind not in (2, 11):
            continue
        need(stride == 24 and size % 24 == 0 and link < len(file.sections), "a table of symbols has a wrong form")
        _, _, _, _, texts, length, *_ = file.sections[link]
        texts = file.data[texts:texts + length]
        for label, info, _, section, at, size in table(file.data, start, 24, size // 24, "<IBBHQQ"):
            if info & 15 == 1 and 0 < section < len(file.sections):
                end = texts.find(b"\0", label)
                need(end >= 0, "a name in the table of symbols has no end")
                if texts[label:end] == name.encode():
                    found.add((at, size))
    return found


def symbol(file, name):
    """Place and size of the one variable or table with this name in the file's table of symbols."""
    found = places(file, name)
    need(found, f"the file has no table or variable named {name}")
    need(len(found) == 1, f"the file has {len(found)} tables or variables named {name}, at {', '.join(f'{at:#x}' for at, _ in sorted(found))}")
    return found.pop()


def one(file, name, at, size):
    """The bytes of one constant, if nobody can change them."""
    need(size > 0, f"{name} has no bytes")
    need(at > 0, f"{name} begins at distance 0, where the head of the file stands")
    need(at + size <= END, f"{name} ends above 2^54")
    home = [load for load in file.loads if load[0] <= at and at + size <= load[0] + load[2]]
    need(home, f"{name} does not lie in one load segment")
    (start, inside, _, _, flags), = home
    need(flags & R, f"{name} lies in memory that can't be read")
    need(not flags & W, f"{name} lies in memory that can be written, so its bytes can change before the call")
    need(at + size <= start + inside, f"{name} goes beyond the bytes that the file has for its segment")
    touched = [load for load in file.loads if load[0] // PAGE <= (at + size - 1) // PAGE and (load[0] + max(load[2], 1) - 1) // PAGE >= at // PAGE]
    need(len(touched) == 1, f"{name} shares a page of {PAGE} bytes with another segment, so other bytes can stand there, or it can be written")
    need(not any(start // PAGE <= (at + size - 1) // PAGE and (start + max(room, 1) - 1) // PAGE >= at // PAGE for start, room in file.closed),
         f"{name} shares a page of {PAGE} bytes with memory that the loader writes first and closes later (RELRO)")
    return Constant(name, at, file.bytes(at, size))


def read(data, wanted, codes):
    """The constants `wanted`, (name, place, number of bytes) each, in this order. `codes`: (name, address, number of instructions) of the function and
    of every function that it calls. ValueError with the reason if one of them is no constant, stands there twice or shares a byte with the code."""
    file, out = opened(data), []
    for name, at, size in wanted:
        new = one(file, name, at, size)
        for old in out:
            need(old.name != name, f"{name} is named twice")
            need((old.at, len(old.raw)) != (at, size), f"{old.name} and {name} are the same bytes. Name them once")
        for code, start, count in codes:
            need(at + size <= start or start + 4 * count <= at, f"{name} shares bytes with the code of {code}")
        out.append(new)
    return out
