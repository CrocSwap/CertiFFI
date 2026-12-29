# SPDX-License-Identifier: Apache-2.0
"""Calls of functions in other libraries, in a file that Linux may load at any address.

The linker writes a stub for each such function: it loads an address from a slot of the file and jumps there. The loader writes the address into the slot. The file
names the function in the relocation of the slot, and only there: what tools print as `strlen@plt` is made from it.

`at` says which function a stub stands for, or refuses. Everything here only reads the file. It uses the standard library alone."""
from dataclasses import dataclass
import struct

from tools.open_door import stack_guard

BIND_NOW, FLAGS, FLAGS_1 = 24, 30, 0x6ffffffb
VERSYM, VERNEED, VERNEEDNUM = 0x6ffffff0, 0x6ffffffe, 0x6fffffff
BTI_C, BR_X17 = 0xD503245F, 0xD61F0220
CURE = "Link the program with -z now"
PAGE = 65536                # As in constants.py, which can't be imported here: the largest page of Linux on AArch64.


@dataclass(frozen=True)
class Stub:
    name: str                   # The function, as the loader looks for it.
    at: int                     # The stub, and the slot that it reads, in the file.
    slot: int
    version: str | None         # What the file asks for: strlen of version GLIBC_2.17 from libc.so.6. None if it doesn't say.
    library: str | None

    def __str__(self):
        return self.name + (f" (version {self.version} from {self.library})" if self.version else " (the file doesn't say from which library)")


@dataclass(frozen=True)
class Inside:
    """A function of a program with fixed addresses that is assumed to be what its name says, though its code, or that of its choices, is in the file."""
    name: str
    at: int                     # Its code or, for a chooser (GNU_IFUNC), the linker's stub.
    chosen: bool
    slot = None


# Functions of the file itself that may have the library's contract of the same name in a file that is loaded at any address.
OWN = ("__errno_location",)


def need(true, what):
    if not true:
        raise ValueError(what)


def at_once(file):
    """Whether the loader fills all slots before the program starts. Otherwise the first call of each function runs the loader's own code."""
    return BIND_NOW in file.tags or bool(file.tags.get(FLAGS, 0) & 8) or bool(file.tags.get(FLAGS_1, 0) & 1)


def slot_of(file, address):
    """The slot, if the stub at `address` has the one form that this script knows:
    [bti c;] adrp x16, SLOT; ldr x17, [x16, SLOT]; add x16, x16, SLOT; br x17."""
    slot = file.stub_slot(address)
    need(slot is not None and address % 4 == 0, f"the stub at {address:#x} has a form that this script does not know")
    skip = file.bytes(address, 4) == struct.pack("<I", BTI_C)
    rest = struct.unpack("<2I", file.bytes(address + 4 * skip + 8, 8))
    need(rest == (0x91000210 | (slot & 0xfff) << 10, BR_X17), f"the stub at {address:#x} has a form that this script does not know")
    file.on_code_pages(f"the stub at {address:#x}", address, 4 * skip + 16)
    return slot


def version(file, number):
    """(version, library) that the file asks for with this symbol, or (None, None)."""
    if not {VERSYM, VERNEED, VERNEEDNUM} <= set(file.tags):
        return None, None
    asked = struct.unpack("<H", file.bytes(file.tags[VERSYM] + 2 * number, 2))[0] & 0x7fff
    if asked < 2:
        return None, None
    text = lambda label: stack_guard.text(file, label)
    at, found = file.tags[VERNEED], []
    for _ in range(file.tags[VERNEEDNUM]):
        kind, count, library, first, onward = struct.unpack("<HHIII", file.bytes(at, 16))
        need(kind == 1, "the table of the versions that the file asks for has a wrong form")
        one = at + first
        for _ in range(count):
            _, _, other, name, step = struct.unpack("<IHHII", file.bytes(one, 16))
            if other & 0x7fff == asked:
                found.append((text(name), text(library)))
            one += step
        at += onward
    need(len(found) == 1, f"the file has {len(found) or 'no'} entries for the version number {asked} of a symbol")
    return found[0]


def name(file, address):
    """The name for which the loader fills the slot of the stub at `address`, or None. Enough for a call that no way of a proof reaches; for others see `at`."""
    slot = file.stub_slot(address)
    if slot is None or not {stack_guard.STRTAB, stack_guard.SYMTAB} <= set(file.tags):
        return None
    found = [stack_guard.symbol(file, number) for place, kind, number, _ in file.relocations if place == slot and kind in (stack_guard.JUMP_SLOT, stack_guard.GLOB_DAT)]
    return found[0] or None if len(found) == 1 else None


def names(file, start, words):
    """{address: {name}} of the stubs that a function at `start` calls."""
    return {to: {other} for i, word in enumerate(words) if (to := stack_guard.target(start, i, word)) is not None and (other := name(file, to))}


def inside(data, address, library):
    """What a call to `address` reaches in a program with fixed addresses, if that is one of `library`: a Stub, an Inside, or None. ValueError if it is not certain."""
    from tools.open_door import constants, listing
    sections, segments = listing.tables(data)
    entries, picked = {}, {}
    listing.linked._symbols(data, sections, set(), entries, picked)
    ifunc = listing.linked._stub(data, sections, segments, picked, address)
    chosen, file = set(ifunc) & set(library), constants.Fixed(data) if constants.with_loader(data) else None
    if file and not ifunc and name(file, address) is not None:           # A symbol may name the function AT its stub. What counts is the entry for the loader.
        stub = at(file, address) if name(file, address) in library else None
        return stub
    # A second name at the stub does not count. The entry for the IFUNC gives the address of its chooser, and the symbol table the name.
    mine = chosen if ifunc else entries.get(address, set()) & set(library)
    need(len(mine) < 2, f"{' and '.join(sorted(mine))} are names of one address, {address:#x}. Give one of them with --library")
    if mine:
        listing.in_memory(data, sections, segments, *mine, address, bool(chosen))
    return Inside(*mine, address, bool(chosen)) if mine else None


def called(file, function):
    """{number of the instruction: Stub} of the calls through stubs in `function`, and of a plain jump into a stub at its end, without those of __stack_chk_fail and those that `at` refuses."""
    start, words = file.read_one(function)
    out = {}
    for i, word in enumerate(words):
        jump = word >> 26 == 0b000101        # BL and B differ in the highest bit.
        if (to := stack_guard.target(start, i, word | jump << 31)) is not None and name(file, to) not in (None, stack_guard.FAIL):
            try:
                out[i] = at(file, to)
            except ValueError:
                pass            # `File.called` says why, if a way needs this call.
    return out


def at(file, address, late=False):
    """The Stub at `address`. ValueError unless it is certain which name the loader looks for, that it does so before the program starts, and that the slot is
    closed for writing afterwards. `late` lets a file through that does it only at the first call. No command offers that: it needs a sentence in the
    answer of `check` that nobody has allowed yet."""
    slot = slot_of(file, address)
    here = [r for r in file.relocations if r[0] == slot]
    need(len(here) == 1 and len(stack_guard._overlapping_relocs(file, slot, 8)) == 1 and sum(slot < s + n and s < slot + 8 for s, n in file.written if (s, n) != (slot, 8)
         and s != file.tags.get(3)) == 0, f"the slot {slot:#x} of the stub at {address:#x} has {len(here) or 'no'} entries for the loader, or another one overlaps it")
    (_, kind, number, addend), = here
    need(kind in (stack_guard.JUMP_SLOT, stack_guard.GLOB_DAT) and number and not addend,
         f"the entry for the loader at {slot:#x} doesn't simply name a function (type {kind}, addend {addend})")
    name = stack_guard.symbol(file, number)
    need(name, f"the entry for the loader at {slot:#x} has no name")
    info, _, section = struct.unpack("<BBH", file.bytes(file.tags[stack_guard.SYMTAB] + 24 * number + 4, 4))
    need(not section, f"the stub at {address:#x} is for {name}, which this file defines itself, but another file may take over that name. This is not supported yet")
    need(info >> 4 == 1, f"the stub at {address:#x} is for {name}, and the program also starts if no library has it (a weak symbol). This is not supported yet")
    need(late or at_once(file), f"the loader looks for {name} only when it is called for the first time, and then its own code runs inside this call, which no claim covers. "
                        f"{CURE}")
    need(late or any(start <= slot and slot + 8 <= (start + room) // PAGE * PAGE for start, room in file.closed),
         f"the slot {slot:#x} with the address of {name} can still be written when the program runs. Link it with -z relro -z now")
    return Stub(name, address, slot, *version(file, number))
