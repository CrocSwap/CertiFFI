# SPDX-License-Identifier: Apache-2.0
"""Names of functions in other libraries that a program calls through a stub of the linker.

A stub loads an address from a slot of the file and jumps there. The loader writes the address into the slot. The file names the function in the relocation of the
slot, and only there: what other tools print as `strlen@plt` is made from it. A name from here serves messages and `--never`. No claim rests on it.

Everything here only reads the file. It uses the standard library alone."""
COPY, GLOB_DAT, JUMP_SLOT = 1024, 1025, 1026            # The loader writes the address of a symbol: of an object, and of a function to call.
STRTAB, SYMTAB, STRSZ, SYMENT = 5, 6, 10, 11


def symbol(file, number):
    """The name of an entry of the table of symbols that the loader reads."""
    if not {STRTAB, SYMTAB} <= set(file.tags):
        raise ValueError("a relocation names a symbol, and the file has no table of symbols for the loader")
    if SYMENT in file.tags and file.tags[SYMENT] != 24:
        raise ValueError(f"the table of symbols for the loader has entry size {file.tags[SYMENT]}, not 24")
    if number == 0:
        return ""
    return text(file, int.from_bytes(file.bytes(file.tags[SYMTAB] + 24 * number, 4), "little"))


def text(file, label):
    """The text at `label` in the table of names that the loader reads."""
    if STRSZ in file.tags and label >= file.tags[STRSZ]:
        raise ValueError("a symbol of the file has a name outside the string table")
    at, found = file.tags[STRTAB] + label, b""
    while (one := file.bytes(at + len(found), 1)) != b"\0":
        found += one
        if len(found) > 4096 or (STRSZ in file.tags and label + len(found) >= file.tags[STRSZ]):
            raise ValueError("a symbol of the file has a name without an end")
    return found.decode("utf-8", "replace")


def target(at, i, word):
    """Where instruction `i` of a function at `at` goes by BL or B, or None."""
    return at + 4 * i + 4 * (((word & 0x3ffffff) ^ 0x2000000) - 0x2000000) if word >> 26 in (0b100101, 0b000101) else None


def name(file, address):
    """The name for which the loader fills the slot of the stub at `address`, or None."""
    slot = file.stub_slot(address)
    if slot is None or not {STRTAB, SYMTAB} <= set(getattr(file, "tags", ())):
        return None
    found = [symbol(file, number) for place, kind, number, _ in file.relocations if place == slot and kind in (JUMP_SLOT, GLOB_DAT)]
    return found[0] or None if len(found) == 1 else None


def names(file, start, words):
    """{address: {name}} of the stubs to which a function at `start` goes."""
    return {to: {other} for i, word in enumerate(words) if (to := target(start, i, word)) is not None and (other := name(file, to))}
