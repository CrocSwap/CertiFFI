# SPDX-License-Identifier: Apache-2.0
"""The stack guard in a file that Linux may load at any address.

gcc copies a number, the guard, into the stack of a function with a local array, and compares the copy before the return. The guard belongs to another file,
the loader of the C library. The function finds its address in the slot: 8 bytes of its own file, into which the loader writes the address when it starts the
program. The slot has no symbol. The file names it in its relocations, and only there.

`check` compares the slot in a statement with the one that `slot` finds. Everything here only reads the file. It uses the standard library alone."""

GUARD, FAIL = "__stack_chk_guard", "__stack_chk_fail"
COPY, GLOB_DAT, JUMP_SLOT = 1024, 1025, 1026            # The loader writes the address of a symbol: of an object, and of a function to call.
STRTAB, SYMTAB, STRSZ, SYMENT = 5, 6, 10, 11
RELATIVE = 1027                                         # The loader writes its own start plus a number.
R = 4
PAGE = 65536
_SIZES = {0: 0, 257: 8, 1025: 8, 1026: 8, 1027: 8, 1028: 8, 1029: 8, 1030: 8, 1031: 16, 1032: 8}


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


def _reloc_size(file, kind, number):
    """Number of bytes that a relocation of type `kind` writes."""
    if kind == COPY:
        if SYMTAB not in file.tags:
            raise ValueError("a relocation names a symbol, and the file has no table of symbols for the loader")
        return int.from_bytes(file.bytes(file.tags[SYMTAB] + 24 * number + 16, 8), "little")
    return _SIZES.get(kind, 8)


def _overlaps(a, a_size, b, b_size):
    """Whether [a, a + a_size) and [b, b + b_size) overlap, treating a zero-size item as the point at its start."""
    if a_size == 0 and b_size == 0:
        return a == b
    if a_size == 0:
        return b <= a < b + b_size
    if b_size == 0:
        return a <= b < a + a_size
    return a < b + b_size and b < a + a_size


def _overlapping_relocs(file, target, width):
    """All entries of `file.relocations` whose span overlaps [target, target + width)."""
    return [r for r in file.relocations if _overlaps(target, width, r[0], _reloc_size(file, r[1], r[2]))]


def slot(file):
    """The address in the file of the slot, or None if the file has none. ValueError unless it is certain what the loader writes there.
    A large library has many relocations, so the answer is found once and kept with the file."""
    if "guard_slot" not in vars(file):
        try:
            file.guard_slot = _slot(file), None
        except ValueError as why:
            file.guard_slot = None, str(why)
    at, why = file.guard_slot
    if why:
        raise ValueError(why)
    return at


def _slot(file):
    found = [(at, kind, number, addend) for at, kind, number, addend in file.relocations
             if (number != 0 or kind in (GLOB_DAT, COPY)) and symbol(file, number) == GUARD]
    if not found:
        return None
    if len(found) > 1:
        places = {at for at, *_ in found}
        if len(places) == 1:
            raise ValueError(f"the file has {len(found)} relocations for {GUARD} at {found[0][0]:#x}; only one is supported")
        raise ValueError(f"the file has {len(found)} places for the address of {GUARD}. One is supported")
    (at, kind, _, addend), = found
    if kind != GLOB_DAT:
        what = f"COPY ({COPY})" if kind == COPY else f"type {kind}"
        raise ValueError(f"the relocation for {GUARD} at {at:#x} has {what}, not GLOB_DAT ({GLOB_DAT})")
    if addend:
        raise ValueError(f"the place for the address of {GUARD} at {at:#x} has addend {addend:+d}, not 0")
    if not at:
        raise ValueError(f"the place for the address of {GUARD} is at address 0")
    if at % 8:
        raise ValueError(f"the place for the address of {GUARD} at {at:#x} is not a multiple of 8")
    if not any(start <= at and at + 8 <= start + room and flags & R for start, _, room, _, flags in file.loads):
        raise ValueError(f"the place for the address of {GUARD} at {at:#x} is not in a readable load segment")
    same_at = [r for r in file.relocations if r[0] == at]
    if len(same_at) > 1:
        raise ValueError(f"the file has {len(same_at)} relocations at the place for the address of {GUARD} ({at:#x}); only one is supported")
    if sum(at < start + size and start < at + 8 for start, size in file.written) != 1:
        raise ValueError(f"the loader writes more than once to the place for the address of {GUARD} at {at:#x}")
    if len(_overlapping_relocs(file, at, 8)) > 1:
        raise ValueError(f"another relocation overlaps the place for the address of {GUARD} at {at:#x}")
    return at


def reads(file, use, page):
    """Whether an ADRP with this `page` and this `use` (shifted._find_adrp_use) loads the address of the guard: all 8 bytes of the slot."""
    return use is not None and use[0] == "load" and use[2] == 8 and page + use[1] == slot(file)


def check_adrp(file, name, i, use, pg, ranges=(), links=None):
    """Whether an ADRP with this `use` and page `pg` is a valid 8-byte load of the guard slot.
    Refuses by name if it accesses the guard slot wrongly or accesses another relocation.
    `links`: a dict that gets {slot: address in the file} for loads of an address that the loader writes as its own start plus a number, if it lies in one of
    `ranges`. None: such a load is refused."""
    if use is None:
        return False
    kind, off, width = use
    target = pg + off
    if ranges:
        if kind == "add" and any(s <= target < s + n for s, n in ranges):
            return False
        if kind in ("load", "vector load") and any(s <= target and target + width <= s + n for s, n in ranges):
            return False
    hits = _overlapping_relocs(file, target, width)
    if not hits:
        return False
    guard_slot = slot(file)
    if guard_slot is not None and _overlaps(target, width, guard_slot, 8):
        if kind == "add":
            raise ValueError(f"instruction {i} of {name} takes the address of the stack guard slot ({guard_slot:#x}) with ADRP + ADD; "
                             "only an 8-byte load (ADRP + LDR) is supported")
        if target != guard_slot or width != 8:
            raise ValueError(f"instruction {i} of {name} loads {width} bytes at {target:#x} from the stack guard slot ({guard_slot:#x}); "
                             "an 8-byte load of the whole slot is required")
        if kind != "load":
            raise ValueError(f"instruction {i} of {name} loads the stack guard slot ({guard_slot:#x}) into a vector register; only LDR of a general register is supported")
        return True
    r_at, r_kind, r_num, _ = hits[0]
    if links is not None and r_kind == RELATIVE and kind == "load":
        goes = hits[0][3]
        if len(hits) != 1 or target != r_at or width != 8 or sum(r_at < start + size and start < r_at + 8 for start, size in file.written) != 1:
            raise ValueError(f"instruction {i} of {name} loads {width} bytes at {target:#x}, not just the address that the loader writes at {r_at:#x}")
        if not any(start <= r_at and r_at + 8 <= (start + room) // PAGE * PAGE for start, room in file.closed):
            raise ValueError(f"instruction {i} of {name} loads an address from {r_at:#x}, which can still be written when the program runs. Link it with -z relro -z now")
        if not any(s <= goes < s + n for s, n in ranges):
            raise ValueError(f"instruction {i} of {name} loads the address {goes:#x} from {r_at:#x}, {file.describe_target(goes, 1, ranges, name)}")
        links[r_at] = goes
        return True
    if r_kind == GLOB_DAT:
        sym = symbol(file, r_num)
        raise ValueError(f"instruction {i} of {name} accesses the relocation at {r_at:#x}, which is for {sym or 'no symbol'}, not {GUARD}")
    if r_kind == COPY:
        sym = symbol(file, r_num)
        raise ValueError(f"instruction {i} of {name} accesses a COPY relocation ({COPY}) at {r_at:#x} for {sym or 'no symbol'}; "
                         f"only a GLOB_DAT ({GLOB_DAT}) relocation for {GUARD} is supported")
    raise ValueError(f"instruction {i} of {name} accesses a relocation of type {r_kind} at {r_at:#x}, "
                     f"not a GLOB_DAT ({GLOB_DAT}) relocation for {GUARD}")


def fails(file, target):
    """Whether a call to `target` goes to the linker's stub for __stack_chk_fail."""
    place = file.stub_slot(target)
    if place is None or not {STRTAB, SYMTAB} <= set(file.tags):
        return False            # The caller refuses the call, as every other one to a stub.
    return [symbol(file, number) for at, kind, number, _ in file.relocations if at == place and kind == JUMP_SLOT] == [FAIL]


def target(at, i, word):
    """Where instruction `i` of a function at `at` calls by BL, or None."""
    return at + 4 * i + 4 * (((word & 0x3ffffff) ^ 0x2000000) - 0x2000000) if word >> 26 == 0b100101 else None


def names(file, at, words):
    """{address: {name}} of the stub for __stack_chk_fail, if the function calls it."""
    return {to: {FAIL} for i, word in enumerate(words) if (to := target(at, i, word)) is not None and fails(file, to)}


def used(file, at, words, find):
    """The slot, if the function reads it, or None. `find`: shifted._find_adrp_use."""
    for i, word in enumerate(words):
        if word & 0x9f000000 == 0x90000000:
            use = find(words, i, word & 31)
            pg = page(at, i, word)
            if use is not None and _overlapping_relocs(file, pg + use[1], use[2]) and reads(file, use, pg):
                return slot(file)
    return None


def page(at, i, word):
    """The address in the file that the ADRP `word` computes, instruction `i` of a function at `at`."""
    far = (word >> 5 & (1 << 19) - 1) << 2 | word >> 29 & 3
    return (at + 4 * i & ~0xfff) + ((far ^ 1 << 20) - (1 << 20) << 12)


def how(place, own=True):
    """What `listing` and `paths` print for a function that uses a stack guard (itself or through a callee) in a movable file."""
    from tools.open_door import check
    who = "this function uses" if own else "a called function uses"
    if "CertifiedGuarded" not in check.claims_open():
        return f"Linux may load this file at any address, and {who} a stack guard. `check` does not support such a function yet."
    return (f"Linux may load this file at any address, and {who} a stack guard (slot {place:#x} in the file). "
            "The statement must be `Claim.Memory.CertifiedGuarded` (import `CertiFFI.Card.Entry.CallSafety.GuardedAnywhere`), "
            f"with slot `{place:#x}`, not `Claim.Anywhere`. Pass `--never {FAIL}` to `paths` and `check`.")


def lines(name, place, signs, guarders=None):
    """What `check` says about it. `guarders`: the functions that load the address of the guard (defaults to `[name]`)."""
    who = list(guarders) if guarders else [name]
    reading = f"{who[0]} reads the stack guard." if len(who) == 1 else f"{', '.join(who[:-1])} and {who[-1]} read the stack guard."
    return [f"STACK GUARD. {reading} The kernel has compared the place that holds the address of the guard "
            f"({place:#x} in the file, base + {place:#x} in memory) with the statement. The file names it in one relocation, for {GUARD}.",
            f"TRUSTED FOR THIS, not proved: the loader has written the address of the guard there before {name} is called. The statement holds for every address of "
            "the guard that is a multiple of 8 and for every number in it, if both places can be read, lie apart from what the function writes, and nobody changes "
            "them during the call.",
            "NOT SAID: that the guard notices every write behind an array, that it is random or secret, that no copy of it stays in the stack or in a register, "
            f"and what {FAIL} does. The runs of the statement do not call it. A call that a signal or an interrupt interrupts is not covered.",
            "The certificate has one example call, for a load address and a place of the guard that its author chose. That almost all load addresses that Linux "
            "chooses at random allow such a call is a count on paper, not a proof."
            + (" This function, or one that it calls, signs its return address, so the statement asks that the call may do that." if signs else "")]
