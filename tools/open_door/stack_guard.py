# SPDX-License-Identifier: Apache-2.0
"""The stack guard in a file that Linux may load at any address, and in a program with fixed addresses (`fixed`, at the end).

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
    """Whether an ADRP or ADR that gives the address `page`, with this `use` (pages.uses) loads the address of the guard: all 8 bytes of the slot."""
    return use is not None and use[0] == "load" and use[2] == 8 and page + use[1] == slot(file)


def _whole_slot(file, name, i, use, start, first):
    """Whether the instruction `first` (ADRP or ADR), which gives the address `start`, and its `use` load the whole slot of the guard. False if they don't touch
    it. ValueError if they touch it in another way."""
    kind, off, width = use
    target, guard_slot = start + off, slot(file)
    if guard_slot is None or not _overlaps(target, width, guard_slot, 8):
        return False
    if kind == "add":
        raise ValueError(f"instruction {i} of {name} takes the address of the stack guard slot ({guard_slot:#x}) with {first} + ADD; "
                         f"only an 8-byte load ({first} + LDR) is supported")
    if kind == "store":
        raise ValueError(f"instruction {i} of {name} writes into the stack guard slot ({guard_slot:#x})")
    if target != guard_slot or width != 8:
        raise ValueError(f"instruction {i} of {name} loads {width} bytes at {target:#x} from the stack guard slot ({guard_slot:#x}); "
                         "an 8-byte load of the whole slot is required")
    if kind != "load":
        raise ValueError(f"instruction {i} of {name} loads the stack guard slot ({guard_slot:#x}) into a vector register; only LDR of a general register is supported")
    return True


def check_adr(file, name, i, use, start):
    """Whether an ADR that gives the address `start`, with this `use`, is the first half of a valid 8-byte load of the guard slot. The linker writes ADR in place of
    ADRP where ADRP would be one of the last two instructions of a page (erratum 843419 of the Cortex-A53): the register then holds the same address of a page.
    Refuses by name if it accesses the guard slot wrongly. False for every other ADR: the caller treats it as if there were no guard."""
    return use is not None and bool(_overlapping_relocs(file, start + use[1], use[2])) and _whole_slot(file, name, i, use, start, "ADR")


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
        if kind in ("load", "vector load", "store") and any(s <= target and target + width <= s + n for s, n in ranges):
            return False
    hits = _overlapping_relocs(file, target, width)
    if not hits:
        return False
    if _whole_slot(file, name, i, use, pg, "ADRP"):
        return True
    r_at, r_kind, r_num, _ = hits[0]
    if kind == "add" and r_kind == RELATIVE and getattr(file, "taken", None) is not None:
        return address_alone(file, name, i, target, hits)
    if kind == "add" and r_kind == JUMP_SLOT and target == r_at and target in (getattr(file, "own", None) or {}):
        return True             # The linker's stub also puts the address of the place into x16. That is a number; the statement names the place in `links`.
    if kind == "load" and r_kind in (GLOB_DAT, JUMP_SLOT) and links is not None and getattr(file, "own", None) is not None and symbol(file, r_num) != GUARD:
        from . import own_names
        number = r_kind == GLOB_DAT and getattr(file, "outer", None) is not None and symbol(file, r_num) in file.outside_names        # Given with --outer: only a number.
        if number and own_names.within(file, r_num, ranges):
            raise ValueError(f"instruction {i} of {name}: {symbol(file, r_num)} is given with --outer, and the same variable with --variable or --constant. Give only one: --outer if the code uses the address only as a number, --variable if it reads or writes the variable, also if it uses the address as a number besides")
        if not number and own_names.defines(file, r_num):
            try:
                file.own[target] = own_names.place(file, target, width, ranges)
            except ValueError as why:
                raise ValueError(f"instruction {i} of {name}: {why}") from None
            links[target] = file.own[target][1]
            return True
    if kind == "load" and r_kind == GLOB_DAT and getattr(file, "outer", None) is not None:
        from . import outer
        try:
            file.outer[target] = outer.place(file, target, width, file.outside_names)
        except ValueError as why:
            raise ValueError(f"instruction {i} of {name}: {why}") from None
        return True
    if links is not None and r_kind == RELATIVE and kind == "load":
        goes = hits[0][3]
        if len(hits) != 1 or target != r_at or width != 8 or sum(r_at < start + size and start < r_at + 8 for start, size in file.written) != 1:
            raise ValueError(f"instruction {i} of {name} loads {width} bytes at {target:#x}, not just the address that the loader writes at {r_at:#x}")
        if not any(start <= r_at and r_at + 8 <= (start + room) // PAGE * PAGE for start, room in file.closed):
            raise ValueError(f"instruction {i} of {name} loads an address from {r_at:#x}, which can still be written when the program runs. Link it with -z relro -z now" + file.advice(r_at, True))
        from . import code_address
        if not any(s <= goes < s + n for s, n in ranges) and not (file.numbers and code_address.whose(file, goes)):
            raise ValueError(f"instruction {i} of {name} loads the address {goes:#x} from {r_at:#x}" + (file.advice(goes, True) or f", {file.describe_target(goes, 1, ranges, name)}"))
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
                     f"not a GLOB_DAT ({GLOB_DAT}) relocation for {GUARD}" + (file.advice(r_at, True) if r_kind == RELATIVE and hasattr(file, "advice") else ""))


def address_alone(file, name, i, target, hits):
    """ADRP + ADD take the address of a place where the loader writes its own start plus a number, as Rust does for the source position of a panic. The address does
    not depend on what the loader writes. No header can name the place, so a proof has no premise that lets it read there. The places go into `file.taken`: the
    command must tell its reader (`alone_lines`). ValueError if it is not the beginning of one whole place that is closed afterwards."""
    at = hits[0][0]
    if len(hits) != 1 or target != at or sum(at < start + size and start < at + 8 for start, size in file.written) != 1:
        raise ValueError(f"instruction {i} of {name} takes the address {target:#x}, which is not the beginning of one place that the loader writes once ({at:#x})")
    if not _stays(file, at):
        raise ValueError(f"instruction {i} of {name} takes the address {at:#x}, where the loader writes an address and which can still be written when the program runs"
                         + (file.advice(at, True) or ". This is not supported yet"))
    file.taken[name, i, at] = at
    return True


def alone_lines(taken):
    """What `listing`, `paths` and `check` say about `file.taken`."""
    return [f"ADDRESS ALONE: instruction {i} of {name} takes the address of {at:#x} in this file, where the loader writes 8 bytes before any code of this file runs. "
            "Nothing was compared there, and the statement says nothing about what stands there." for name, i, at in sorted(taken, key=lambda x: (str(x[0]), *x[1:]))]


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


def used(file, at, words):
    """The slot, if the function reads it, or None."""
    from tools.open_door import pages
    for _, pg, uses, _ in pages.all_uses(at, words):            # ADRP, or ADR in its place: see check_adr
        if any(_overlapping_relocs(file, pg + use[1], use[2]) and reads(file, use, pg) for _, *use in uses):
            return slot(file)
    return None


def page(at, i, word):
    """The address in the file that the ADRP or ADR `word` computes, instruction `i` of a function at `at`."""
    far = (((word >> 5 & (1 << 19) - 1) << 2 | word >> 29 & 3) ^ 1 << 20) - (1 << 20)
    return (at + 4 * i & ~0xfff) + (far << 12) if word >> 31 else at + 4 * i + far


def how(place, own=True):
    """What `listing` and `paths` print for a function that uses a stack guard (itself or through a callee) in a movable file."""
    from tools.open_door import check
    who = "this function uses" if own else "a called function uses"
    if "CertifiedGuarded" not in check.claims_open():
        return f"Linux may load this file at any address, and {who} a stack guard. `check` does not support such a function yet."
    return (f"Linux may load this file at any address, and {who} a stack guard (slot {place:#x} in the file). "
            "The statement must be `Claim.Memory.CertifiedGuarded` (import `CertiFFI.Card.Entry.CallSafety.GuardedAnywhere`), "
            f"with slot `{place:#x}`, not `Claim.Anywhere`. Pass `--never {FAIL}` to `paths` and `check`.")


def _reading(name, guarders):
    who = list(guarders) if guarders else [name]
    return f"{who[0]} reads the stack guard." if len(who) == 1 else f"{', '.join(who[:-1])} and {who[-1]} read the stack guard."


EVERY = ("The statement holds for every address of the guard that is a multiple of 8 and for every number in it, if both places can be read, lie apart from what the function writes, and nobody changes "
         "them during the call.")
NOT_SAID = ("NOT SAID: that the guard notices every write behind an array, that it is random or secret, that no copy of it stays in the stack or in a register, "
            f"and what {FAIL} does. The runs of the statement do not call it. A call that a signal or an interrupt interrupts is not covered.")


def lines(name, place, signs, guarders=None):
    """What `check` says about it. `guarders`: the functions that load the address of the guard (defaults to `[name]`)."""
    reading = _reading(name, guarders)
    return [f"STACK GUARD. {reading} The kernel has compared the place that holds the address of the guard "
            f"({place:#x} in the file, base + {place:#x} in memory) with the statement. The file names it in one relocation, for {GUARD}.",
            f"TRUSTED FOR THIS, not proved: the loader has written the address of the guard there before {name} is called. {EVERY}",
            NOT_SAID,
            "The certificate has one example call, for a load address and a place of the guard that its author chose. That almost all load addresses that Linux "
            "chooses at random allow such a call is a count on paper, not a proof."
            + (" This function, or one that it calls, signs its return address, so the statement asks that the call may do that." if signs else "")]


# A program with fixed addresses. No relocation names the slot there: the linker has written the address of the guard into the file.

def _stays(file, at):
    """Whether the 8 bytes at `at` lie in memory that the start code of the program closes for writing (RELRO), with pages of every size."""
    return any(start <= at and at + 8 <= (start + room) // PAGE * PAGE for start, room in file.closed)


def _written_at_start(file):
    """(place, size) of all that the start code of a static program writes by a relocation. It finds them in a section that is loaded with the program."""
    for _, kind, flags, _, start, size, _, _, _, stride in file.sections:
        if not flags & 2 or kind not in (4, 9, 19) or not size:
            continue
        if kind != 4 or stride != 24 or size % 24 or start + size > len(file.data):
            raise ValueError("the program has a table of relocations of a form that this script does not know")
        for i in range(start, start + size, 24):
            yield int.from_bytes(file.data[i:i + 8], "little"), _SIZES.get(int.from_bytes(file.data[i + 8:i + 12], "little"), 8)


def _fixed_slot(file):
    """(the slot, the address of the guard). The slot is the only place of the file, a multiple of 8, with the address of the only symbol of the guard. ValueError if anything is not certain."""
    from tools.open_door import constants
    found = constants.places(file, GUARD)
    if not found:
        raise ValueError(f"the file has no symbol {GUARD} for a variable, so it is not certain where the stack guard stands. Use the program as the linker wrote it, before `strip`")
    if len(found) > 1:
        raise ValueError(f"the file has {len(found)} variables named {GUARD}, at {', '.join(f'{at:#x}' for at, _ in sorted(found))}. One is supported")
    (guard, size), = found
    if size != 8 or guard % 8:
        raise ValueError(f"{GUARD} at {guard:#x} has {size} bytes. Supported are 8 bytes at a multiple of 8")
    if not any(start <= guard and guard + 8 <= start + room and flags & R for start, _, room, _, flags in file.loads):
        raise ValueError(f"{GUARD} at {guard:#x} does not lie in memory that can be read")
    raw, slots = guard.to_bytes(8, "little"), []
    for start, size, _, place, _ in file.loads:
        i = file.data.find(raw, place, place + size)
        while i >= 0:
            if (start + i - place) % 8 == 0:
                slots.append(start + i - place)
            i = file.data.find(raw, i + 1, place + size)
    if len(slots) != 1:
        raise ValueError(f"the file has {len(slots) or 'no'} place{'s' if len(slots) > 1 else ''} with the address of {GUARD}, {guard:#x}{': ' * bool(slots)}{', '.join(map(hex, slots))}. "
                         "The claim needs exactly one, from which the code loads this address")
    if not _stays(file, slots[0]):
        raise ValueError(f"the place for the address of {GUARD} at {slots[0]:#x} does not lie in the part that is closed for writing after the start (RELRO). So it is not certain that it still holds this address at the call")
    if any(_overlaps(slots[0], 8, at, size) for at, size in _written_at_start(file)):
        raise ValueError(f"a relocation changes the place for the address of {GUARD} at {slots[0]:#x} when the program starts")
    return slots[0], guard


def fixed(data, codes, never, taken=()):
    """(the slot, the functions that read it, the address of the guard, whether its own bytes are closed after the start) for a program with fixed addresses and the joint claim.
    `codes`: {function: (address, words)}. `taken`: (what, address, bytes) of all other memory of the file that the statement names. Without `--never __stack_chk_fail` nobody asks for a guard.
    The author never says where the slot is: a wrong one would be a condition on some other pointer. The guard itself lies in this file, too, and the claim wants it apart from all
    that the statement names. So check refuses where it isn't: else the theorem could be true and never speak about this program."""
    from tools.open_door import constants, pages
    if FAIL not in never:
        return None, [], None, False
    if constants.with_loader(data):
        raise ValueError(LOADER)
    file = constants.Fixed(data)
    slot_, guard = _fixed_slot(file)
    file.guard_slot = slot_, None                       # So `slot` finds it, and `_whole_slot` with it.
    for what, start, size in (*taken, *((f"the code of {fn}", at, 4 * len(words)) for fn, (at, words) in codes.items())):
        for thing, place in (("the address of the stack guard", slot_), ("the stack guard", guard)):
            if _overlaps(place, 8, start, size):
                raise ValueError(f"{what} shares bytes with {thing} at {place:#x}. The claim wants them apart, so the result would not be about this program")
    reading = []
    for fn, (at, words) in codes.items():
        for i, start, uses, _ in pages.all_uses(at, words):
            for n, (j, *use) in enumerate(uses):
                here = i if n == 0 else j
                if _overlaps(start + use[1], use[2], guard, 8):
                    raise ValueError(f"instruction {here} of {fn} takes the stack guard at {guard:#x} without the place that holds its address. This is not supported yet")
                if _whole_slot(file, fn, here, use, start, "ADRP" if words[i] >> 31 else "ADR") and fn not in reading:
                    reading.append(fn)
    if not reading:
        raise ValueError(f"--never {FAIL}: no compared code loads the address of the stack guard from {slot_:#x} with ADRP or ADR and then LDR")
    return slot_, reading, guard, _stays(file, guard)


LOADER = ("a function with a stack guard in a program with fixed addresses that uses shared libraries is not supported yet. "
          "Link the program with -static, or so that it can be loaded at any address (-pie)")


def fixed_lines(name, place, guard, closed, signs, guarders):
    """What `check` says about the guard in a program with fixed addresses. The arguments behind `name` are those that `fixed` found."""
    return [f"STACK GUARD. {_reading(name, guarders)} The kernel has compared the place that holds the address of the guard ({place:#x}) with the statement. "
            f"This script has found it in the file: it is the only place with the address of the symbol {GUARD}, {guard:#x}.",
            "TRUSTED FOR THIS, not proved: the file holds the guard's address there, and the start code leaves it as it is. "
            + ("The guard's own 8 bytes are read-only after the start, too. " if closed else "The guard's own 8 bytes can still be written after the start: nobody changes them during the call. ") + EVERY,
            NOT_SAID, *(["This function, or one that it calls, signs its return address, so the statement asks that the call may do that."] if signs else [])]
