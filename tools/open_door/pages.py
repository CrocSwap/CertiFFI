# SPDX-License-Identifier: Apache-2.0
"""What the code does with the address that an ADRP or ADR leaves in its register.

ADRP gives only the page, and a later instruction adds the rest: an ADD, or a load or store with a number. One ADRP can serve several of them, and a compiler puts them behind a branch, in a
block that several ways share, or behind a call if the register is one of x19 to x28. So this follows EVERY way through the code until the register is written anew, and names every
instruction that uses the address. It looks at the code alone.

A called function need not keep x2 to x18. Code of the same file may still count on it (gcc: -fipa-ra), so a read of such a register behind a call is named as something that nobody can follow.
In x0 and x1 the result of the call may stand, so there the way ends at the call.

A jump through a register (`switch`) leads to places that only its table tells. This goes on at each block to which no other instruction leads. A block that the table shares with a branch or
with the code before it is not seen that way: if only the jump brings the address there, its use there is missing."""
from . import shifted, stack_guard

KEPT = range(19, 29)            # A called function must give them back.
LOST = range(2, 19)             # It need not give these back, and no result stands there.
HANDED = range(0, 9)            # They can carry arguments, a result, or the place for one.
RETURNS = (0xD65F03C0, 0xD65F0BFF, 0xD65F0FFF)          # RET, RETAA, RETAB


def _changes(word, rd):
    """(whether the instruction reads x`rd`, whether it writes it), or None if nobody here can say."""
    if word & 0xFFF00000 == 0xD5300000:                 # MRS: writes its register and reads none.
        return False, word & 31 == rd
    if word & 0xFFF00000 == 0xD5100000:                 # MSR from a register: reads it and writes no general one.
        return word & 31 == rd, False
    if word & 0xFF000000 == 0x1F000000 or word & 0xFF200000 == 0x1E200000 and word & 0xFC00:
        return False, False                             # Arithmetic, comparison and choice with numbers in d0 to d31 (also s and h): no general register. The conversions have 0 in bits 10 to 15.
    if word & 0x7F20FC00 == 0x1E200000 or word & 0x7F200000 == 0x1E000000:
        # Between a general register and a number in d0 to d31. SCVTF, UCVTF (opcode 2, 3) and FMOV into d or v.d[1] (7) read the general register, all others write it. The other register has the number of a d.
        into = word >> 16 & 7 in (2, 3, 7)
        return into and word >> 5 & 31 == rd, not into and word & 31 == rd
    from . import kept, listing
    from .vectors import entry_of, memory
    (row,), _ = listing.rows_of("", (word,))
    if row is None or (changed := kept.written(row)) is None:
        return None
    return rd in entry_of(row).reads(row, memory(row)), rd in changed


def _blocks(words, stops=frozenset()):
    """The instructions to which no other one leads: the one before never goes on (also a call at `stops`, behind which nothing is claimed), and no branch names them. And how many jumps through a register there are."""
    named, jumps = {0}, 0
    for j, word in enumerate(words):
        far = lambda bits, low: j + ((word >> low & (1 << bits) - 1 ^ 1 << bits - 1) - (1 << bits - 1))
        jump = word & 0xFFFFFC1F == 0xD61F0000
        jumps += jump
        if not (j in stops or word >> 26 == 0b000101 or jump or word in RETURNS or word & 0xFFE0001F == 0xD4200000):
            named.add(j + 1)
        if word >> 26 == 0b000101:
            named.add(far(26, 0))
        elif word & 0xff000000 == 0x54000000:
            named.add(far(19, 5))
        elif word & 0x7c000000 == 0x34000000:
            named.add(far(14, 5) if word >> 25 & 1 else far(19, 5))
    return [j for j in range(len(words)) if j not in named], jumps


def uses(words, i, stops=frozenset(), exits=frozenset()):
    """For the ADRP or ADR at `i`: ([(instruction, kind, number, width)], why). The first part has every use that was found, in the order of the code, as `shifted._adrp_use` names it. `why`:
    None, or what stands in the way of saying that these are all. `stops`: calls behind which nothing is claimed. `exits`: those of them that get arguments of which the statement speaks."""
    rd, count = words[i] & 31, len(words)
    if rd == 31:
        return [], "the address goes into no register"
    # How the register stands: 0 it holds the address, and nothing has used it; 1 it holds the address, and something has; 2 a called function may have changed it; 3 only perhaps it holds the address.
    found, whys, seen, todo = {}, {}, set(), [(i + 1, 0)]

    def ends(j, what):
        """The way ends at `j` while the register still holds the address. Once it was used that is no riddle, and x9 to x18 mean nothing to anyone else."""
        if not used and (rd in HANDED or rd >= 19):
            whys.setdefault(j, f"{what} at instruction {j} with the bare page address in x{rd}")

    def go(j, to, what="the code leaves the function"):
        if 0 <= to < count:
            todo.append((to, used))
        else:
            ends(j, what)

    def other(j):
        whys[j] = f"instruction {j} uses x{rd} " + ("in another way", "in another way", "behind a call, and the called function need not keep it", "behind a jump through a register, and it may hold something else there")[used]

    while todo:
        j, used = todo.pop()
        if (j, used) in seen or not 0 <= j < count or j == i:
            continue
        seen.add((j, used))
        if j in stops:
            if j in exits and rd < 8:
                ends(j, "the code calls a function")
            continue
        word = words[j]
        far = lambda bits, low: j + ((word >> low & (1 << bits) - 1 ^ 1 << bits - 1) - (1 << bits - 1))
        if word >> 26 == 0b000101:                                                      # B
            go(j, far(26, 0))
        elif word >> 26 == 0b100101 or word & 0xFFFFFC1F == 0xD63F0000:                 # BL, BLR
            if word >> 26 != 0b100101 and word >> 5 & 31 == rd:
                whys[j] = f"instruction {j} jumps to the address itself"
            elif rd in KEPT or rd == 29 and used:                                       # x29 is kept, too, but as a frame pointer: with a bare page in it nobody has seen a call.
                todo.append((j + 1, used))
            else:
                ends(j, "the code calls a function")
                if rd in LOST:
                    todo.append((j + 1, 2))
        elif word & 0xff000000 == 0x54000000:                                           # B.cond
            go(j, j + 1)
            go(j, far(19, 5))
        elif word & 0x7c000000 == 0x34000000:                                           # CBZ, CBNZ, TBZ, TBNZ
            if word & 31 == rd:
                other(j)
            else:
                go(j, j + 1)
                go(j, far(14, 5) if word >> 25 & 1 else far(19, 5))
        elif word in RETURNS:
            ends(j, "the function returns")
        elif word & 0xFFE0001F == 0xD4200000:                                           # BRK: the program ends here.
            pass
        elif word & 0xFFE0001F == 0xD4000001 and (used or rd not in HANDED):            # SVC: Linux gives back every register but x0.
            if rd:
                todo.append((j + 1, used))
        elif shifted._control(word):
            if word & 0xFFFFFC1F == 0xD61F0000 and word >> 5 & 31 != rd and used:       # BR: see above. With several of them nobody knows which one leads to a block.
                places, jumps = _blocks(words, stops)
                todo += [(place, used if jumps == 1 else 3) for place in places]
                continue
            whys[j] = f"instruction {j} is a jump, and nobody can say here where it leads with the address in x{rd}"
        elif not shifted._has_reg(word, rd):
            todo.append((j + 1, used))
        elif (use := shifted._adrp_use(word, rd)) is not None and used < 2:
            found[j] = use
            if use[0] in ("vector load", "store") or word & 31 != rd:
                todo.append((j + 1, 1))
        elif (change := _changes(word, rd)) is None:
            whys[j] = f"instruction {j} can't be read here, and it may use x{rd}"
        elif change[0]:
            other(j)
        elif not change[1]:
            todo.append((j + 1, used))
    if not found and not whys:
        whys[i] = "no instruction uses it"
    return [(j, *use) for j, use in sorted(found.items())], whys[min(whys)] if whys else None


def all_uses(at, words, stops=frozenset()):
    """For each ADRP and ADR of a function at `at`: (its number, the address that it gives, `uses`)."""
    for i, word in enumerate(words):
        if word & 0x1F000000 == 0x10000000:
            yield i, stack_guard.page(at, i, word), *uses(words, i, stops)
