# SPDX-License-Identifier: Apache-2.0
"""Where a jump through a table of the program file lands (`switch` in C).

A compiler writes such a jump as: read entry number N of a table, add it, scaled, to an address in the code, `br`. The author names only the place and the
length of the table (--constant NAME=ADDRESS:BYTES). This module takes the entries from the file and computes the landing of each one with the function's own instructions.

Nothing rests on this result. It only says where `paths` starts a way. That the index lies inside the table and that each jump lands at a place in `lands` must be proved,
and `check` compares table and code with the file. So a `br` that is not read here is no error: the author names the places with --cut, as before.
"""
from dataclasses import dataclass

FULL = (1 << 64) - 1


class Unread(Exception):
    """This is no jump through a table, or one in a form that is not known here."""


@dataclass(frozen=True)
class Jump:
    table: str
    at: int             # The table, and the bytes of one entry.
    size: int
    lands: tuple        # For each entry the number of the instruction to which it leads.
    seen: bool = True   # The code says that it is this table. Otherwise it is the only named constant whose entries all lead into the function.


def signed(value, bits):
    value &= (1 << bits) - 1
    return value - (1 << bits) if value >> bits - 1 else value


def extended(value, option):
    """UXTB, UXTH, UXTW, UXTX, SXTB, SXTH, SXTW, SXTX."""
    bits = 8 << (option & 3)
    return signed(value, bits) if option & 4 else value & (1 << bits) - 1


class Reader:
    def __init__(self, rows, pc, writes):
        self.rows, self.pc, self.written = rows, pc, [writes(row) for row in rows]
        self.joins = {t for i, row in enumerate(rows) for t in row.targets if t != i + 1}
        self.load = None                                             # (address of the table, bytes of one entry)
        self.open = []                                               # The instructions whose value is being looked up: a loop can lead back to one.

    def before(self, k):
        """The instructions from k back to where another way comes in."""
        while k >= 0:
            yield k
            if k in self.joins or k == 0 or self.rows[k - 1].flow not in ("next", "branch", "call"):
                return
            k -= 1

    def definition(self, r, before):
        """The instruction that gave register r its value: the last one before on a straight way. Compilers move the address of a table out of a loop. So
        otherwise the last one of the function, if all that change r stand on one straight way (`adrp`, then `add`)."""
        if before not in self.joins:
            for k in self.before(before - 1) if before and self.rows[before - 1].flow in ("next", "branch", "call") else ():
                if r in self.written[k]:
                    return k
        every = [k for k, found in enumerate(self.written) if r in found]
        if not every:
            raise Unread(f"x{r} is an argument of the function")
        if not set(every) <= set(self.before(every[-1])):
            raise Unread(f"x{r} gets its value at several places")
        return every[-1]

    def value(self, r, before, entry):
        """What register r holds before instruction `before`, if the table gave `entry`. None: an address alone, in which no entry is allowed."""
        if r == 31:
            return 0
        k = self.definition(r, before)
        if k in self.open:
            raise Unread(f"x{r} changes in a loop, at instruction {k}")
        self.open.append(k)
        try:
            return self.result(r, k, entry)
        finally:
            self.open.pop()

    def result(self, r, k, entry):
        """What instruction k writes into register r."""
        word, at = self.rows[k].word, self.pc + 4 * k
        rn, rm = word >> 5 & 31, word >> 16 & 31
        if word & 0x1F000000 == 0x10000000:                          # adr, adrp
            far = signed((word >> 5 & ((1 << 19) - 1)) << 2 | word >> 29 & 3, 21)
            return (at & ~0xFFF) + (far << 12) & FULL if word >> 31 else at + far & FULL
        if word & 0xFF800000 == 0x91000000 and rn != 31:             # add xd, xn, #imm
            return self.value(rn, k, entry) + ((word >> 10 & 0xFFF) << (12 if word >> 22 & 1 else 0)) & FULL
        if word & 0xFFE0FFE0 == 0xAA0003E0:                          # mov xd, xm
            return self.value(rm, k, entry)
        if word & 0xFFE00000 == 0x8B000000:                          # add xd, xn, xm, lsl #s
            return self.value(rn, k, entry) + (self.value(rm, k, entry) << (word >> 10 & 63)) & FULL
        if word & 0xFFE00000 == 0x8B200000 and rn != 31:             # add xd, xn, wm, extend #s
            return self.value(rn, k, entry) + (extended(self.value(rm, k, entry), word >> 13 & 7) << (word >> 10 & 7)) & FULL
        if word & 0x3F200C00 == 0x38200800 and word >> 22 & 3 and (word >> 22 & 3) + (word >> 30) < 5:      # ldr[s][b|h|w] rt, [xn, index]
            return self.entry(k, rn, word, entry)
        raise Unread(f"instruction {k} is none that is known here")

    def entry(self, k, rn, word, entry):
        if entry is None:
            raise Unread(f"the address of the table comes from memory, at instruction {k}")
        size, how = 1 << (word >> 30), word >> 22 & 3
        if size > 1 and not word >> 12 & 1:
            raise Unread(f"the index of the load at {k} is not scaled by the {size} bytes of an entry")
        try:
            load = self.value(rn, k, None), size
        except Unread:                                               # Kept in a saved register or on the stack: which table it is, only the author knows.
            load = None, size
        if self.load not in (None, load):
            raise Unread("the address comes from two loads")
        self.load = load
        return entry if how == 1 else signed(entry, 8 * size) & (FULL if how == 2 else 0xFFFFFFFF)


def read(rows, pc, i, tables, writes):
    """The jump at instruction i. `tables`: (name, address, bytes) of the constants that the author names. `writes`: the numbers of the registers that a row changes.
    Unread: no such jump. ValueError: one that does not fit its table, or that leads out of the function."""
    reader, r = Reader(rows, pc, writes), rows[i].word >> 5 & 31
    reader.value(r, i, 0)
    if reader.load is None:
        raise Unread("the address does not come from a table")
    at, size = reader.load

    def lands(name, raw):
        if len(raw) % size:
            raise ValueError(f"the table {name} has {len(raw)} bytes, but the load for the jump at instruction {i} reads entries of {size}")
        found = []
        for n in range(len(raw) // size):
            goal = reader.value(r, i, int.from_bytes(raw[n * size:(n + 1) * size], "little"))
            if goal % 4 or not pc <= goal < pc + 4 * len(rows):
                raise ValueError(f"entry {n} of the table {name} leads the jump at instruction {i} to {goal:#x}, outside of the function ({pc:#x} to {pc + 4 * len(rows):#x}). Is the table as long as you say?")
            found.append((goal - pc) // 4)
        return tuple(found)

    some = f"entries of {size} byte{'s' * (size > 1)}"
    if at is not None:
        for name, start, raw in tables:
            if start == at:
                return Jump(name, at, size, lands(name, raw))
        raise Unread(f"it reads a table at {at:#x}, with {some}. Name it with --constant NAME={at:#x}:BYTES, and its landings are computed here")
    fits, why = [], []
    for name, start, raw in tables:
        try:
            fits.append(Jump(name, start, size, lands(name, raw), False))
        except ValueError as no:
            why.append(str(no))
    if len(fits) == 1:
        return fits[0]
    raise Unread(f"it reads a table with {some}, but the code near it doesn't say which one. " +
                 (f"{' and '.join(j.table for j in fits)} fit: give --cut at the places by hand" if fits else "; ".join(why) or "Name it with --constant NAME=ADDRESS:BYTES, and its landings are computed here"))


def told(i, jump, pc, traps=()):
    """The line of `paths` on this jump. `traps`: the landings that are a BRK, where no way starts."""
    n, places = len(jump.lands), dict.fromkeys(jump.lands)
    start = f"A way starts at each of these places, but not at {' and '.join(map(str, traps))}, which {'is a BRK' if len(traps) == 1 else 'are BRKs'}. Your proof must show that the jump doesn't go there" if traps else "A way starts at each of them"
    return (f"jump at {i}: br, through the table {jump.table} at {jump.at:#x}, {n} entr{'y' if n == 1 else 'ies'} of {jump.size} byte{'s' * (jump.size > 1)}. "
            f"From the file, entry -> instruction: {', '.join(f'{k} -> {j}' for k, j in enumerate(jump.lands))}. {start}. "
            f"{'' if jump.seen else 'THE CODE NEAR THE JUMP DOES NOT SAY WHICH TABLE IT READS; this is the only constant you named that fits. '}"
            f"Give the joint claim these places: lands := [{', '.join(f'{pc + 4 * j:#x}' for j in places)}]. "
            "The step of the jump is yours: the rules are in JointClaimLand.lean. Your proof must show that the index is smaller than the number of entries")
