# SPDX-License-Identifier: Apache-2.0
"""`keeps` in the joint claim: an assumed function leaves registers alone that the calling convention lets it change.

A compiler that sees the code of a called function can keep values in such registers across the call. The statement then has to assume
that they stay as they were. That is an assumption about code that stands in the program file, so `check` looks at this code: at every
instruction up to the size in the symbol table, not only at those that a way reaches. THE LOOK PROVES NOTHING. It passes over nothing in
silence: what it can't read, or can't name the written registers of, it refuses."""
from . import check, listing, naming, shifted
from .vectors import entry_of, is_apart, memory

MODES = {"scalar", "compare", "nop", "control", "memory", "vector", "single"}       # Of step_table.py and vectors.py. `system`, `sign` and `call` are refused.
MOST = 16           # x16 and x17 may change on the way of a call, x18 belongs to the platform, and the calling convention names the others already.


def written(row):
    """The general registers that this instruction writes, 31 for sp. None if nobody here can name them."""
    entry = entry_of(row)
    if entry is None or entry.mode not in MODES or not is_apart(row) and entry.mode == "memory" and memory(row) is None:
        return None
    return entry.writes(row, memory(row))


def look(data, name, start, keeps):
    """(how many instructions, those that jump through a register) of the function `name` at `start`. ValueError with the reason if its code speaks against `keeps`, or if the look can't tell."""
    if not keeps or not all(type(r) is int and 0 <= r < MOST for r in keeps):
        raise ValueError("only x0 to x15 can be named")
    at, words = shifted.File(data).read_one(name) if shifted.movable(data) else check.function(data, name)
    sizes = {f.size for group in naming.table(data)[0].values() for f in group if f.address == at}
    if at != start:
        raise ValueError(f"its code stands at {at:#x} and not at {start:#x}, where it is called")
    if not words or sizes != {4 * len(words)}:
        raise ValueError(f"the symbol table does not give one size for the function at {at:#x}: {', '.join(map(str, sorted(sizes))) or 'none'}")
    rows, _ = listing.rows_of(name, words)
    jumps = []
    for i, (word, row) in enumerate(zip(words, rows, strict=True)):
        here = f"instruction {i} ({word:#010x})"
        if row is None:
            raise ValueError(f"{here}: this check can't read it, so nobody can see here which registers it writes")
        if row.tag in ("bl", "blr"):
            raise ValueError(f"{here} calls another function, which may change them. This check supports only a function that calls no other")
        if row.tag == "br":
            jumps.append(i)
            continue
        if row.tag == "ret" and row.fields != (30,):
            raise ValueError(f"{here} returns through another register than x30, and nobody can see here where to")
        if (changed := written(row)) is None:
            raise ValueError(f"{here}: this check can't name the registers that it writes, or it is an instruction for the system or for branch protection")
        if both := sorted(changed & set(keeps)):
            raise ValueError(f"{here} writes {' and '.join(f'x{r}' for r in both)}")
        if away := [to for to in row.targets if not 0 <= to < len(words)]:
            raise ValueError(f"{here} " + ("is the last one and no return and no jump, so the code may run on behind the function" if row.flow == "next" or away == [len(words)] and i + 1 == len(words) else "jumps out of the function"))
    return len(words), jumps


def lines(x, who, count, jumps):
    """What stands in the answer about one entry of `described` with `keeps`."""
    name = x["function"]
    through = f" {name} jumps through a register at instruction {', '.join(map(str, jumps))}; it was not checked that every target lies inside {name}." if jumps else ""
    return [f"ASSUMED, NOT PROVED: {who} leaves {', '.join(f'x{r}' for r in x['keeps'])} unchanged. The calling convention doesn't ask that.{through}",
            f"  A PLAIN LOOK, which proves nothing: this check has read all {count} instructions of {name}, up to its size in the symbol table. None of them writes one of these registers, "
            f"calls a function or Linux, or jumps out of {name} to a fixed place. If other code runs there, for example after an update of the program, this says nothing about it."]
