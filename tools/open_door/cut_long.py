# SPDX-License-Identifier: Apache-2.0
"""Cuts that `paths` and `memory` set by themselves in long code without a branch.

Lean's time for one way grows faster than the way: 400 instructions in one piece took longer than 1,000 in pieces of 100. So a stretch of more than LONG
instructions in which nothing branches, is called or is jumped to gets a cut about every EVERY instructions. Such a cut asks the author for no condition:
the theorems of `memory` hold for whatever the registers hold there, and one is applied to the next. Both commands ask `more` with the same code and the
same cuts, so they agree. A cut is never needed for a proof to be right. `check` reads what stands in the files, and doesn't know who set a cut."""
import pathlib
import sys

sys.path[:0] = [str(pathlib.Path(__file__).resolve().parents[1]), str(pathlib.Path(__file__).resolve().parents[2])]
from tools.open_door import listing, vectors  # noqa: E402

LONG, EVERY, NEAR = 150, 100, 20
OPTION = "--only-my-cuts"
HELP = f"set no cuts besides yours. Else code of more than {LONG} instructions without a branch is cut about every {EVERY}; give paths and memory the same"
CALLER = {"x0", "x1", *(f"x{r}" for r in range(19, 31)), "sp"}      # what the caller may read after the return


def straight(rows, i):
    """Whether instruction i does nothing but go on to the next one."""
    return rows[i] is not None and not vectors.is_apart(rows[i]) and rows[i].flow == "next" and tuple(rows[i].targets) == (i + 1,) and i + 1 < len(rows)


def stretches(rows, given):
    """(first, behind the last) of all pieces of code that are entered only at the first instruction and left only at the last."""
    begins = {0, *given, *(j for i, row in enumerate(rows) if row is not None and not straight(rows, i) for j in (*row.targets, i, i + 1))}
    found, first = [], 0
    for i in range(1, len(rows) + 1):
        if i == len(rows) or i in begins:
            found.append((first, i))
            first = i
    return found


def alive(rows):
    """For each instruction: the registers, and "flags", that something reads from there on before it is written."""
    about = [None if row is None else listing.effects(row) for row in rows]
    live, again = [frozenset() for _ in rows], True
    while again:
        again = False
        for i in range(len(rows) - 1, -1, -1):
            row, what = rows[i], about[i]
            if what is None:
                continue
            behind = set().union(*(live[j] for j in row.targets if 0 <= j < len(rows)))
            if not any(0 <= j < len(rows) for j in row.targets):
                behind |= CALLER
            behind -= {*what["writes"], *(["flags"] if what["writes_flags"] else [])}
            behind |= {*(what["reads"] or ()), *(["flags"] if what["reads_flags"] else [])}
            if row.flow == "call":
                behind |= {f"x{r}" for r in range(8)}
            if behind != live[i]:
                live[i], again = frozenset(behind), True
    return live


def addresses(rows):
    """For each instruction: the registers that hold an address in the program file, or a part of one, on at least one way to it. Behind a cut nothing would be known of them."""
    about = [None if row is None else listing.effects(row) for row in rows]
    held, todo = [frozenset() for _ in rows], list(range(len(rows)))
    while todo:
        i = todo.pop()
        row, what = rows[i], about[i]
        if what is None:
            continue
        behind = held[i] - set(what["writes"])
        if row.tag in ("adr", "adrp") or not what["data"] and held[i] & set(what["reads"] or ()):
            behind |= set(what["writes"])
        for j in row.targets:
            if 0 <= j < len(rows) and not behind <= held[j]:
                held[j] |= behind
                todo.append(j)
    return held


def more(rows, given):
    """The cuts to set besides `given`, in order."""
    long = [(first, end) for first, end in stretches(rows, set(given)) if end - first > LONG]
    if not long:
        return []
    live, places, out = alive(rows), addresses(rows), []
    for first, end in long:
        pieces = -(-(end - first) // EVERY)
        for k in range(1, pieces):
            aim = first + round(k * (end - first) / pieces)
            fit = [i for i in range(max(first + 1, aim - NEAR), min(end, aim + NEAR + 1))
                   if "flags" not in live[i] and rows[i].tag != "movk" and not places[i] & live[i]]
            if fit:
                out.append(min(fit, key=lambda i: (len(live[i]), abs(i - aim), i)))
    return out


def ask(function, words, given, only_mine=False):
    """All cuts, and the line for the author, or none if nothing was added."""
    added = [] if only_mine else more(listing.rows_of(function, words)[0], given)
    if not added:
        return list(given), None
    return [*given, *added], (f"More than {LONG} instructions without a branch: cut at {', '.join(map(str, added))}, too. `memory` sets the same cuts "
                              f"and proves a theorem for each piece; you apply one to the next, and no such cut asks for a condition. If you don't use `memory`, give {OPTION}")
