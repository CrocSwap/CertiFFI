# SPDX-License-Identifier: Apache-2.0
"""The address of a function of the same file as a number: code stores it, compares it with a pointer or hands it on, but doesn't jump through it here.
The number is the load address plus a number that stands in the instructions, so it depends on no byte in memory. A statement for every load address can't say which
number it is, unless the header has `points`: then an argument holds another address of this file. A proof has permission to read there only if the header names these bytes as a constant (--constant NAME=ADDRESS:BYTES), and then they are
compared with the file as every other constant. The command must tell its reader (`lines`), also what an assumed function
may do with such an address (`assumed_lines`). Both are found from the compared code: nothing in a header, a proof or an option changes them."""
from . import exceptions, pages, shifted, stack_guard


def whose(file, target):
    """The function of this file whose first instruction stands at `target`, or None. It must be ONE function by the file's own table: with a size, no chooser, in a segment with code,
    and `target` lies inside no other one. Two names for the same code are one function: the first name in the order of the alphabet counts.
    If no name covers `target`, as in a file after `strip`, the unwind table must say that a function begins there, see `nameless`."""
    if target % 4 or not any(start <= target < start + length and flags & shifted.X for start, length, _, _, flags in file.loads):
        return None
    rows = [(name, at, size, section) for name, at, size, section in file.names() if at <= target < at + size]
    if any(at != target or section is None for _, at, _, section in rows):
        return None
    return min(name for name, *_ in rows) if rows else nameless(file, target)


def nameless(file, target):
    """What to call the function without a name whose first instruction stands at `target`, or None. Exactly one entry of the unwind table must hold `target`, begin there, and begin as a function
    does: a part that the compiler moved away begins with a frame. Linker stubs and choosers are no such functions. A name without a size says nothing, and nothing is made of it."""
    seen = vars(file).setdefault("nameless", {})            # One reading of the table for each address: a large library has many entries.
    if target not in seen:
        try:
            pieces = exceptions.pieces(file.data, target, target + 4) or ()
            stub = file.section_at(target) in shifted.STUBS or file.stub_slot(target) is not None
            chooser = target in getattr(file, "irelative", {}).values() or target in file.choosers()
        except ValueError:                                  # Then nobody knows what begins there.
            pieces, stub, chooser = (), False, False
        seen[target] = f"the function without a name at {target:#x}" if [(first, fresh) for first, _, fresh in pieces] == [(target, True)] and not stub and not chooser else None
    return seen[target]


def found(file, codes):
    """[(function, instruction, name, address, place of the loader or None)] for `codes`: {function: (address, words)}."""
    from . import outer, own_names
    out, links = [], {at: goes for at, kind, _, goes in getattr(file, "relocations", ()) if kind == stack_guard.RELATIVE}
    if getattr(file, "own", None) is not None:             # By its name, see own_names. Not for --outer: there nothing is assumed about which file the name comes from, so any number may stand there.
        links |= {at: outer.entry(file, number)[3] for at, kind, number, _ in getattr(file, "relocations", ()) if kind == stack_guard.GLOB_DAT and at not in (getattr(file, "outer", None) or ()) and own_names.defines(file, number) and outer.entry(file, number)[0] == own_names.FUNCTION}
    for fn, (at, words) in codes.items():
        for i, start, uses, _ in pages.all_uses(at, words):
            # ADR takes the address itself. ADRP takes a page, and each ADD behind it an address; the first use is told as the ADRP's, as in shifted.alone.
            for n, (j, kind, off, _) in enumerate(uses) if words[i] >> 31 else [(0, (i, "add", 0, 1))]:
                place = start + off if kind == "load" and start + off in links else None
                if kind != "add" and place is None:
                    continue
                goes = start + off if place is None else links[place]
                if name := whose(file, goes):
                    out.append((str(fn), i if n == 0 else j, name, goes, place))
    return sorted(out, key=lambda x: (*x[:4], x[4] or 0))


def told(data, codes, assumed=(), outside=()):
    """All lines for `listing` and `paths`, which judge nothing: a file that our own reader refuses gives none."""
    from . import constants
    moved = shifted.movable(data)
    try:
        numbers = found(shifted.File(data) if moved else constants.Fixed(data), codes)
    except ValueError:
        return []
    return [*lines(numbers, moved), *assumed_lines(numbers, assumed, outside)]


def lines(numbers, moved=True):
    """What `listing`, `paths` and `check` say about `found`. In a file with fixed addresses a statement can name the number itself."""
    ends = " This check doesn't compare what the statement says about this number. Without `points` in the header it can say no more than that the number is a multiple of 4096 plus {0:#x}." if moved else ""
    which = lambda name, goes: name if name.endswith(f" at {goes:#x}") else f"{name} ({goes:#x})"           # `nameless` has the address in it.
    return [f"ADDRESS OF A FUNCTION: instruction {i} of {fn} takes the address of {which(name, goes)} as a number" + ("" if place is None else f", from {place:#x}, where the loader writes it")
            + f". The code of {name} was not compared for this." + ends.format(goes) for fn, i, name, goes, place in numbers]


def assumed_lines(numbers, assumed, outside=()):
    """The line for a statement that also assumes something about functions. This doesn't look where the number goes, so the line stands there whenever both occur.
    `outside`: names of functions whose address the code loads from the loader's table, see outer.Number."""
    from .check import listed
    names, who = sorted({*(name for _, _, name, _, _ in numbers), *(str(x) for x in outside if not x.variable)}), [*dict.fromkeys(map(str, assumed))]
    its = sorted(str(x) for x in outside if x.variable)
    held = [f"ASSUMED, NOT PROVED: {listed(who)} may get the address of {listed(its)}. This check doesn't look whether {'it does' if len(who) == 1 else 'they do'}. What {'it' if len(who) == 1 else 'they'} may read or write there belongs to what is assumed."] if its and who else []
    if not names or not who:
        return held
    some, it = listed(names), "it" if len(names) == 1 else "them"
    return [f"ASSUMED, NOT PROVED: {listed(who)} may get the address of {some}. This check doesn't look whether {'it does' if len(who) == 1 else 'they do'}. What {'it does' if len(who) == 1 else 'they do'} with this address, also calling {it}, belongs to what is assumed: "
            f"what {some} {'writes' if len(names) == 1 else 'write'}, the stack that {some} {'uses' if len(names) == 1 else 'use'} (`room`), system calls of {some} (`outside`), and that {some} {'comes' if len(names) == 1 else 'come'} back.", *held]
