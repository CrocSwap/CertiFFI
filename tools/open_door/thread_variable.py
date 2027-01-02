# SPDX-License-Identifier: Apache-2.0
"""A variable that each thread has for itself, at a fixed distance from the thread register (--thread NAME=DISTANCE:SIZE, a block at `.thread DISTANCE`). That the system has put it there is assumed. Here: what the program
file says of it, if it says anything, and the words.

Where a variable of a main program stands (Arm's ABI for thread-local storage, "variant 1"): 16 bytes at the thread register belong to the C library; the segment of the thread variables (PT_TLS) begins behind them, at the next
multiple of its alignment; the value of the symbol counts from there. This holds only if the start of the segment is itself a multiple of its alignment. In a shared library the distance is known only when it is loaded."""
import re
import struct

TLS, PT_TLS = 6, 7          # The type of a symbol, the type of a segment.


def asked(text):
    """NAME=DISTANCE:SIZE."""
    m = re.fullmatch(r"([^=\s]+)=(0x[0-9a-fA-F]+|\d+):(0x[0-9a-fA-F]+|\d+)", text)
    if not m:
        raise SystemExit(f"ERROR: --thread {text}: write NAME=DISTANCE:SIZE, for example state=16:4. DISTANCE: the bytes behind the thread register. SIZE: the bytes of the whole variable")
    return m[1], int(m[2], 0), int(m[3], 0)


def segment(data):
    """(start, size in memory, alignment) of PT_TLS, or None."""
    at, = struct.unpack_from("<Q", data, 32)
    size, count = struct.unpack_from("<HH", data, 54)
    for k in range(count):
        kind, _, _, start, _, _, whole, align = struct.unpack_from("<IIQQQQQQ", data, at + k * size)
        if kind == PT_TLS:
            return start, whole, align or 1
    return None


def library(data):
    """Whether this is a shared library and no main program. A main program names a loader, has fixed addresses, or has the mark for a program that can be loaded at any address (DF_1_PIE)."""
    if struct.unpack_from("<H", data, 16)[0] != 3:          # ET_DYN
        return False
    at, = struct.unpack_from("<Q", data, 32)
    size, count = struct.unpack_from("<HH", data, 54)
    for k in range(count):
        kind, _, where, _, _, length, _, _ = struct.unpack_from("<IIQQQQQQ", data, at + k * size)
        if kind == 3:                                       # PT_INTERP
            return False
        if kind == 2 and any(tag == 0x6ffffffb and value & 0x8000000 for tag, value in struct.iter_unpack("<QQ", data[where:where + length // 16 * 16])):
            return False
    return True


def variables(data):
    """{(name, value, size)} of the thread variables of this file, and the names of all other symbols that stand in it."""
    (table,), (size, count) = struct.unpack_from("<Q", data, 40), struct.unpack_from("<HH", data, 58)
    heads = [struct.unpack_from("<IIQQQQIIQQ", data, table + k * size) for k in range(count)]
    threads, others = set(), set()
    for head in heads:
        if head[1] not in (2, 11):          # SYMTAB, DYNSYM
            continue
        names = heads[head[6]]
        for at in range(head[4], head[4] + head[5], 24):
            name, info, _, where, value, whole = struct.unpack_from("<IBBHQQ", data, at)
            if not name or not where:       # No name, or the symbol stands in another file.
                continue
            end = data.index(b"\0", names[4] + name)
            word = data[names[4] + name:end].decode("utf-8", "replace").split("@")[0]
            if info & 15 != TLS:
                others.add(word)
            elif whole:                     # Without a size: a mark of the linker, such as `$d` or `_TLS_MODULE_BASE_`.
                threads.add((word, value, whole))
    return threads, others


def compared(data, name, distance, size, library):
    """(True, words) if the file puts a variable of this name and size at this distance; (False, words) if the file can't say; SystemExit if it says something else."""
    threads, others = variables(data)
    mine = sorted((value, whole) for word, value, whole in threads if word == name)
    if not mine and name in others:
        raise SystemExit(f"ERROR: --thread {name}: {name} is no variable of the thread. Each thread sees the same one. Use --variable")
    if any(size < whole for _, whole in mine) and not any(size == whole for _, whole in mine):
        raise SystemExit(f"ERROR: --thread {name}: name the whole variable: {name} has {mine[0][1]} bytes, and {size} were given. A part of a variable, such as a field of a struct, is not supported yet")
    if library:
        return False, "this is a shared library. Where its thread variables stand is known only when it is loaded. The name is the author's."
    found = segment(data)
    if not found:
        return False, "the file has no thread variables, so it has no name for this place. The name is the author's."
    start, _, align = found
    if align & align - 1 or start % align:
        return False, f"the segment of the thread variables begins at {start:#x}, and that is no multiple of its alignment {align}. This check doesn't know where the linker puts the variables then. The name is the author's."
    if len(mine) > 1:
        return False, f"the file has {len(mine)} thread variables with the name {name}. The name is the author's."
    first = -(-16 // align) * align
    if mine:
        value, whole = mine[0]
        if (first + value, whole) != (distance, size):
            raise SystemExit(f"ERROR: --thread {name}: the program file has {name} {first + value} bytes behind the thread register, with {whole} bytes, and the statement says {distance} and {size}")
        return True, f"the file has a thread variable `{name}` of {whole} bytes, and in the main program the linker puts it at this distance (the thread segment has alignment {align})."
    if there := sorted(word for word, value, whole in threads if first + value < distance + size and distance < first + value + whole):
        raise SystemExit(f"ERROR: --thread {name}: the program file has no thread variable {name}, and at this distance stands {there[0]}")
    return False, "the file has no name for this place, so the name is the author's."


def check(data, wanted, found, library):
    """The pairs (wanted, words of the comparison). `found`: [distance, size, written] of each block of the thread that the judge has read in the header."""
    asked_for = [asked(text) for text in wanted]
    here = [(distance, size) for distance, size, _ in found]
    if sorted(here) != sorted((d, z) for _, d, z in asked_for):
        places = ", ".join(f"{size} bytes at thread register + {distance}" for distance, size in sorted(here)) or "none"
        raise SystemExit(f"ERROR: variables of the thread in the statement: {places}. Given with --thread: {', '.join(wanted) or 'none'}. Give each one, and no other")
    return [(one, *compared(data, *one, library)) for one in asked_for]


def lines(rows, kept, assumed):
    """What the answer says. `rows`: from `check`. `kept`: `threadKept` in the header. `assumed`: the assumed functions."""
    if not rows:
        return []
    out = ["VARIABLES OF THE THREAD. This is no statement about several threads running at once."]
    for (name, distance, size), same, why in rows:
        out += [f"{name}: proved is what the statement says of the {size} bytes at thread register + {distance}. CONDITION ON THE CALL: the place is there, readable and writable if the statement writes it, and lies apart from the stack and from all other memory that the "
                f"statement names. That the system has put `{name}` of this thread there is assumed, not proved.", f"{'COMPARED' if same else 'NOT COMPARED'}: {why}"]
    out.append("CONDITION: the system lets programs read the thread register.")
    if kept and assumed:
        out.append("ASSUMED, NOT PROVED: none of the assumed functions changes the thread register, and after each of them programs may still read it.")
    return out + ["An address of a variable of the thread is good only as long as this thread lives."]
