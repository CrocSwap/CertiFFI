# SPDX-License-Identifier: Apache-2.0
"""Where a program file changes the settings of the floating-point unit (FPCR): a hint for a theorem that holds only with FPCR = 0.

With -ffast-math at link time gcc adds a start function that sets FPCR before main. Then the condition is false in this very program, and `check` refuses.
Other functions may change the setting for a moment, as sin and cos of the C library do. That is one quiet line.
Nothing here shows that the setting is right: a start function may call one that sets it, and so may another library."""
import struct

WRITE, READ, RET = 0xD51B4400, 0xD53B4400, 0xD65F03C0         # msr fpcr, xN; mrs xN, fpcr. The register stands in the lowest five bits.
INIT, ARRAYS, RELATIVE = 12, ((25, 27), (32, 33)), 1027       # DT_INIT; (DT_INIT_ARRAY, its size), and the same for DT_PREINIT_ARRAY.
ARRAY_SECTIONS = (14, 16)                                     # The same two tables in a static program, which has no tags for the loader.


def start_functions(file):
    """The addresses of the functions that the loader runs before the program begins, as far as this file names them."""
    tags = getattr(file, "tags", None)
    if tags:
        out, tables = [tags[INIT]] if tags.get(INIT) else [], [(tags.get(at, 0), tags.get(size, 0)) for at, size in ARRAYS]
    else:
        out, tables = [at for name, at, _, _ in file.names() if name == "_init"], [(s[3], s[5]) for s in file.sections if s[1] in ARRAY_SECTIONS]
    goes = {place: addend for place, kind, _, addend in getattr(file, "relocations", ()) if kind == RELATIVE}
    for start, size in tables:
        for place in range(start, start + size // 8 * 8, 8):
            at = goes[place] if place in goes else struct.unpack("<Q", file.bytes(place, 8))[0]        # The short table (RELR) leaves the address in the file.
            if at and at != 2**64 - 1:
                out.append(at)
    return out


def words_at(file, at, size):
    try:
        return struct.unpack(f"<{size // 4}I", file.bytes(at, size // 4 * 4))
    except ValueError:
        return ()


def places(file):
    """(the start functions that write FPCR and never read it; all others that write it), as names, or as addresses if the file has no name."""
    known = {}
    for name, at, size, section in file.names():
        if section and size:
            known.setdefault((at, size), name)
    bodies = {at: (name, words_at(file, at, size)) for (at, size), name in known.items()}
    first = start_functions(file)
    for at in first:
        if at not in bodies:                    # No name: from there to the first return.
            words = next((w for n in range(256, 0, -1) if (w := words_at(file, at, 4 * n))), ())
            bodies[at] = f"the function at {at:#x}", words[:words.index(RET) + 1] if RET in words else words
    uses = lambda words, form: any(word & ~31 == form for word in words)
    writing = {at: (name, uses(words, READ)) for at, (name, words) in bodies.items() if uses(words, WRITE)}
    broken = sorted(writing[at][0] for at in set(first) & set(writing) if not writing[at][1])
    return broken, sorted({name for name, _ in writing.values()} - set(broken))


def lines(file):
    """What `check` says for a theorem that asks for FPCR = 0. Stops if the file itself breaks the condition."""
    broken, others = places(file)
    if broken:
        raise SystemExit(f"NOT CHECKED: the start code of this file ({', '.join(broken)}) sets the floating-point control register. The theorem holds only if this register is 0. "
                         "The likely cause is -ffast-math or -Ofast at link time: link without it.")
    return ["FLOATING POINT. The theorem holds only if the control register of the floating-point unit (FPCR) is 0 when the function is called: rounding to the nearest number, "
            "very small numbers kept, no traps. Linux starts a program that way. This command does not check that nothing has changed it: the program, a library, or its start code can.",
            *([f"Functions of this file that change this setting, probably only for a moment: {', '.join(others)}."] if others else [])]
