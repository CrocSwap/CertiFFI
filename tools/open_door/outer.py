# SPDX-License-Identifier: Apache-2.0
"""Variables that the loader finds by name, such as stderr, in a file that Linux may load at any address.

The code can't know where such a variable lies. It loads the address from a place in the table of its own file, and the loader has written it there before any
code of the file runs. The file names place and variable in one relocation (R_AARCH64_GLOB_DAT). A variable of the file itself that
others can see stands in the same table; it is refused, for its address may move with the file.

Everything here only reads the file. What the statement says about such a place is compared by judge.lean."""
import struct

from . import stack_guard

TYPES = {0: "a symbol without a type", 1: "a variable"}         # What may stand there. Not a function (2), not memory of a thread (6), not a chooser (10).
WEAK = 2
# Names of one and the same variable in the C library. Blocks of a statement share no byte, so two such names would leave no real call.
SAME = (("environ", "_environ", "__environ"), ("program_invocation_name", "__progname_full"), ("program_invocation_short_name", "__progname"),
        ("timezone", "__timezone"), ("daylight", "__daylight"), ("tzname", "__tzname"), ("sys_errlist", "_sys_errlist"), ("sys_siglist", "_sys_siglist"), ("sys_nerr", "_sys_nerr"), ("__curbrk", "___brk_addr"))
# The variables that may stand beside an assumed function: that nobody changes them while it runs is then assumed, and this is known for no others.
BESIDE = ("stdin", "stdout", "stderr")


def entry(file, number):
    """(type, binding, whether this file defines it, address, size) of a symbol that the loader reads."""
    _, info, _, section, at, size = struct.unpack("<IBBHQQ", file.bytes(file.tags[stack_guard.SYMTAB] + 24 * number, 24))
    return info & 15, info >> 4, section != 0, at, size


def place(file, at, width, named):
    """The name of the variable whose address the loader writes at `at`. ValueError unless exactly that is certain. `named`: the names given with --outer."""
    hits = stack_guard._overlapping_relocs(file, at, width)
    if len(hits) != 1 or sum(at < start + size and start < at + 8 for start, size in file.written) != 1:
        raise ValueError(f"the loader writes more than once at {at:#x}")
    (start, kind, number, addend), = hits
    if kind != stack_guard.GLOB_DAT or not number:
        raise ValueError(f"the file has a relocation of type {kind} at {start:#x}, not the address of a variable by its name (GLOB_DAT, {stack_guard.GLOB_DAT})")
    name = stack_guard.symbol(file, number)
    if start != at or width != 8:
        raise ValueError(f"only the whole address of {name}, the 8 bytes at {start:#x}, can be loaded, not {width} bytes at {at:#x}")
    if name == stack_guard.GUARD:
        raise ValueError(f"{at:#x} holds the address of the stack guard, which is no variable for --outer")
    if name not in named:
        raise ValueError(f"the place {at:#x} is for {name}, which was not given with --outer. If it is a variable that is only read, give --outer {name}")
    if addend:
        raise ValueError(f"the place {at:#x} for the address of {name} has addend {addend:+d}, not 0")
    if at % 8:
        raise ValueError(f"the place {at:#x} for the address of {name} is not a multiple of 8")
    if not stack_guard._stays(file, at):
        raise ValueError(f"the place {at:#x} for the address of {name} can still be written when the program runs. Link the file with -z relro")
    what, binding, here, *_ = entry(file, number)
    if what not in TYPES:
        raise ValueError(f"{name} is {({2: 'a function', 6: 'memory of a thread', 10: 'a function that the program picks when it starts'}).get(what, f'a symbol of type {what}')}, not a variable. --outer doesn't support that")
    if here:
        raise ValueError(f"{name} is a variable of this file itself that others can see. If no file that is loaded earlier has one of this name, the address leads into this file, and moves with it. "
                         "--outer supports only variables of other files yet. If no other file needs the name, hide it (-fvisibility=hidden): then the code reads its own variable without the loader's table")
    if binding == WEAK:
        raise ValueError(f"{name} is a weak symbol: if no file has it, its address is 0. --outer doesn't support that yet")
    return name


def together(found, given):
    """Refuse what would leave no real call, or what the code doesn't have. `found`: {place: name} that the compared code loads. `given`: the names of --outer."""
    for name in given:
        if given.count(name) > 1:
            raise ValueError(f"--outer {name} is given twice")
        if name not in found.values():
            raise ValueError(f"--outer {name}: no compared code loads the address of {name}")
    for name in given:
        if len(places := sorted(at for at, one in found.items() if one == name)) > 1:
            raise ValueError(f"the code loads the address of {name} from {len(places)} places ({', '.join(f'{at:#x}' for at in places)}). In a statement these would be two variables that share no byte. This is not supported")
        for names in SAME:
            if name in names and (other := [n for n in given if n in names and n != name]):
                raise ValueError(f"{name} and {other[0]} are two names of one variable in the C library. In a statement they would share no byte, and it would cover no real call")


def lines(found):
    """What `listing` and `paths` print, and `check` for the places that the statement names."""
    out = []
    for at, name in sorted(found.items()):
        out.append(f"FROM THE LOADER: {at:#x} in the table of this file holds the address of {name}. The loader writes it before any code of this file runs and then closes the page. "
                   "The statement names no address, so it holds for each one that meets its conditions. Which file the variable comes from is not checked; the name is the one in this file.")
    names = sorted(found.values())
    out += [f"The statement assumes that {a} and {b} are different variables." for i, a in enumerate(names) for b in names[i + 1:]]
    return out


def distances(found, address, given):
    """[(distance from the first instruction of the function, name)] for judge.lean, in the order of the places."""
    together(found, given)
    for at, name in sorted(found.items()):
        if at <= address:
            raise ValueError(f"the place {at:#x} with the address of {name} lies before the function ({address:#x}). The statement counts it from the first instruction forward (`.start`). This is not supported")
    return [(at - address, name) for at, name in sorted(found.items())]


def checked(found, compared):
    """What `check` prints. `compared`: what judge.lean says of each place. No word on what the variable holds at the end: with an allocator the theorem says nothing of it there."""
    out = lines(found)
    for x in compared:
        place = f"(first instruction + {x['distance']})"
        out.append(f"The kernel has compared the place for {x['name']} with the file. In the statement it is written {place}" + (f", and {x['name']} itself, which stands at the address in it, [{place}]." if x["described"] else f". The statement says nothing of what {x['name']} holds."))
        if x["beside"]:
            who = [*x["beside"]]
            out.append(f"ASSUMED, NOT PROVED: {' and '.join(filter(None, [', '.join(who[:-1]), who[-1]]))} {'does' if len(who) == 1 else 'do'}n't change {x['name']}. {x['name']} doesn't count as memory of the C library here; the stream to which it points does.")
    return out
