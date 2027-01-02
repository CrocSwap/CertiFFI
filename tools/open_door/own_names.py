# SPDX-License-Identifier: Apache-2.0
"""Variables and functions of this file that its own code finds through the loader's table, because other files can see their names.

The linker leaves such a place (R_AARCH64_GLOB_DAT) to the loader, and the loader looks for the name in the program first, then in one library after the other. If no
earlier file has the name, it writes the address of the variable in THIS file. The joint claim then names place and address in `links`, like any address that the
loader writes. A function is called through the linker's stub: four instructions that load its address from such a place (R_AARCH64_JUMP_SLOT) and jump there. The stub is then
compared code like any other, given as a range. That no other file takes the name over can't be read from this file: it is an assumption, and `lines` says so to the reader.
If the author only describes such a function, that assumption isn't needed: the description then holds of whatever function the loader puts there, as for a function of another library.

Everything here only reads the file and refuses. judge.lean compares place and address with the statement."""
import collections
import re
import struct
import typing

from . import outer, stack_guard

FUNCTION, SIZE = 2, 16           # The type of a symbol, and the bytes of a stub.
KINDS = {6: "memory of a thread", 10: "a function that the program picks when it starts"}
RESERVED = 0xff00           # From here on the number of a section has a meaning of its own, such as an address that doesn't move with the file.
# Variables of the C library. Programs bring some of them on purpose or get a copy, and the library then uses that one.
LIBRARY = {*outer.BESIDE, *(name for names in outer.SAME for name in names), "optarg", "optind", "opterr", "optopt", "h_errno", "signgam", "getdate_err", "re_syntax_options", "rcmd_errstr", "svc_fdset",
           "svc_pollfd", "svc_max_pollfd", "loc1", "loc2", "locs", "obstack_alloc_failed_handler", "obstack_exit_failure", "mallwatch", "_res", "_IO_2_1_stdin_", "_IO_2_1_stdout_", "_IO_2_1_stderr_"}
FAMILIES = ("argp_", "error_", "__malloc_", "__free_", "__realloc_", "__memalign_", "__after_morecore_")
# A program or a library that is loaded before often brings its own.
ALLOCATORS = ("malloc", "free", "calloc", "realloc", "memalign", "posix_memalign", "aligned_alloc", "malloc_usable_size", "valloc", "pvalloc", "cfree", "reallocarray")
LIBRARIES = ("libc.so", "ld-linux", "libm.so", "libpthread.so", "libc.musl", "ld-musl")


VARIABLE, COMPARED, DESCRIBED = "variable", "function", "described"
WEAK, UNIQUE = 2, 10


class Own(typing.NamedTuple):
    """What the loader's table has for a name of this file: the name, its address in the file, what it is, and how the name is bound."""
    name: str
    at: int
    kind: str
    bound: int = 1


def clean(text):
    """A path from a file, without signs that could begin a line of their own in the answer."""
    return "".join(c if c.isprintable() else ascii(c)[1:-1] for c in str(text))


def plain(name):
    """ValueError unless the name from the file's table can stand in an answer as it is."""
    if not re.fullmatch(r"[A-Za-z0-9_.$]+", name):
        raise ValueError(f"the name {ascii(name)} in the table of this file has signs that no name of a function or variable should have")
    return name


def symbols(file):
    """{name: [(number, type, special marks, number of the section, address, size)]} of all names that the loader can read in this file. ValueError if the file doesn't say how many there are."""
    if (known := getattr(file, "loader_symbols", None)) is not None:
        return known
    tables = [h for h in file.sections if h[1] == 11 and h[3] == file.tags[stack_guard.SYMTAB]]
    if len(tables) != 1 or 10 not in file.tags:
        raise ValueError("the file doesn't say how many names it has for the loader")
    texts, out = file.bytes(file.tags[stack_guard.STRTAB], file.tags[10]), collections.defaultdict(list)
    for number, (label, info, other, section, at, size) in enumerate(struct.iter_unpack("<IBBHQQ", file.bytes(tables[0][3], tables[0][5] // 24 * 24))):
        out[texts[label:texts.find(b"\0", label)].decode("latin1")].append((number, info & 15, other, section, at, size))
    file.loader_symbols = out
    return out


def alone(file, name, number):
    """ValueError if the file has this name twice for the loader, or if the loader treats it in a special way."""
    rows = symbols(file)[name]
    if [row[0] for row in rows] != [number]:
        raise ValueError(f"the file has {len(rows)} entries with the name {name} for the loader, for example in two versions. This is not supported yet")
    if rows[0][2] & 0x83 and rows[0][1] == FUNCTION:
        raise ValueError(f"the name {name} has special marks in the table of this file ({rows[0][2]:#x}): not visible everywhere, or called in another way than usual. This is not supported yet")


def defines(file, number):
    """Does this file itself define the name that the loader looks for?"""
    return bool(number) and outer.entry(file, number)[2]


def within(file, number, ranges):
    """Is it a variable of this file, and does one of `ranges` hold a byte of it?"""
    what, _, here, goes, size = outer.entry(file, number)
    return here and what != FUNCTION and any(first < goes + max(size, 1) and goes < first + room for first, room in ranges or ())


def soname(file):
    at = file.tags.get(14)
    if at is None or stack_guard.STRTAB not in file.tags:
        return ""
    out = b""
    while len(out) < 256 and (one := file.bytes(file.tags[stack_guard.STRTAB] + at + len(out), 1)) != b"\0":
        out += one
    return out.decode("latin1")


def place(file, at, width, ranges):
    """The Own of the variable or function whose address the loader writes at `at`. ValueError unless only the question is left which file the loader takes.
    A variable must lie in one of `ranges`. A function can also be one whose code is not compared: then `code_address` tells the reader."""
    hits = stack_guard._overlapping_relocs(file, at, width)
    if len(hits) != 1 or sum(at < start + size and start < at + 8 for start, size in file.written) != 1:
        raise ValueError(f"the loader writes more than once at {at:#x}")
    (start, kind, number, addend), = hits
    name = stack_guard.symbol(file, number)
    if kind not in (stack_guard.GLOB_DAT, stack_guard.JUMP_SLOT) or not name or not defines(file, number):
        raise ValueError(f"the place {start:#x} doesn't hold the address of a variable or function of this file by its name")
    plain(name)
    if start != at or width != 8 or at % 8:
        raise ValueError(f"only the whole address of {name}, the 8 bytes at {start:#x}, can be loaded, not {width} bytes at {at:#x}")
    if addend:
        raise ValueError(f"the place {at:#x} for the address of {name} has addend {addend:+d}, not 0")
    if not stack_guard._stays(file, at):
        raise ValueError(f"the place {at:#x} for the address of {name} can still be written when the program runs. Link the file with -z relro{' -z now' * (kind == stack_guard.JUMP_SLOT)}")
    what, bound, _, goes, size = outer.entry(file, number)
    section, = struct.unpack("<H", file.bytes(file.tags[stack_guard.SYMTAB] + 24 * number + 6, 2))
    if what == FUNCTION:
        from . import code_address
        if section >= RESERVED or not size or not code_address.whose(file, goes):
            raise ValueError(f"{name} at {goes:#x} is not the beginning of exactly one function of this file with a size")
        if name in ALLOCATORS:
            raise ValueError(f"{name} is a function of this file, and another file may take over its name: programs do that on purpose. This is not supported")
        alone(file, name, number)
        return Own(name, goes, COMPARED, bound)
    if what not in outer.TYPES or kind != stack_guard.GLOB_DAT:
        raise ValueError(f"{name} is {KINDS.get(what, f'a symbol of type {what}')} of this file that others can see, not a variable. This is not supported yet. If no other file needs the name, hide it (-fvisibility=hidden)")
    if section >= RESERVED:
        raise ValueError(f"{name} has an address that doesn't move with the file. This is not supported")
    if name in LIBRARY or name.startswith(FAMILIES) or soname(file).startswith(LIBRARIES):
        raise ValueError(f"{name} is a variable of the C library, and another file may take over its name: programs do that on purpose. This is not supported")
    if any(there == goes for there, other, _, _ in file.relocations if other == stack_guard.COPY):
        raise ValueError(f"{name} is a variable of another library: the loader makes a copy of it in this file. This is not supported yet")
    if not any(first <= goes and goes + max(size, 1) <= first + room for first, room in ranges):
        raise ValueError(f"the code reaches {name} at {goes:#x} through the loader's table. Give the whole variable, {size} bytes, with --variable {name}, or with --constant {name} if nobody can write it. If the code uses the address only as a number, give --outer {name} instead")
    alone(file, name, number)
    if also := sorted(n for n, rows in symbols(file).items() if n != name and any(what in outer.TYPES and there and at < goes + max(size, 1) and goes < at + max(room, 1) for _, what, _, there, at, room in rows)):
        raise ValueError(f"{name} has another name that others can see, {ascii(also[0])}, for the same bytes. A program can take over one of the two and not the other. This is not supported yet")
    return Own(name, goes, VARIABLE, bound)


def stub(file, at):
    """(place, name, address of the function) if the four instructions at `at` are the linker's stub for a function that this file defines. None if no stub begins there. ValueError if one does, but not such a one."""
    slot = file.stub_slot(at)
    if slot is None or file.section_at(at) not in (".plt", ".plt.sec"):
        return None
    words, low = struct.unpack("<4I", file.bytes(at, SIZE)), slot & 0xfff
    if words[1:] != (0xF9400211 | low >> 3 << 10, 0x91000210 | low << 10, 0xD61F0220) or words[0] & 0x9F00001F != 0x90000010:
        raise ValueError(f"the stub at {at:#x} has a form that this script does not know, for example because of -z pac-plt. This is not supported yet")
    hits = [r for r in file.relocations if r[0] == slot]
    if len(hits) != 1 or hits[0][1] != stack_guard.JUMP_SLOT or not defines(file, hits[0][2]):
        raise ValueError(f"the stub at {at:#x} is not for a function of this file")
    own = place(file, slot, 8, ())
    from . import shifted
    if shifted.bti(file.data):
        raise ValueError(f"the stub at {at:#x} jumps through a register to {own.name}, and this file asks Linux to guard its code pages (it is built for BTI). The joint claim has no room for such a jump into compared code. "
                         f"Describe what {own.name} does with --assumed {own.name}, or build the file without BTI (-mbranch-protection=none)")
    return slot, own.name, own.at


def assumed_here(file, stub, number):
    """The Own of the function that the loader looks for with the symbol `number`, for a stub whose function the author only describes, or in front of which the statement ends (--exit). Its code is not compared,
    so a second name for it doesn't matter here. ValueError if it is neither. `stubs.at` looks at the entry and at the slot, and then tells the reader (`file.own`)."""
    what, bound, _, goes, size = outer.entry(file, number)
    name = stack_guard.symbol(file, number)
    ends = name in getattr(file, "fronts", ())
    if not ends and (getattr(file, "own", None) is None or not (file.anyone or any(name == n for n in file.assumed if isinstance(n, str)))):
        raise ValueError(f"the stub at {stub:#x} is for {name}, which this file defines itself, but another file may take over that name. With the joint claim you can describe what {name} does: give --assumed {name}. To prove its code, "
                         f"give --callee {name} and --callee '{name}_stub at {stub:#x} to {stub + SIZE:#x}'")
    plain(name)
    if what != FUNCTION or not size:
        raise ValueError(f"the stub at {stub:#x} is for {name}, which is {KINDS.get(what, f'a symbol of type {what} with {size} bytes')} of this file, not an ordinary function. This is not supported yet")
    if name in ALLOCATORS and not ends:
        raise ValueError(f"the stub at {stub:#x} is for {name}, a function of this file, and another file may take over its name: programs do that on purpose. This is not supported")
    alone(file, name, number)
    return Own(name, goes, DESCRIBED, bound)


def compared(file, name):
    """Is `name` a range that the author chose for exactly such a stub?"""
    from . import naming
    if not isinstance(name, naming.Span) or name.end - name.at != SIZE:
        return False
    try:
        return stub(file, name.at) is not None
    except ValueError:
        return False


def compare(program, library, digest, found):
    """Lines for check --program: which file the loader takes for the names of `found`, when `program` starts with `library`, whose bytes have the sha256 `digest`. Nothing is started.
    ValueError if another file has a name that must be the one of this file, or if that isn't certain. For a function that is only described another file is no fault: then the reader learns of it."""
    from . import load_order
    must, told_of = assumed_names(found), sorted({own.name for own in found.values() if own.kind == DESCRIBED})
    if not must and not told_of:
        raise ValueError("no function or variable here is one whose name another file may take over, so there is nothing to compare. Leave --program out")
    try:
        order = load_order.order(program, library)
    except load_order.Unsure as why:
        raise ValueError(f"it isn't certain which files the loader takes: {clean(why)}") from None
    if order.files[order._index].sha256 != digest:
        raise ValueError(f"{library} has changed while this check ran")
    try:
        taken = load_order.taken(order, must) if must else {}
    except load_order.Unsure as why:
        raise ValueError(f"it isn't certain which file the loader takes for {' or '.join(must)}: {clean(why)}") from None
    if taken:
        raise ValueError("there the loader may take " + ", and ".join(f"{name} from {clean(path)}" for name, path in sorted(taken.items())) + ", not from this file. So the statement may not be about what runs there")
    out = [f"LOOKED AT, for one program: {clean(program)} (sha256 {order.files[0].sha256}) loads this file."]
    if must:
        out += [f"The loader looks through these files before this one, and {' or '.join(must)} was not found in them: {', '.join(clean(one.path) for one in order.files[:order._index])}."]
    for name in told_of:
        try:
            others, own = load_order.possible(order, name)
            places = [*map(clean, others), *["this file"] * own]
            out += [f"There the loader takes {name} from this file, so what is assumed of {name} is assumed of the one that stands here." if not others else
                    f"There the loader may take {name} from {places[0]}. What is assumed of {name} is then assumed of that one: look whether the description fits it." if len(places) == 1 else
                    f"There the loader may take {name} from {', '.join(places[:-1])} or {places[-1]}. Which one can depend on the versions of their names, and check doesn't compare them. What is assumed of {name} is then assumed of the one that it takes: look whether the description fits the function in each of these files."]
        except load_order.Unsure as why:
            out += [f"It isn't certain from which file the loader takes {name}: {clean(why)}. What is assumed of {name} is assumed of whatever it takes."]
    return [" ".join(out) + f" This was worked out from the {len(order.files)} files that the program names, directly or through other libraries, in the order of glibc's loader, by the rules of version 2.39, and as they are on this computer now. "
            "Neither the program nor the loader was started. NOT in it: LD_PRELOAD, LD_LIBRARY_PATH, LD_AUDIT and LD_DYNAMIC_WEAK, a library that the program loads later (dlopen), and another version of one of these files."]


def told(found):
    """What `listing` and `paths` print. `found`: {place: Own}."""
    return [f"FROM THE LOADER: {at:#x} in the table of this file holds the address of {own.name}, a {'variable' if own.kind == VARIABLE else 'function'} of this file that others can see. The file gives it at {own.at:#x}. "
            + (described(own) if own.kind == DESCRIBED else " ".join(condition(own))) for at, own in sorted(found.items())]


def described(own):
    """For a function that the author only describes. Nothing is assumed about which file it comes from."""
    return (f"ASSUMED of {own.name}, whatever file it comes from. This file has a function {own.name}, and nobody has compared its code with the description. The program, or a file loaded earlier, can put another one in its place; "
            "then the same is assumed of that one.")


def condition(own):
    """For a variable or a compared function: the statement speaks of the one in this file."""
    out = [f"ASSUMED, NOT PROVED: when the program runs, {own.name} is the one of this file. That is NOT so if "
           + ("a file loaded earlier has a variable of this name. The program itself can be such a file: if it uses "
              f"{own.name}, it can have a copy of its own, above all if it is linked with -no-pie. " if own.kind == VARIABLE else
              "the program itself, or a file loaded earlier, has a function of this name that others can see (LD_PRELOAD is one way). ")
           + "Then this result says nothing about the run."]
    if own.bound == WEAK:
        out += [f"{own.name} is a weak name. In C++ programs several files often bring the same one, and the loader takes the first. So this condition is often FALSE: look before you rely on it. If LD_DYNAMIC_WEAK is set, a file loaded later can take it over, too."]
    if own.bound == UNIQUE:
        out += [f"{own.name} is a unique name: the whole process has only one, also across files that are loaded with dlopen and RTLD_LOCAL. In C++ programs several files often bring the same one, and the first counts. So this condition is often FALSE: look before you rely on it."]
    return out


def lines(found, compared=()):
    """What `check` prints in its first lines, once for each name. `compared`: what `compare` has found out."""
    out = [line for own in sorted({own for own in found.values() if own.kind != DESCRIBED}) for line in condition(own)]
    return [*out, *(compared or ["No program was looked at. check --program FILE looks whether the loader finds such a name in an earlier file of that one program."] * bool(out))]


def searched(name, library, other):
    """Which code the search for system calls has read, for a described function that the loader can take from `other` files, too."""
    return ((f" That was the {name} of this file. If the loader takes another one, nobody has looked at that one: that it makes no system call" + ("" if library else " and changes no memory of the C library") + " is then only assumed.") if other else "")


def place_line(own):
    """Behind the line on a place of the loader: the file asks for a name there, not for an address."""
    return f" For {own.name} that is so only if {own.name} is the one of this file: see ASSUMED above." if own and own.kind != DESCRIBED else ""


def assumed_names(found):
    """The names that must be the ones of this file."""
    return sorted({own.name for own in found.values() if own.kind != DESCRIBED})


def conditional(found):
    """For the line with the verdict."""
    names = assumed_names(found)
    return f"{' and '.join(names)} being the one{'s' if len(names) > 1 else ''} of this file" if names else ""


def quiet_lines(found, described_, variables, keeping=(), standing=()):
    """For each variable of the statement: which assumed functions could reach it, and what their descriptions say of it. `described_`: {function: {variable: may it change?}}, `variables`: their names.
    `standing`: further described functions whose code stands in this file, called directly. `keeping`: the functions with `library := true`. What such a function keeps for itself may change, and the claim puts no variable there that the statement names. Without it all memory is assumed unchanged that the description does not name."""
    from . import check
    seen = {own.name for own in found.values() if own.kind == VARIABLE}
    here = [own.name for own in found.values() if own.kind == DESCRIBED and own.name in described_]
    out = []
    for one in variables:
        near = [*described_] if one in seen else [n for n in described_ if n in here]
        calm, may = [n for n in near if not described_[n].get(one)], [n for n in near if described_[n].get(one)]
        if calm:
            why = f"Other files can reach {one} by its name." if one in seen else f"{check.listed(calm)} {'stands' if len(calm) == 1 else 'stand'} in this file and could."
            out += [f"ASSUMED, NOT PROVED: {check.listed(calm)} {'does' if len(calm) == 1 else 'do'} not change {one}. {why}"]
        out += [f"The description lets {check.listed(may)} change {one}."] if may else []
    return out + [f"{one} may also change memory of its own and of the C library. A variable of this file that the statement does not name can be such memory: the result does not say what stands in it afterwards." if one in keeping else
                  f"ASSUMED, TOO: {one} changes no variable of this file that its description does not name. If it does, for example a counter of its own, the description is false, and the result says nothing about the call." for one in sorted({*here, *standing})]
