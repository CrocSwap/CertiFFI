# SPDX-License-Identifier: Apache-2.0
"""A name of your own for a function whose name Lean can't use, or that two functions share.

    quorem_isra from "quorem.isra.0"
    common_1 from "common" in "asinh.c"
    common_1 from "common" at 0x38f8
    add_one at 0x7b0 to 0x7b8

The first name is for the files and for Lean. The rest chooses exactly one function of the program file, or the command stops.
`in` is the source file under which the table of symbols lists a function; only a local (`static`) function stands under one.

Two readers choose separately: `choose` here, and tools/walk_gen/safety/linked.py or shifted.File.resolve. They share no code, and `agree` compares
their results. What neither can find is that the author meant another function of the same name: only `lines` shows that.
It uses the standard library alone."""
import functools
import re
import shlex
import struct
from typing import NamedTuple

PLAIN = re.compile(r"[A-Za-z_][A-Za-z0-9_]*")
TEXT = r'"([ !#-~]+)"'                                    # what can be seen in ASCII, without a quotation mark
SPELLED = re.compile(rf"([A-Za-z_][A-Za-z0-9_]*) +from +{TEXT}(?: +in +{TEXT}| +at +0x([0-9a-fA-F]{{1,16}}))?")
RANGE = re.compile(r"([A-Za-z_][A-Za-z0-9_]*) +at +0x([0-9a-fA-F]{1,16}) +to +0x([0-9a-fA-F]{1,16})")
COLD = re.compile(r"(.+)\.cold(?:\.\d+)?")
COPY = re.compile(r"(.+?)(?:\.(?:isra|constprop)(?:\.\d+)?)+")
PART = re.compile(r"(.+?)(?:\.part(?:\.\d+)?)+")
FUNCTION, FILE, CHOOSER, LOCAL = 2, 4, 10, 0
SHOWN = 10
NOT_ELF = "ERROR: not a little-endian ELF64 program for AArch64 with fixed addresses"


class Named(str):
    """The author's own name, and the choice behind it. As a text it is only the own name."""
    def __new__(cls, own, symbol, file=None, at=None):
        self = super().__new__(cls, own)
        self.symbol, self.file, self.at = symbol, file, at
        return self


class Span(Named):
    """A range the author chose. Other declared starts are possible tail-call destinations."""
    def __new__(cls, own, start, end):
        self = super().__new__(cls, own, None, at=start)
        # `starts`: where a jump out may go besides. `described`: has the command an option for a function that is only described? `found`: what the unwind table says, see ranges.confirmed.
        # `marks`: names of the file in the range that don't say where a function begins and ends, as (address, name). `same`: those with exactly these ends that `choose` can't take, as (name, is it a function).
        self.end, self.starts, self.described, self.found, self.marks, self.same = end, frozenset(), False, None, (), ()
        self.stub = None                    # The function of this file for which the linker made these four instructions, see own_names.stub.
        return self

    def notice(self):
        said = "" if self.found is None else (
            ("" if self.same else " No name in the file confirms it.") + " The file's unwind table has an entry with the same start and end. Such an entry can also belong to a part of a function." if self.found is True else
            f" The file's unwind table doesn't confirm the start or the end: {self.found}." if self.same else f" Nothing in the file confirms the start or the end: {self.found}.")
        said += "".join(f" The file has the name {shown(text)} with the same start and end, but {'only in its table of exported names' if function else 'not as that of a function'}, so this command can't take it."
                        for text, function in self.same[:SHOWN])
        said += f" This script has read all four instructions: they are the linker's stub for {self.stub}, a function of this file." if self.stub else ""
        said += "" if self.found is None else " Nothing here says which function of the source this is."
        if self.marks:
            said += " Names that don't tell where a function begins and ends stand in this range: " + ", ".join(f"{shown(text)} at {at:#x}" for at, text in self.marks[:SHOWN]) + (f" and {len(self.marks) - SHOWN} more" if len(self.marks) > SHOWN else "") + ". They can be functions of their own or marks inside of one."
        return f"A person chose the range for {self} from {self.at:#x} up to but not including {self.end:#x} ({self.end - self.at} bytes). No source file was used.{said}"


def unread(why, at):
    return f"The file's unwind table can't be read ({why}), so nothing shows whether a function begins at {at:#x}, to which the code jumps. " if why else ""


class Entry(str):
    """An assumed target, with no extent. Never resolve this label as a symbol."""
    def __new__(cls, own, at):
        self = super().__new__(cls, own)
        self.at = self.target = at
        return self

    unread = None          # Why the unwind table could not be asked about a jump to this address, see `File.called`.

    def notice(self):
        return unread(self.unread, self.target) + f"A person chose the name {self} and the address {self.at:#x}. No symbol table confirms this choice. Its code was not compared. This check can't tell whether it is one of the functions that it refuses by name, such as setjmp. The file doesn't say whether this function follows the usual rules for calls."


class Alias(Named):
    """An exact symbol behind --assumed. Keep the spelling separate from its resolved address."""
    def __new__(cls, name, found):
        self = super().__new__(cls, str(name), name.symbol, name.file, name.at)
        self.target = found.address
        return self

    unread = None

    def notice(self):
        return unread(self.unread, self.target) + f'A person chose the name {self} for the function "{self.symbol}" at {self.target:#x} in the symbol table. Its behaviour is assumed.'


def by_address(name):
    return isinstance(name, (Entry, Alias))


def definitions(file):
    """Defined symbols from BOTH tables. An address must not hide even a name that occurs in only one table."""
    from .shifted import need, table
    for _, kind, _, _, pos, size, link, _, _, stride in file.sections:
        if kind not in (2, 11):
            continue
        need(stride == 24 and size % 24 == 0 and 0 < link < len(file.sections), "invalid symbol table")
        _, typ, _, _, off, n, *_ = file.sections[link]
        need(typ == 3 and off + n <= len(file.data), "invalid string table for symbols")
        strings = file.data[off:off + n]
        for label, info, _, section, at, length in table(file.data, pos, 24, size // 24, "<IBBHQQ"):
            if not section or info & 15 in (3, FILE, 6):  # Sections, files and TLS offsets are not addresses of objects here.
                continue
            end = strings.find(b"\0", label)
            need(end >= 0, "invalid symbol name")
            yield strings[label:end].decode("utf-8", "surrogateescape"), info & 15, at, length, section


def check_entry(file, name, leaves=False):
    """Check the entry instruction's location, never infer the length of the function. `leaves`: it is given with --exit."""
    from . import constants, joint, shifted, stubs
    from .shifted import need
    at = name.target
    need(at % 4 == 0, f"{at:#x} is not a multiple of 4")
    if leaves:
        need(not joint.known_word(name), f"{name} is the name of a function of the C or C++ library, and nothing in the file says that it stands at {at:#x}. Choose a name of your own")
    else:
        joint.refuse_unfit([name])
    need(name not in joint.CONTRACTS, f"{name} names a library contract. Use --library for that contract or choose another name")
    # The judge knows a reviewed description by the name alone. Here a person chose the name, so nobody has read the code at this address.
    need(name not in joint.LISTED, f"{name} is a function of the C library with a reviewed description, and nothing in the file says that it stands at {at:#x}. Choose a name of your own")
    # Everything after this knows the function by the chosen name, also the plain look for system calls.
    others = [at for n, _, at, _, _ in definitions(file) if n == name and at != name.target]
    need(not others, f"the file has something else named {name}, at {', '.join(f'{x:#x}' for x in sorted(set(others)))}. Choose another name")
    hits = [(sec, h) for sec, h in zip(file.section_names(), file.sections)
            if h[1] == 1 and h[2] & 7 == 6 and h[3] <= at and at + 4 <= h[3] + h[5]]
    need(len(hits) == 1, f"{at:#x} does not lie in one code section")
    (sec, h), = hits
    file.on_code_pages(name, at, 4)
    pos = h[4] + at - h[3]
    need(file.bytes(at, 4) == file.data[pos:pos + 4], f"the file's section table and its load segments show different code at {at:#x}")
    if shifted.movable(file.data) or constants.with_loader(file.data):
        if stub := stubs.name(file, at):
            need(not leaves, f"at {at:#x} stands the stub of {shown(stub)}. Give --exit {shown(stub)}")
            joint.refuse_unfit([shown(stub)])
        file.guard(at, "the address is")
    need(sec and sec not in shifted.STUBS and file.stub_slot(at) is None, f"{at:#x} is a linker stub or cannot be distinguished from one")
    known = sorted({n for n, typ, start, size, _ in definitions(file)
                    if n and (typ in (FUNCTION, CHOOSER, 1) or typ == 0 and not n.startswith("$"))
                    and start <= at < start + max(size, 1)})
    if not leaves:
        joint.refuse_unfit(list(map(shown, known)))
    if isinstance(name, Alias):
        # Keep both readers' checks on the symbol, its extent and its mapping.
        if shifted.movable(file.data):
            start, _ = file.read_one(name)
        else:
            from . import listing
            _, start, length = choose(file.data, name, "--assumed")[:3]
            sections, segments = listing.tables(file.data)
            listing.in_memory(file.data, sections, segments, name, start, False)
            other, size, _ = listing.linked._choose(file.data, sections, name)
            need((other, size) == (at, length), f"two ways of reading the symbol table give different results for {name}. Please report this file")
        need(start == at and name.symbol in known, f"{name.symbol} does not begin at {at:#x}")
    elif known:
        raise ValueError(f"{at:#x} belongs to {' or '.join(map(shown, known))}. Use the function's name instead of an address")


def exits(data, texts):
    """Read the joint claim's --exit options: NAME, or 'NAME at 0xADDRESS' for a function without a symbol, which becomes an Entry."""
    from . import constants, shifted
    out, file = [], None
    for text in texts:
        match = None if isinstance(text, Entry) else re.fullmatch(r"([A-Za-z_][A-Za-z0-9_]*) +at +0x([0-9a-fA-F]{1,16})", text)
        if match is None and not isinstance(text, Entry):
            if " " in text:
                raise SystemExit(f"ERROR: --exit {shown(text)}: write NAME, or 'NAME at 0xADDRESS' for a function without a symbol")
            if any(by_address(n) and str(n) == text for n in out):
                raise SystemExit(f"ERROR: --exit {shown(text)}: choose a name and give each name and each address only once")
            out.append(text)
            continue
        name = text if match is None else Entry(match[1], int(match[2], 16))
        if name == "_" or any(str(n) == str(name) or by_address(n) and n.target == name.target for n in out):        # One name for two places would mean two things in the answer.
            raise SystemExit(f"ERROR: --exit {spelled(name)}: choose a name and give each name and each address only once")
        try:
            file = file or constants.opened(data)
            check_entry(file, name, leaves=True)
            if shifted.movable(data):
                name.unread = file.begins("the code leaves to", name.target, name, ())
        except (ValueError, IndexError, struct.error) as why:
            raise SystemExit(f"ERROR: --exit {spelled(name)}: {why}") from None
        out.append(name)
    return out


def goes_to(data, code):
    """The addresses that the functions `code` call, or to which they jump, directly. Only for a message: what can't be read is left out."""
    from . import constants
    found = set()
    for name in code:
        try:
            given = parse(name, "--function") if type(name) is str and SPELLED.fullmatch(name) else name
            at = getattr(given, "target", None) or getattr(given, "at", None)
            one, = [f for f in table(data)[0].get(getattr(given, "symbol", given), ()) if at in (None, f.address)]
            words = struct.unpack(f"<{one.size // 4}I", constants.opened(data).bytes(one.address, one.size // 4 * 4))
        except (AttributeError, IndexError, TypeError, ValueError, struct.error, SystemExit):
            continue
        for i, word in enumerate(words):
            if word >> 26 in (0b000101, 0b100101):                      # B, BL
                found.add(one.address + 4 * (i + ((word & 0x3FFFFFF ^ 1 << 25) - (1 << 25))))
    return found


def descriptions(data, texts, code=()):
    """Read the joint claim's --assumed options. Preserve ordinary names, including names of stubs. `code`: the functions whose calls are meant, for the message on a name that stands twice."""
    from . import constants
    names, addresses, file = [], {}, None
    for text in texts:
        if isinstance(text, Named) or SPELLED.fullmatch(text):
            selected = text if isinstance(text, Named) else parse(text, "--assumed")
            if isinstance(selected, Span):
                raise SystemExit("ERROR: --assumed takes no end address")
            if selected.at is None:
                try:
                    matches = table(data)[0].get(selected.symbol, ())
                except (IndexError, ValueError, struct.error):
                    raise SystemExit(NOT_ELF) from None
                if len(matches) > 1:
                    where = ", ".join(f"{f.address:#x}" for f in matches[:SHOWN])
                    meant = [f for f in matches if f.address in goes_to(data, code)]
                    give = [option("--assumed", Named(str(selected), selected.symbol, at=f.address)) for f in (meant or matches)[:SHOWN]]
                    raise SystemExit(f'ERROR: The program has {len(matches)} functions "{selected.symbol}" at {where}. ' + (
                        f"Your code calls the one at {meant[0].address:#x}: give {give[0]}" if len(meant) == 1 else
                        f"Your code calls {len(meant)} of them. Give each a name of its own and its address, for example {give[0]}" if meant else
                        f"Choose one by address, for example {give[0]}"))
            found = choose(data, selected, "--assumed")
            extent(table(data)[0], found.address)
            name = Alias(selected, found)
        elif isinstance(text, Entry):
            name = text
        elif match := re.fullmatch(r"([A-Za-z_][A-Za-z0-9_]*) +at +0x([0-9a-fA-F]{1,16})", text):
            name = Entry(match[1], int(match[2], 16))
        elif " " in text:
            raise SystemExit(f"ERROR: --assumed {shown(text)}: write NAME, 'NAME from \"SYMBOL\"' or 'NAME at 0xADDRESS' without an end address")
        else:
            names.append(text)
            continue
        if name == "_" or name.target in addresses:
            raise SystemExit(f"ERROR: --assumed {spelled(name)}: choose a name and give each address only once")
        try:
            file = file or constants.opened(data)
            check_entry(file, name)
        except (ValueError, IndexError, struct.error) as why:
            raise SystemExit(f"ERROR: --assumed {spelled(name)}: {why}") from None
        addresses[name.target] = name
        names.append(name)
    for name in addresses.values():
        if names.count(name) > 1:
            raise SystemExit(f"ERROR: --assumed {name} is given twice")
    return names


def spelled(name):
    """The name as it stands on the command line."""
    if isinstance(name, Entry):
        return f"{name} at {name.at:#x}"
    if isinstance(name, Span):
        return f"{name} at {name.at:#x} to {name.end:#x}"
    if not isinstance(name, Named):
        return str(name)
    return f'{name} from "{name.symbol}"' + (f' in "{name.file}"' if name.file is not None else f" at {name.at:#x}" if name.at is not None else "")


def option(flag, name):
    """The whole option, ready to copy into a shell."""
    return f"{flag} {shlex.quote(spelled(name))}"


def shown(text):
    """A text of the program file in a message: it can't bring a line or a control character of its own."""
    return text if re.fullmatch(r"[ -~]+", text) else ascii(text)


def no_length(name):
    """Why a function whose size is 0 in the program file is refused: the same words for every kind of file."""
    symbol = shown(getattr(name, "symbol", None) or name)
    return (f"the program file gives no length for {name} (its size is 0), so `check` can't tell which instructions belong to it. "
            f"In a file of your own in assembly, write `.size {symbol}, .-{symbol}` behind the function and build it again")


def own(symbol, taken=(), number=True):
    """A plain name made from a symbol, and none of `taken`."""
    text = symbol if number else re.sub(r"\.\d+$", "", symbol)
    base = re.sub(r"[^A-Za-z0-9_]", "_", text)
    base = base if PLAIN.fullmatch(base) and base != "_" else "f_" + base
    tries = (f"{base}_{i}" for i in range(1, len(taken) + 2))
    return next(n for n in ([base] if base != symbol else []) + list(tries) if n not in taken)


def cold(symbol):
    if found := COLD.fullmatch(symbol):
        raise SystemExit(f'ERROR: "{symbol}" looks like a part of {found[1]} that the compiler moved away, and not like a function. It cannot be proved by itself.')


def parse(text, flag):
    """The name behind an option: a plain one as it is, or a `Named`."""
    if PLAIN.fullmatch(text) and text != "_":
        return text
    if flag in ("--function", "--callee") and (found := RANGE.fullmatch(text)) and found[1] != "_":
        return Span(found[1], int(found[2], 16), int(found[3], 16))
    if (found := SPELLED.fullmatch(text)) and found[1] != "_":
        cold(found[2])
        return Named(found[1], found[2], found[3], found[4] and int(found[4], 16))
    if re.fullmatch(r"[!#-~]+", text):
        cold(text)
        raise SystemExit(f"ERROR: Lean can't use the name {text}. Choose a name of your own: {option(flag, Named(own(text, number=False), text))}")
    raise SystemExit(f"ERROR: {flag} {shlex.quote(text) if re.fullmatch('[ -~]*', text) else ascii(text)} can't be read. Write NAME, or 'NAME from \"SYMBOL\"', "
                     "and behind it in \"FILE\" or at 0x... if needed.")


class Found(NamedTuple):
    section: int            # 0: only an address, in no section of the file
    address: int
    size: int
    files: tuple


@functools.lru_cache(maxsize=2)
def table(data):
    """({name: its functions, by address}, the same for all choosers (IFUNC)), from .symtab, falling back to .dynsym in a movable file."""
    if data[:6] != b"\x7fELF\x02\x01" or struct.unpack_from("<HH", data, 16) not in ((2, 183), (3, 183)):
        raise ValueError("not such a program")
    start, = struct.unpack_from("<Q", data, 40)
    size, count = struct.unpack_from("<HH", data, 58)
    heads = [struct.unpack_from("<IIQQQQIIQQ", data, start + i * size) for i in range(count)]
    seen, choosers = {}, {}
    kind = 11 if data[16] == 3 and not any(h[1] == 2 for h in heads) else 2
    for head in heads:
        if head[1] != kind:
            continue
        names, file = heads[head[6]][4], None
        limit = names + heads[head[6]][5]
        if head[9] != 24 or head[5] % 24 or limit > len(data):
            raise ValueError("invalid symbol table")
        for at in range(head[4], head[4] + head[5], 24):
            label, info, _, section, value, length = struct.unpack_from("<IBBHQQ", data, at)
            text = data[names + label:data.index(b"\0", names + label, limit)].decode("utf-8", "surrogateescape")       # Two names never become one.
            if info & 15 == FILE:
                file = text or None                       # The linker ends the list of files with an entry without a name.
            elif section and info & 15 in (FUNCTION, CHOOSER):
                files = (seen if info & 15 == FUNCTION else choosers).setdefault(text, {}).setdefault((section if section < count else 0, value, length), set())
                if info >> 4 == LOCAL and file is not None:
                    files.add(file)
    return tuple({text: tuple(Found(*key, tuple(sorted(files))) for key, files in sorted(some.items(), key=lambda x: (x[0][1:], x[0][0])))
                  for text, some in kind.items()} for kind in (seen, choosers))


def shortest(symbol, name, some, one):
    """`name` with the shortest choice that leaves only `one` of the functions `some`."""
    if len(some) == 1:
        return Named(name, symbol)
    for file in one.files:
        if re.fullmatch(r"[ !#-~]+", file) and sum(file in other.files for other in some) == 1:
            return Named(name, symbol, file)
    return Named(name, symbol, None, one.address)


def several(symbol, name, some, flag):
    """The refusal if a name fits several functions."""
    rows = [f"{f.address:#x} ({f.size} bytes, {' and '.join(map(shown, f.files)) or 'no source file listed'})" for f in some]
    rows = ", ".join(rows[:SHOWN]) + (f" and {len(rows) - SHOWN} more" if len(rows) > SHOWN else "")
    ways = [shortest(symbol, name, some, f) for f in some if f.section and sum(g.address == f.address for g in some) == 1]
    if not ways:
        raise SystemExit(f'ERROR: The program has conflicting entries for "{symbol}": {rows}.')
    first = next((way for way in ways if way.file is not None), ways[0])
    raise SystemExit(f'ERROR: The program has {len(some)} functions "{symbol}": {rows}. Choose one: {option(flag, first)}' + (
        ". The command is then valid for this build only." if first.file is None else
        ", or at 0x... for one without a source file." if any(not f.files for f in some) else "."))


def choose(data, name, flag="--function"):
    """The one function that a `Named` means. Stops if there is none, or more than one."""
    if isinstance(name, Span):
        from . import ranges
        return ranges.choose(data, name)
    try:
        found, choosers = table(data)
    except (ValueError, IndexError, struct.error):
        raise SystemExit(NOT_ELF) from None
    symbol = name.symbol
    some = found.get(symbol, ())
    if any((name.at is None or f.address == name.at) and (name.file is None or name.file in f.files) for f in choosers.get(symbol, ())) or not some and symbol in choosers:
        from ..walk_gen.safety import flags
        raise SystemExit(f"ERROR: {flags.ifunc(symbol)}")
    if not some:
        raise SystemExit(f'ERROR: The program has no function "{symbol}".')
    if name.at is not None:
        here = [f for f in some if f.address == name.at]
        if not here:
            raise SystemExit(f'ERROR: The function "{symbol}" does not begin at {name.at:#x}.')
        some = here
    if name.file is not None:
        here = [f for f in some if name.file in f.files]
        if not here:
            raise SystemExit(f'ERROR: The program lists no function "{symbol}" under {name.file}.')
        if len(here) > 1:
            rows = ", ".join(f"{f.address:#x} ({f.size} bytes)" for f in here[:SHOWN]) + (f" and {len(here) - SHOWN} more" if len(here) > SHOWN else "")
            raise SystemExit(f'ERROR: The program has {len(here)} functions "{symbol}" under {name.file}: {rows}. Write at 0x... instead. '
                             "The command is then valid for this build only.")
        some = here
    if len(some) > 1:
        several(symbol, name, some, flag)
    if not some[0].section:
        raise SystemExit(f'ERROR: The program has no function "{symbol}".')
    return some[0]


def take(data, function, callees=(), assumed=(), described=None):
    """The names behind --function, --callee and --assumed, and {address: name} for those with `from`. Stops at a name that can't be
    read, that doesn't choose exactly one function, or that chooses one that another name has already chosen.
    `described`: what `descriptions` gave, None for a command that takes no such function. A jump out of a range may go to such an address, as it may to another range."""
    asked = [("--function", function), *(("--callee", c) for c in callees), *(("--assumed", c) for c in assumed)]
    asked = [(flag, parse(text, flag)) for flag, text in asked]
    names = [name for _, name in asked]
    out = names[0], names[1:1 + len(callees)], names[1 + len(callees):]
    try:
        found = table(data)[0]
    except (ValueError, IndexError, struct.error):
        found = {}                                        # Without `from` the older messages follow.
    manual = [n for n in names if isinstance(n, Span)]
    for n in manual:
        n.starts, n.described = frozenset(m.at for m in manual if m is not n) | {d.target for d in described or () if by_address(d)}, described is not None
    book, places = {}, {}
    for flag, name in asked:
        if isinstance(name, Named):
            if names.count(name) > 1:
                raise SystemExit(f"ERROR: --callee or --assumed {name}: letters, digits and _ only, once, and not the function itself")
            at = choose(data, name, flag).address
            book[at] = name
        else:
            some = found.get(name, ())
            if len(some) > 1:
                several(name, own(name, names), some, flag)
            if not some:
                continue
            at = some[0].address
        extent(found, at)
        places.setdefault(at, []).append(name)
    for n in manual:
        if any(n.at < at < n.end for at in places):
            raise SystemExit("ERROR: overlapping functions")
    for at, same in places.items():
        if len({*same}) > 1:                              # The same option twice has its own messages.
            raise SystemExit(f"ERROR: {same[0]} and {same[1]} are the same function at {at:#x}. Name it once.")
    return *out, book


def called(call, given, book):
    """Which of the names `given` a call goes to. A name with `from` counts by its address alone: another function of the file may
    really be called like it."""
    if (name := book.get(call["address"])) is not None:
        return [name] if name in given else []
    plain = {g for g in given if not isinstance(g, Named)}
    return [n for n in call["names"] if n in plain]


def check_calls(data, calls):
    found, _ = table(data)
    for call in calls:
        extent(found, call["address"])


def extent(found, at):
    """Names of one address must describe the same code. Only look at addresses in use.
    Size 0 says nothing: functions written in assembler often have a second name without a size. Whoever asks for that name is still refused, for it has no code."""
    sizes = {f.size for group in found.values() for f in group if f.address == at} - {0}
    if len(sizes) > 1:
        raise SystemExit(f"ERROR: different sizes for the function at {at:#x}: " +
                         ", ".join(f"{shown(n)} ({f.size} bytes)" for n, group in found.items() for f in group if f.address == at))


def suggestion(data, address, taken):
    """One unambiguous spelling for this address. Never parse a name back from a diagnostic."""
    found, choosers = table(data)
    extent(found, address)
    here = [(n, f) for n, group in found.items() for f in group if f.address == address and f.section
            and re.fullmatch(r"[ !#-~]+", n) and not COLD.fullmatch(n) and n not in choosers]
    for symbol, one in sorted(here):
        if PLAIN.fullmatch(symbol) and symbol != "_" and len(found[symbol]) == 1 and symbol not in taken:
            return symbol
    for symbol, one in sorted(here):
        if sum(f.address == address for f in found[symbol]) == 1:
            return shortest(symbol, own(symbol, taken), found[symbol], one)


def hint(data, address, taken):
    name = suggestion(data, address, taken)
    return option("--callee", name) if name else None


def ask(data, name, call, taken, allow_never=True):
    """The name of a called function that was not given, and what to say of it. A plain name that only this function has can be followed, so that a deeper reason
    comes first. Every other one stops here: it needs a name of your own."""
    chosen = suggestion(data, call["address"], taken)
    if chosen is None:
        raise SystemExit(f"ERROR: {name} reaches {call['address']:#x}, which has no usable function name")
    symbol = getattr(chosen, "symbol", chosen)
    leave = symbol if len(table(data)[0][symbol]) == 1 and re.fullmatch(r"[A-Za-z0-9_.$@]+", symbol) and symbol not in taken else hex(call["address"])
    tail = "" if not allow_never or data[16] == 3 else f", or --never {shlex.quote(leave)} to leave out the ways to it"
    said = f"ERROR: {name} reaches {shown(symbol)}: add {option('--callee', chosen)}{tail}"
    if isinstance(chosen, Named):
        raise SystemExit(said)
    return chosen, said


def bind(data, function, options, calls):
    """The memory description names folders. Match each --callee to its folder, keeping the description's order."""
    by_name = {}
    for text in options:
        name = parse(text, "--callee")
        if name not in calls or name in by_name:
            raise SystemExit(f"ERROR: --callee {name} must occur once and be named behind `calls`")
        by_name[name] = text
    if isinstance(function, Named) and function in calls:
        raise SystemExit(f"ERROR: calls {function}: that is your own name for the function itself. Choose another one for it")
    for c in calls:
        if c not in by_name:
            some = table(data)[0].get(c, ())
            if len(some) > 1:
                several(c, c, some, "--callee")
    return take(data, spelled(function), [by_name.get(c, c) for c in calls])


class Differ(SystemExit):
    """The two readers chose differently. `checked` is the text for a command that writes nothing."""
    def __init__(self, name):
        start = f"ERROR: Two parts of this tool chose different functions for {spelled(name)}. That is a fault of the tool, not of your command. "
        super().__init__(start + "Nothing was written.")
        self.checked = start + "Nothing was checked."


def agree(data, name, address, words):
    """Compare the function that the other reader has chosen with ours."""
    if isinstance(name, Named):
        mine = choose(data, name)
    else:
        some = table(data)[0].get(name, ())
        if len(some) != 1:
            raise Differ(name)
        mine = some[0]
    if (mine.address, mine.size) != (address, 4 * words):
        raise Differ(name)


def lines(data, names):
    """Report each address, size and source, including plain aliases."""
    out = []
    for name in names:
        if isinstance(name, Span):
            choose(data, name)
            out.append(name.notice())
            continue
        if not isinstance(name, Named):
            name = Named(name, name)
        one = choose(data, name)
        out.append(f'{name} is the function "{name.symbol}" at {one.address:#x}, {one.size} bytes.'
                   + (" The symbol table lists it under " + " and ".join(map(shown, one.files)) + "." if one.files else " No source file is listed."))
        if found := COPY.fullmatch(name.symbol):
            out.append(f'The name "{name.symbol}" looks like a copy that the compiler made from `{found[1]}`. The arguments of such a copy can differ from those in '
                       f"the source: read them from the instructions. A theorem about it says nothing about `{found[1]}` itself, nor about other copies.")
        elif found := PART.fullmatch(name.symbol):
            out.append(f'The name "{name.symbol}" looks like a piece of `{found[1]}` that the compiler made a function of its own. Its arguments need not be those of '
                       f"`{found[1]}`: read them from the instructions. A theorem about it says nothing about `{found[1]}` itself.")
    return out
