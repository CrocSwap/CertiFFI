# SPDX-License-Identifier: Apache-2.0
"""C++ exceptions: where a function goes on if one that it calls throws.

The compiler writes that into two side tables of the program file, not into the code: .eh_frame says which bytes belong to which function,
.gcc_except_table says for which of its calls there is a place to go on, a `catch` block or a cleanup (destructors). No instruction of the function
leads there, so nobody sees it in the code, and g++ often moves such a place away into a piece of its own ("name.cold").

The claims speak of calls that come back. A call that throws does not, so no claim is false because of such a place. But the reader must hear of it.
Nothing here is proved, and nothing depends on it: these are remarks. What can't be read is said, never passed over.
"""
from dataclasses import dataclass
import re
import struct

EH_FRAME = 0x6474e550                   # PT_GNU_EH_FRAME: where the program's own unwinder finds the tables, also in a stripped file.
THROWS = {"cxa_throw", "cxa_rethrow", "cxa_bad_cast", "cxa_bad_typeid", "cxa_throw_bad_array_new_length", "cxa_throw_bad_array_length", "Unwind_RaiseException", "Unwind_Resume", "Unwind_Resume_or_Rethrow", "Unwind_ForcedUnwind"}
HELPER = re.compile(r"ZSt\d+__throw_\w+|ZNSt(?:3__\d|6__ndk1)\d+__throw_\w+|ZSt17rethrow_exception\w+")            # std::__throw_bad_alloc() and its kind.

GOES_ON = "Then the program may go on in a `catch` block of this function or of a caller. THE STATEMENT SAYS NOTHING ABOUT THAT."


def throws(name):
    """Does this function throw a C++ exception, or carry one on, by its name? `name` as `joint.bare` gives it."""
    return name in THROWS or bool(HELPER.fullmatch(name))


@dataclass(frozen=True)
class Place:
    at: int                             # Where the function goes on.
    calls: tuple                        # The instructions, counted from 0, that call something and have this place.
    catches: bool                       # A `catch`, or only a cleanup, after which the exception goes on to the caller.


class Bytes:
    """Reads one number after the other at an address of the program."""
    def __init__(self, loads, data, at):
        self.loads, self.data, self.at = loads, data, at

    missing = "no bytes of the file at {:#x}"

    def take(self, size):
        for start, length, place, _ in self.loads:
            if start <= self.at and self.at + size <= start + length:
                raw = self.data[place + self.at - start:place + self.at - start + size]
                if len(raw) == size:
                    self.at += size
                    return raw
        raise ValueError(self.missing.format(self.at))

    def number(self, form):
        return struct.unpack("<" + form, self.take(struct.calcsize("<" + form)))[0]

    def leb(self, signed=False):
        value = shift = 0
        while True:
            byte = self.number("B")
            value |= (byte & 127) << shift
            shift += 7
            if byte < 128:
                return value - (1 << shift) if signed and byte & 64 else value
            if shift > 63:
                raise ValueError("a number in the table is too long")

    def pointer(self, how, table=None):
        """A pointer in one of the forms of the Linux Standard Base, or None if it is left out. The address that it names, not what stands there."""
        if how == 0xFF:
            return None
        if how & 0x80:                      # The address stands somewhere else, and this is only the place.
            raise ValueError(f"a pointer of the form {how:#x}")
        here, form = self.at, how & 15
        if form not in (0, 1, 2, 3, 4, 9, 10, 11, 12):
            raise ValueError(f"a pointer of the form {how:#x}")
        value = self.leb(form == 9) if form in (1, 9) else self.number({0: "Q", 2: "H", 3: "I", 4: "Q", 10: "h", 11: "i", 12: "q"}[form])
        if not value:
            return 0
        base = {0: 0, 0x10: here, 0x30: table}.get(how & 0x70)
        if base is None:
            raise ValueError(f"a pointer of the form {how:#x}")
        return (value + base) % 2**64


def _start(data):
    """([(address, bytes in the file, place in the file, is it code)] of the loaded parts, the address of the header of the unwind table, or None if the file has none)."""
    if data[:6] != b"\x7fELF\x02\x01":
        raise ValueError("not a little-endian ELF64 file")
    heads, = struct.unpack_from("<Q", data, 32)
    stride, count = struct.unpack_from("<HH", data, 54)
    rows = [struct.unpack_from("<IIQQQQQQ", data, heads + stride * i) for i in range(count)]
    return [(r[3], r[5], r[2], r[1] & 1) for r in rows if r[0] == 1], next((r[3] for r in rows if r[0] == EH_FRAME), None)


def _nothing(data, why):
    """[], if the names of the file's sections show that it has no exception table. Else a ValueError: `why` it can't be found."""
    at, = struct.unpack_from("<Q", data, 40)
    stride, count, names = struct.unpack_from("<HHH", data, 58)
    if not at or not count or not names or names >= count:
        raise ValueError(f"{why}, and without a table of its sections nobody can see whether it has an exception table")
    rows = [struct.unpack_from("<IIQQQQ", data, at + stride * i) for i in range(count)]
    texts = data[rows[names][4]:rows[names][4] + rows[names][5]]
    if any(texts[r[0]:].startswith(b".gcc_except_table") for r in rows if r[5]):
        raise ValueError(f"the file has an exception table, but {why.removeprefix('the file has ')}")
    return []


def _common(read, at):
    """What a common entry (CIE) says: (form of addresses, form of the pointer to the exception table or None, its rules as bytes, whether its entries say how long their own marks are)."""
    one = read(at)
    if (size := one.number("I")) in (0, 0xFFFFFFFF) or one.number("I"):
        raise ValueError(f"no common entry at {at:#x}")
    version, marks = one.number("B"), b""
    while (byte := one.take(1)) != b"\0":
        marks += byte
    if version not in (1, 3) or marks and marks[:1] != b"z":
        raise ValueError(f"a common entry of a form that is not known at {at:#x}")
    one.leb(), one.leb(True), one.number("B") if version == 1 else one.leb()
    code, table = 0, None
    rules = one.at
    if marks:
        extra = one.leb()
        rules = one.at + extra
    for mark in marks[1:].decode("latin-1"):
        if mark == "R":
            code = one.number("B")
        elif mark == "L":
            table = one.number("B")
        elif mark == "P":
            how = one.number("B")
            one.pointer(how & 0x7F, 0)
        elif mark not in "SBG":             # S: a signal frame. B: the return address is signed with key B. G: the stack is tagged.
            raise ValueError(f"a common entry with the mark {mark!r}")
    return code, None if table == 0xFF else table, read(rules).take(at + 4 + size - rules), bool(marks)


def _entries(data, start, stop, rules=None):
    """[(first address of the piece of code, its end, address of its exception table or 0)] for the pieces that have a byte from `start` up to `stop`. The entries of all others are not read.
    `rules`: a dictionary for {first address: the rules for the caller's registers at the first instruction, as bytes of the common entry and of this one}."""
    loads, head = _start(data)
    if head is None:
        return _nothing(data, "the file has no header for the unwind table (.eh_frame_hdr)")
    read = lambda at: Bytes(loads, data, at)
    top = read(head)
    version, frame, count, table = top.take(4)
    if version != 1 or count == 0xFF or table != 0x3B:
        raise ValueError("the unwind table has no sorted list of the form that Linux linkers write")
    top.pointer(frame, head)
    if not (many := top.pointer(count, head)):
        return _nothing(data, "the file has no entry in the sorted list of the unwind table")
    rows = [(head + first, (head + at) % 2**64) for first, at in struct.iter_unpack("<ii", top.take(8 * many))]
    if any(a[0] > b[0] for a, b in zip(rows, rows[1:])):
        raise ValueError("the list of the unwind table is not sorted")
    out, commons = [], {}
    for (first, at), behind in zip(rows, [*(first for first, _ in rows[1:]), 2**64]):
        if first >= stop or behind <= start:
            continue
        one = read(at)
        if (room := one.number("I")) in (0, 0xFFFFFFFF):
            raise ValueError(f"an entry of a form that is not known at {at:#x}")
        here = one.at
        common = here - one.number("I")
        if common not in commons:
            commons[common] = _common(read, common)
        code, side, shared, marked = commons[common]
        if one.pointer(code, head) != first:
            raise ValueError(f"the sorted list and the entry at {at:#x} name different code")
        size = one.pointer(code & 15)
        if rules is not None:
            own = read(one.at)
            if marked:
                extra = own.leb()
                own.at += extra
            rules[first] = shared, own.take(at + 4 + room - own.at)
        if side is not None:                    # Else there is no exception table, and what follows doesn't matter.
            one.leb()
        out.append((first, first + size, one.pointer(side, head) if side is not None else 0))
    return out


def _fresh(rules):
    """Whether the registers of the caller stand, by these rules, as they do at the first instruction of a function: its stack pointer is the caller's, and nothing is saved yet."""
    frame = None
    for raw in rules:
        one = Bytes([(0, len(raw), 0, 0)], raw, 0)
        one.missing = "a rule of an entry is cut off"
        while one.at < len(raw):
            rule = one.number("B")
            if rule >> 6 == 1 or rule in (2, 3, 4):
                if rule & 63 if rule >> 6 else one.number({2: "B", 3: "H", 4: "I"}[rule]):        # From here on the rules speak of a later instruction. An advance by 0 is none.
                    break
                continue
            if rule >> 6 == 2 or rule in (0x05, 0x09, 0x0F, 0x10, 0x11, 0x14, 0x15, 0x16, 0x2C, 0x2D):       # A register is saved, or the return address is signed, or a formula says where.
                return False
            if rule == 0x0C:
                frame = one.leb(), one.leb()
            elif rule == 0x0D:
                frame = one.leb(), frame and frame[1]
            elif rule == 0x0E:
                frame = frame and frame[0], one.leb()
            elif rule in (0x06, 0x07, 0x08):
                one.leb()
            elif rule not in (0, 0x0A, 0x0B) and rule >> 6 != 3:
                raise ValueError(f"a rule of the unwind table that is not known: {rule:#x}")
    return frame == (31, 0)


def pieces(data, start, stop):
    """[(first address, end, whether a function can begin there)] for the entries of the unwind table that have a byte from `start` up to `stop`. None if the file names no such table.
    A part that the compiler moved away has an entry of its own, too. If it begins with a frame, the entry shows that no function begins there."""
    try:
        if _start(data)[1] is None:
            return None
        rules = {}
        return [(first, end, _fresh(rules[first])) for first, end, _ in _entries(data, start, stop, rules) if first < end and start < end]
    except (struct.error, IndexError, OverflowError) as problem:
        raise ValueError(str(problem)) from None


def _goes_on(data, start, table, call):
    """(where it goes on if the call at address `call` throws, whether that catches), or None. `start`: where this piece of code begins.
    This looks as the program's own unwinder does: entry by entry, up to the first that holds the call or lies behind it. What stands behind
    that entry may be something else: clang lets the tables of a function in two pieces overlap."""
    loads, _ = _start(data)
    one = Bytes(loads, data, table)
    how = one.number("B")
    base = start if how == 0xFF else one.pointer(how)
    if one.number("B") != 0xFF:
        one.leb()
    form, size = one.number("B"), one.leb()
    if form & 0xF0:
        raise ValueError(f"a table of calls of the form {form:#x}")
    end = one.at + size
    while one.at < end:
        first, length, to, action = one.pointer(form), one.pointer(form), one.pointer(form), one.leb()
        if call < start + first:
            return None
        if call >= start + first + length:
            continue
        if not to:
            return None
        at, seen, catches = end + action - 1, set(), False
        while action and at not in seen:            # A chain: a number above 0 is a `catch`, 0 a cleanup, below 0 a list of what may be thrown.
            seen.add(at)
            link = Bytes(loads, data, at)
            catches |= link.leb(True) != 0
            here = link.at
            step = link.leb(True)
            if not step:
                break
            at = here + step
        if (base + to) % 4 or not any(code and at <= base + to < at + room for at, room, _, code in loads):
            raise ValueError(f"the entry for the call at {call:#x} leads to {base + to:#x}, where no instruction can stand")
        return base + to, catches
    return None


def places(data, start, words):
    """(the places where the code `words` from address `start` on goes on after an exception, {instruction of a call: why its entry can't be read}).
    ValueError if the tables can't be read at all."""
    try:
        found, unread, entries = {}, {}, [e for e in _entries(data, start, start + 4 * len(words)) if e[2] and start < e[1]]
    except (struct.error, IndexError, OverflowError) as problem:
        raise ValueError(str(problem)) from None
    for i, word in enumerate(words):
        at = start + 4 * i
        if word >> 26 != 0b100101 and word & 0xFEFFF800 != 0xD63F0800 and word & 0xFFFFFC1F != 0xD63F0000:          # BL, BLR and BLR that checks a signature.
            continue
        for first, end, table in entries:
            if first <= at < end:
                try:
                    if place := _goes_on(data, first, table, at):
                        found.setdefault(place, []).append(i)
                except (ValueError, struct.error, IndexError, OverflowError) as problem:
                    unread[i] = str(problem)
    return [Place(at, tuple(calls), catches) for (at, catches), calls in sorted(found.items())], unread


def never_lines(names):
    """What the reader hears about functions given with --never that throw, by their names."""
    return [f"By its name {name}, given with --never, throws a C++ exception. The statement covers no run that comes to a call of it. {GOES_ON}" for name in names]


def lines(data, codes, named=lambda at: None, ends=frozenset()):
    """What the reader hears. `codes`: {function: (address, words)}. `named`: from the address of a call to the name of the called function, or None. `ends`: addresses of calls at which the statement ends."""
    out = []
    for fn, (start, words) in codes.items():
        who = lambda i: f"{i} ({name})" if (name := named(start + 4 * i)) else str(i)
        try:
            found, unread = places(data, start, words)
        except ValueError as problem:
            out.append(f"NOT LOOKED AT: whether {fn} goes on somewhere after a C++ exception. The side tables of the file (.eh_frame, .gcc_except_table) can't be read: {problem}. If a function called by {fn} can throw, look there.")
            continue
        for place in found:
            what = "C++ `catch` block" if place.catches else "cleanup"
            for last in (False, True):
                if not (calls := [i for i in place.calls if (start + 4 * i in ends) == last]):
                    continue
                many = "s" * (len(calls) > 1)
                head = f"ATTENTION: {fn} has a {what} at {place.at:#x}, for its call{many} at instruction{many} {', '.join(map(who, calls))}. "
                if last:
                    out.append(head + f"The statement ends at {'these calls' if many else 'this call'}. THIS RESULT SAYS NOTHING ABOUT WHAT HAPPENS AT {place.at:#x}.")
                    continue
                out.append(head + (f"If such a call throws a C++ exception, {fn} goes on there" if place.catches else
                                   f"If such a call is left by an exception, or the thread is cancelled there, {fn} goes on at this place, and then the exception or the cancellation goes on to its caller")
                           + ". THIS RESULT SAYS NOTHING ABOUT THAT: it covers only calls that come back. If that can happen, say so in your answer.")
        out += [f"NOT LOOKED AT: where {fn} goes on if its call at instruction {who(i)} throws a C++ exception: {why}." for i, why in unread.items()]
    return out
