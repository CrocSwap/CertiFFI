# SPDX-License-Identifier: Apache-2.0
"""Where does the address come from when a function calls or jumps through a register (`BLR`, `BR`)?

`paths` prints one line for each such place, with what the joint claim can say of it today. This only reads the instructions, along every way through the function, and proves nothing:
judge.lean compares what the header says. Where two ways bring different addresses, both are named. What isn't followed is called unknown, never guessed.

A value is (root, offset). The roots: ("arg", n) what the caller put into x0 to x7; ("at",) an address of this file; ("stack",) counted from the stack pointer at the start;
("load", value, i, late) the 8 bytes at that value, loaded by instruction i, `late` if a call or a write to memory can come before; ("result", i) the answer of the call at i; ("index", value) moved by a register; ("unknown",).

A place on the stack is followed until another function may write there: once an address of the stack has left the function, every call, and every write to an address that isn't on the stack, makes all
places from there on unknown. An address counts as gone when it is handed to a call, stored anywhere, or used in a way that isn't followed."""
from . import code_address, outer, stack_guard
from .vectors import entry_of, is_store, is_vector, memory

UNKNOWN = (("unknown",), 0)
MANY, DEEP = 4, 5          # More addresses for one register, or more loads one behind the other: unknown.
JUMP_SLOT, TLSDESC = 1026, 1031
LATE = "late"          # In a state: a call or a write to memory that isn't the stack can come before.
GONE = "gone"          # In a state: the lowest address of the stack, counted from the start, that may have left the function.
NONE, ALL = float("inf"), float("-inf")
LANDS = "lands"        # What `source` says of an address in this file: the claim has a form only for compared code.


def signed(value, bits):
    return value - (value >> bits - 1 << bits)


def depth(value):
    return 1 + depth(value[0][1]) if value[0][0] in ("load", "index") else 0


def few(values):
    values = frozenset(values)
    # One unknown value makes all unknown. So a set only grows, up to MANY, or is unknown for good: `flow` comes to an end.
    return values if 0 < len(values) <= MANY and UNKNOWN not in values and all(depth(v) <= DEEP for v in values) else frozenset([UNKNOWN])


def lowest(values):
    """The lowest address of the stack among these values. One that was moved by a register can be any."""
    low = NONE
    for root, off in values:
        if root == ("stack",):
            low = min(low, off)
        while root[0] == "index":
            root = root[1][0]
            if root == ("stack",):
                low = ALL
    return low


def below(slots, low):
    """The places that lie wholly below `low`."""
    return {at: v for at, v in slots.items() if at + 8 <= low}


def moved(values, by):
    return few((root, off + by) for root, off in values)


def by_register(values):
    return few(v if v[0][0] in ("index", "unknown") else (("index", v), 0) for v in values)


def start():
    regs = {r: frozenset([(("arg", r), 0) if r < 8 else UNKNOWN]) for r in range(31)}
    return regs | {31: frozenset([(("stack",), 0)]), LATE: False, GONE: NONE, "slots": {}}


def joined(a, b):
    slots = {at: few(a["slots"][at] | b["slots"][at]) for at in a["slots"].keys() & b["slots"].keys()}
    regs = {r: few(a[r] | b[r]) for r in range(32)}
    # An address of the stack that becomes unknown here can be used unseen from now on.
    lost = any(UNKNOWN in regs[r] and lowest(a[r] | b[r]) != NONE for r in range(32))
    return regs | {LATE: a[LATE] or b[LATE], GONE: ALL if lost else min(a[GONE], b[GONE]), "slots": slots}


def on_stack(values):
    """The offsets if each value lies on the stack, else None."""
    return [off for root, off in values] if all(root == ("stack",) for root, _ in values) else None


def after(i, row, word, pc, state):
    """The state behind instruction i."""
    out = dict(state)
    value = lambda r: state[r]
    if row.tag in ("bl", "blr"):
        for r in (*range(19), 30):
            out[r] = frozenset([UNKNOWN])
        out[0], out[LATE] = frozenset([(("result", i), 0)]), True
        out[GONE] = min([state[GONE], *(lowest(state[r]) for r in range(9))])
        out["slots"] = below(state["slots"], out[GONE])
        return out
    if mem := memory(row):
        base, size, lanes, offset, back = mem
        where = by_register(value(base)) if offset is None else moved(value(base), offset)
        place = on_stack(where)
        if is_store(row):
            if place is None:
                out[LATE] = True
                out["slots"] = below(state["slots"], ALL if lowest(where) != NONE else state[GONE])
            else:
                long = size * len(lanes)
                out["slots"] = {at: v for at, v in state["slots"].items() if not any(at < off + long and off < at + 8 for off in place)}
                if len(place) == 1 and size == 8 and any(r != 31 for r in lanes):
                    out["slots"] |= {place[0] + 8 * k: value(r) for k, r in enumerate(lanes) if r != 31}
            out[GONE] = min([state[GONE], *(lowest(value(r)) for r in lanes if r != 31)])
        else:
            for k, r in enumerate(lanes):
                if r == 31:
                    continue
                if size != 8:
                    out[r] = frozenset([UNKNOWN])
                elif place and len(place) == 1 and place[0] + 8 * k in state["slots"]:
                    out[r] = state["slots"][place[0] + 8 * k]
                else:
                    out[r] = few((("load", (root, off + 8 * k), i, state[LATE]), 0) for root, off in where)
        if back is not None:
            out[base] = moved(value(base), back)
    else:
        try:
            entry = entry_of(row)
            changed, used = (entry.writes(row, None), entry.reads(row, None)) if entry else (frozenset(), frozenset())
        except (AttributeError, IndexError, TypeError):
            changed = used = frozenset(range(32))
        for r in changed:
            out[r] = frozenset([UNKNOWN])
    d, n, m = word & 31, word >> 5 & 31, word >> 16 & 31
    if word & 0x1F000000 == 0x10000000:          # ADR, ADRP
        far = signed((word >> 5 & (1 << 19) - 1) << 2 | word >> 29 & 3, 21)
        at = pc + 4 * i
        if d != 31:
            out[d] = frozenset([(("at",), (at & ~4095) + (far << 12) if word >> 31 else at + far)])
    elif word & 0xBF800000 == 0x91000000:         # ADD and SUB with a number, 64 bits
        by = (word >> 10 & 4095) << 12 * (word >> 22 & 1)
        out[d] = moved(value(n), -by if word >> 30 & 1 else by)
    elif word & 0xFFE0FFE0 == 0xAA0003E0 and d != 31 and m != 31:          # MOV between registers
        out[d] = value(m)
    elif word & 0xBF000000 == 0x8B000000 and d != 31 or word & 0xBFE00000 == 0x8B200000:         # ADD and SUB with a register
        # Which of the two is the pointer? The one that is known to lead somewhere.
        known = [r for r in ((n, m) if m != 31 else (n,)) if (n != 31 or word & 0xBFE00000 == 0x8B200000 or r == m) and all(root[0] != "unknown" for root, _ in value(r))]
        out[d] = by_register(value(known[0])) if known else frozenset([UNKNOWN])
    elif word & 0xFFE00C00 == 0x9A800000 and d != 31:          # CSEL
        out[d] = few(value(n) | value(m)) if 31 not in (n, m) else frozenset([UNKNOWN])
    if not mem and (is_vector(row) or any(UNKNOWN in out[r] for r in changed)) and any(lowest(value(r)) != NONE for r in used):
        out[GONE] = ALL
    return out


def flow(rows, words, pc, lands=None):
    """{instruction: the state before it}, for each one that a way reaches. `lands`: {BR of a switch: where it goes}."""
    before, todo = {0: start()}, [0]
    while todo:
        i = todo.pop()
        state, row = after(i, rows[i], words[i], pc, before[i]), rows[i]
        for j in (i + 1,) if row.tag in ("bl", "blr") else (lands or {}).get(i, ()) if row.tag == "br" else () if row.tag == "ret" else row.targets:
            if 0 <= j < len(rows):
                new = state if j not in before else joined(before[j], state)
                if before.get(j) != new:
                    before[j] = new
                    todo.append(j)
    return before


def is_late(value):
    root = value[0]
    return root[0] == "load" and (root[3] or is_late(root[1]))


def place(value):
    """(words, the place as the header writes it) for what the caller's pointers lead to, or None."""
    root, off = value
    if root[0] == "arg":
        return (f"x{root[1]}", f"(.reg {root[1]})") if off == 0 else None
    if root[0] == "load" and off == 0:
        inner, by = root[1]
        if by >= 0 and by % 8 == 0 and (found := place((inner, 0))):
            return f"byte {by} of the struct behind {'' if inner[0] == 'arg' else 'the pointer at '}{found[0]}", f"(.stored {found[1]} {by})"
    return None


def from_file(file, at):
    """(what stands at this address of the file, whether the claim has a form for a function's address there). None: not known here. `file` is None for a program whose addresses the linker has fixed."""
    if file is None:
        return f"{at:#x} in this file", None
    hits = stack_guard._overlapping_relocs(file, at, 8)
    for begin, kind, number, _ in hits:
        if kind == TLSDESC:
            return "a place for the loader's own function that finds a variable of the thread", False
        if begin == at and kind in (stack_guard.GLOB_DAT, JUMP_SLOT) and number:
            return f"{at:#x} in the table of this file, where the loader writes the address of {stack_guard.symbol(file, number)}", False
    if stack_guard._stays(file, at):
        return f"{at:#x} in this file, which nobody can write after the start", None
    return f"the variable at {at:#x} of this file", None if at % 8 else True


def own_variable(file, at):
    """Does the loader write here the address of a variable that this file itself defines? The code may read such a variable (--variable), so a pointer in it may have a form."""
    for begin, kind, number, _ in stack_guard._overlapping_relocs(file, at, 8) if file is not None else ():
        if begin == at and kind == stack_guard.GLOB_DAT and number:
            what, _, here, *_ = outer.entry(file, number)
            return here and what != outer.FUNCTION
    return False


def from_table(file, pc, value):
    """What the header says for an address that is found from the table of the loader on: `.start` counts from the first instruction of the function. None: no such address, or not in a form that the claim has."""
    (root, off), ways = value, []
    while root[0] == "load":
        root, by = root[1]
        ways.append(by)
    if file is None or root[0] != "at" or off or len(ways) < 1 or any(by % 8 for by in ways) or ways[-1] <= pc:
        return None
    hits = [(kind, number) for begin, kind, number, _ in stack_guard._overlapping_relocs(file, ways[-1], 8) if begin == ways[-1]]
    if len(hits) != 1 or hits[0][0] != stack_guard.GLOB_DAT or not hits[0][1]:
        return None
    what, _, here, *_ = outer.entry(file, hits[0][1])
    # Of a function, and of a variable that this file has itself, the statement knows only the number in the table.
    if (len(ways) == 1) != (what == outer.FUNCTION) or here and len(ways) > 1:
        return None
    place = f"(.start {ways[-1] - pc})"
    for by in (0, *reversed(ways[:-1])):
        if by < 0:
            return None
        place = f"(.stored {place} {by})"
    name = stack_guard.symbol(file, hits[0][1])
    return f"`entry := .behind {place}`, with --outer {name}" + (", and the variable and each struct on the way in `blocks`" if len(ways) > 1 else "")


def from_own(file, pc, value):
    """The same for an address in a struct to which a variable of this file itself points. None: no such address, or not in a form that the claim has."""
    (root, off), ways = value, []
    while root[0] == "load":
        root, by = root[1]
        ways.append(by)
    if file is None or root[0] != "at" or off or len(ways) < 2 or any(by % 8 for by in ways) or any(by < 0 for by in ways[:-1]) or ways[-1] <= pc or from_file(file, ways[-1])[1] is not True:
        return None
    place = f"(.start {ways[-1] - pc})"
    for by in (0, *reversed(ways[:-1])):
        place = f"(.stored {place} {by})"
    return f"`entry := .behind {place}`, with the variable given by --variable and named in `blocks`, not in `vars`, by `.start {ways[-1] - pc}`, and each struct on the way in `blocks`, if the variable has 8 bytes and your function doesn't change it"


def source(value, file, names, pc=0):
    """(where the address comes from, what the header says for it, "" without a form, LANDS for an address in this file, None if this isn't known here). `names`: {call: the called function}."""
    if found := place(value):
        return ("the caller's " + found[0] if value[0][0] == "arg" else found[0]), f"`entry := .behind {found[1]}`"
    root, off = value
    answer = lambda i: f"the answer of the call at {i}" + (f" ({names[i]})" if i in names else "")
    if root[0] == "at":
        whose = file and code_address.whose(file, off)
        return f"the address {off:#x} of this file itself" + (f", {whose}" if isinstance(whose, str) else ""), LANDS
    if root[0] == "result":
        return answer(root[1]), ""
    chain, steps, odd = root, 0, False
    while chain[0] == "load":
        chain, by = chain[1]
        steps, odd = steps + 1, odd or by % 8 != 0
    if chain[0] == "index" or root[0] == "index":
        return "an array or a table, by an index that is computed", ""
    if chain[0] == "at":
        what, form = from_file(file, by)
        if taken := from_table(file, pc, value):
            return (what if steps == 1 else f"memory behind {what}"), taken
        if own := from_own(file, pc, value):
            return f"memory behind {what}", own
        if steps == 1 and off == 0:
            return what, f"`entry := .behindVar {by:#x}`, with the variable given by --variable, if your function doesn't change it" if form else "" if form is False else None
        return f"memory behind {what}", None if steps == 2 and not odd and own_variable(file, by) else ""
    if chain[0] == "result":
        return f"memory behind {answer(chain[1])}", ""
    if chain[0] == "stack":
        return "an argument that the caller left on the stack" if steps == 1 and by >= 0 else "memory of its own stack that another function has filled, or that was not followed", None
    if chain[0] == "arg" and odd:
        return f"memory behind the caller's x{chain[1]}, at an offset that is no multiple of 8", ""
    return "a source that was not followed", None


def lines(rows, words, pc, file, names, switches=()):
    """What `paths` prints. `switches`: {BR: the places where it goes} for those that are no call."""
    before, out = flow(rows, words, pc, dict(switches)), []
    for i, row in enumerate(rows):
        if row.tag not in ("br", "blr") or i in dict(switches) or i not in before:
            continue
        register = words[i] >> 5 & 31
        found = sorted({source(v, file, names, pc) for v in before[i][register]}, key=str)
        taken = len(found) == 1 and found[0][1] != LANDS and found[0][1]
        late = any(map(is_late, before[i][register]))
        out.append(f"ADDRESS IN A REGISTER: instruction {i} {'jumps' if row.tag == 'br' else 'calls'} through x{register}. The address comes from " + ", or from ".join(what for what, _ in found) + ". "
                   + (f"For this place the joint claim has a form: {taken}, see docs/by-hand/joint-claim.md. `check` decides." if taken else
                      "The joint claim wants one source for each such place." if len(found) > 1 else "The joint claim has no form for that yet." if found[0][1] == "" else
                      "If the code there is compared (--callee), name it in `lands`; for a function that is only assumed the joint claim has no form for an address that the code computes itself." if found[0][1] == LANDS else
                      "Whether the joint claim has a form for that, this script doesn't know.")
                   + (" If this is a `switch`, give its table with --constant." if row.tag == "br" and any("by an index" in what for what, _ in found) else "")
                   + (" It counts as it stands when your function is called. Another call or a write can come before this one is loaded, so the proof must show that it is still the same, and the description of an assumed function must say that it doesn't change it." if taken and late else ""))
    return out
