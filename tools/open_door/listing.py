# SPDX-License-Identifier: Apache-2.0
"""Turn one function of a program file into Lean text and JSON, for a proof that our generator does not write.

    python3 -B -m tools.open_door.listing --elf PROGRAM --function NAME --out DIR

OpenDoor/NAME.lean in DIR holds the address and the instructions as Lean definitions. OpenDoor/NAME.json holds the same for programs,
the number of steps, and for each claim text of the library if it could fit: `why` not, or what you `must_check`.

This is a reading aid and proves nothing. The verdicts on the claim texts come from a plain reading of the
instructions: "possible" means that nothing here rules the text out, not that a proof exists or that the tool
accepts the function. "no" rests on the same reading: an address or a value counts as coming from an argument if it
is computed from it in any way. The result is not a pass.
"""
import argparse
from hashlib import sha256
from itertools import combinations
import json
from pathlib import Path
import re
import struct
import sys

from ..walk_gen.encodings import Row, decode, protection
from ..walk_gen.render import cases
from ..walk_gen.safety import linked, loader
from ..walk_gen.safety.compose import BY_HAND, ENCODINGS, SIGNING, Gap, step_at
from ..walk_gen.safety.loop_memory import OPEN_FRAME
from . import alignment, code_address, constants, jump_table, naming, outer, own_names, ranges, shifted, stack_guard, stubs, variables, vectors
from .vectors import entry_of, is_store, is_vector, memory, operand

SCHEMA = 2
CLAIM = "CertiFFI.Card.Entry.CallSafety.Claim"
KEYWORDS = frozenset("abbrev at axiom by class def deriving do else end example export extends for from fun have if "
                     "import in inductive infix instance lemma let macro match mutual namespace notation open "
                     "opaque postfix prefix private protected public section set_option show structure syntax "
                     "termination_by then theorem universe variable where with".split())


def constant_ranges(data, asked, codes):
    """Parse --constant specs and validate them against the program file via constants.read."""
    if not asked:
        return []
    file, wanted = constants.opened(data), []
    for text in asked:
        form = re.fullmatch(r"([A-Za-z_][A-Za-z0-9_.$]*)(?:=(0x[0-9a-fA-F]+|\d+):(\d+))?", text, re.A)
        if not form:
            raise ValueError(f"--constant {text}: write NAME, or NAME=ADDRESS:BYTES, for example price=0x10000780:8")
        cname, at, size = form.groups()
        wanted.append((cname, *((int(at, 0), int(size)) if at else constants.symbol(file, cname))))
    return constants.read(data, wanted, codes)


def ranges_of(data, asked, places, codes):
    """(start, size) of the constants and of the variables that the caller names."""
    given = [(c.at, len(c.raw)) for c in constant_ranges(data, asked, codes)] if asked else []
    found = [(v.at, v.size) for v in variables.read(data, [variables.asked(text) for text in places], codes)] if places else []
    for s, n in given:
        for t, m in found:
            if s < t + m and t < s + n:
                raise ValueError(f"the constant at {s:#x} and the variable at {t:#x} overlap")
    return given + found


def tables(data):
    """Sections and segments of a program with fixed addresses. If it uses shared libraries, every place that the loader writes is read first, and none may be code."""
    if constants.with_loader(data):
        constants.Fixed(data)
    return linked._tables(data, loader_read=constants.with_loader(data))


def in_memory(data, sections, segments, name, at, stub):
    """Refuse unless Linux maps at `at` what the file has there: the linker's stub, or else all of the function `name`. A later segment replaces every page that it touches, also
    outside of its own addresses. The function that is compared has this test when it is read; one that is only assumed, and a stub, have it here alone."""
    if stub:
        base, = [place - start for start, _, end, place, _ in segments if start <= at and at + 16 <= end]
        count = 5 if data[base + at:base + at + 4] == struct.pack("<I", 0xD503245F) else 4             # BTI C stands before the four if the program is built for BTI.
        words, name = struct.unpack_from(f"<{count}I", data, base + at), f"the linker's stub of {name}"
    else:
        words = linked._words(data, name, linked._symbols(data, sections, {name})[name], segments)
    loader.check(data, name, at, words)


def read(path, name, asked=(), never=(), places=(), selected=(), exits=(), skipped=None, taken=None, outer=None, outside=None, own=None):
    """The digest of the file, the address of the function, its words, and the names at other addresses. `never`, `exits`: see shifted.alone. `places`: variables, by name. `selected`: the called functions that the caller names.
    `skipped`: optional set. It gets the calls to which no way leads, see shifted.File.skipped. `taken`: optional dict, see stack_guard.address_alone.
    `outer`: the names given with --outer. None: the command doesn't know the option, and every load of such an address is refused. `outside`: optional dict, gets {place: name}."""
    linked._ident(name)
    data = Path(path).read_bytes()
    if shifted.movable(data):      # Linux chooses the address. The number here is the one in the file.
        file, at, words = shifted.raw_function(data, name)
        given = ranges_of(data, asked, places, [(name, at, len(words))])
        file.assumed = tuple(n for n in selected if naming.by_address(n))
        selected = [n for n in selected if not naming.by_address(n)]
        calls = [n for n in selected if n != name] if any(isinstance(n, naming.Span) for n in selected) else None      # A range has no name in the file, so the reader has to be told of it.
        file.signed = file.late = file.anyone = True            # A listing judges nothing.
        file.taken = {} if taken is None else taken
        file.own = {} if own is None else own
        file.numbers = True
        file.outer, file.outside_names = None if outer is None else {} if outside is None else outside, outer or ()
        at, words = file.function(name, calls, given, None, never, {}, True, exits)          # `calls` or not, a call through a register may stand there.
        if skipped is not None:
            skipped |= file.skipped
        return sha256(data).hexdigest(), at, words, file.entries() | stubs.names(file, at, words) | stack_guard.names(file, at, words)
    sections, segments = tables(data)
    names = {}
    try:
        found = ranges.symbols(linked, data, sections, {name}, names)
    except ValueError:
        if not isinstance(name, naming.Named):
            raise
        naming.choose(data, name)                       # It says why, if our own reader finds no such function either.
        raise naming.Differ(name) from None
    if name in found and not found[name][1]:
        raise ValueError(naming.no_length(name))
    if isinstance(name, naming.Named):
        naming.agree(data, name, *((found[name][0], found[name][1] // 4) if name in found else (None, 0)))
    if name not in found:
        raise ValueError(f"the program file has no function {name}")
    words = linked._words(data, name, found[name], segments)
    naming.agree(data, name, found[name][0], len(words))
    loader.check(data, name, found[name][0], words)
    constants.code(data, name, found[name][0], words)
    if constants.with_loader(data):
        names = stubs.names(constants.Fixed(data), found[name][0], words) | names
    if asked:
        constant_ranges(data, asked, [(name, found[name][0], len(words))])
    return sha256(data).hexdigest(), found[name][0], words, names


LEGEND = """Reading aid, not a pass. Nothing here is proved.
For each claim text of the library: could this function have it?
  possible     The instructions do not rule it out. Nobody has shown that it holds.
  possible if  The same, and you must check what follows.
  weaker       Possible, but another claim text says at least as much about this function.
  no           This reading rules it out, for the reason given. The reading is rough and can be wrong.
Instructions are counted from 0.
"""


def printed(name):
    """The name of a function in the program file as the messages show it. Only a plain name stays as it is. Any other could put words
    or a line into a message, so it is shown in quotes, without spaces: then ` or ` between two names is always ours."""
    return name if re.fullmatch(r"[A-Za-z0-9_.$@]+", name) else repr(name).replace(" ", r"\x20")


def extra(i, word):
    """Additional forms for proofs by hand. BRK ends a way and has no step."""
    if word & 0xffe0001f == 0xd4200000:
        return Row(word, "brk", (word >> 5 & 0xffff,), "trap", ())
    return vectors.decode(i, word)


def rows_of(name, words):
    """The decoded instructions, None for a word that the library cannot name, and what is missing."""
    rows, gaps = [], []
    for i, word in enumerate(words):
        try:
            if word & 0xffffffe0 == 0xd53bd040:         # mrs xN, tpidr_el0: a step by hand, see more_forms.py
                raise ValueError
            row = decode(name, i, word, ENCODINGS, allow_dit_sys=True)
            memory(row)
        except ValueError:
            if (row := extra(i, word)) is not None:
                if row.tag == "brk":
                    gaps.append((i, "step", f"BRK #{row.fields[0]} raises a breakpoint exception. No way through it can be proved"))
                rows.append(row)
                continue
            known = protection(word)
            gaps.append((i, "listing", f"this is {known}" if known else
                         "the library has no name for this instruction, so it cannot be written as a listing"))
            rows.append(None)
            continue
        rows.append(row)
        entry = entry_of(row)
        if row.tag in ("br", "blr"):
            gaps.append((i, "step", "this jump or call goes to an address in a register, and nothing here shows which addresses are possible"))
        elif row.tag in BY_HAND:
            gaps.append((i, "step", f"this is {protection(word)}"))
        elif entry is None:
            gaps.append((i, "step", "the library has no theorem yet that a proof can use for this instruction"))
        elif entry.mode == "system":
            gaps.append((i, "step", "no claim text here allows a system instruction (a processor setting or a barrier)"))
        elif row.tag == "ret" and row.fields != (30,):
            gaps.append((i, "step", "the function returns through another register than x30"))
        elif row.flow in ("next", "branch"):
            try:
                step_at(i, row, frame=OPEN_FRAME)                    # The same question that `paths` asks.
            except Gap:
                gaps.append((i, "paths", "`paths` does not write the step proof for this instruction with these operands. "
                                         "The library may still have a theorem for it"))
    return rows, gaps


class Facts:
    """What a plain reading of the decoded instructions shows. Every path of the control flow counts, also one
    that no input takes."""

    def __init__(self, rows, lands=None, every_call=False):
        """`lands`: {`br` of a `switch`: the instructions to which it jumps}, see `switches`. Without it the code behind such a jump counts as not reached.
        `every_call`: if there is a jump through a register, name also the calls in code that no way reaches here. It may have been left unread, or its table may be given too short."""
        self.rows, n = rows, len(rows)
        self.next, self.calls, self.tails, self.outside = {}, [], [], []
        reached, todo = set(), [0]
        while todo:
            i = todo.pop()
            if i in reached:
                continue
            if i >= n:
                self.outside.append(i)
                continue
            reached.add(i)
            row = rows[i]
            if row.tag == "bl":
                self.calls.append((i, row.targets[0]))
                targets = (i + 1,)
            elif row.tag == "blr":
                targets = (i + 1,)
            elif i in (lands or {}):
                targets = tuple(dict.fromkeys(lands[i]))
            else:
                targets = tuple(j for j in dict.fromkeys(row.targets) if 0 <= j < n) + (n,) * self.past(i)
                self.tails += self.leaving(i)
            self.next[i] = targets
            todo += targets
        self.reached = sorted(reached)
        self.ends = [i for i in self.reached if rows[i].tag == "ret"] + [i for i, _ in self.tails]
        self.steps()
        self.origins()
        if every_call and any(rows[i].tag == "br" for i in self.reached):
            for i in sorted(set(range(n)) - set(self.reached)):
                if rows[i].tag == "bl":
                    self.calls.append((i, rows[i].targets[0]))
                elif rows[i].tag != "blr":
                    self.tails += self.leaving(i)

    def past(self, i):
        """Does instruction i go on to the address behind the function? The last one does, unless it is a plain jump or a return."""
        return i + 1 == len(self.rows) and self.rows[i].tag not in ("jump", "br", "ret", "brk")

    def leaving(self, i):
        """The branches of instruction i that lead out of the function. The next address is the last target. A branch that is taken can go to the same address: that is a way out like any other."""
        targets = self.rows[i].targets
        return [(i, j) for j in (targets[:-1] if self.past(i) else targets) if not 0 <= j < len(self.rows)]

    def steps(self):
        """Instructions on the shortest and the longest path. No longest path if there is a loop."""
        self.loop, order, state = None, [], {}
        stack = [(0, iter(self.next[0]))]
        state[0] = 1
        while stack:
            i, rest = stack[-1]
            j = next(rest, None)
            if j is None:
                state[i] = 2
                order.append(i)
                stack.pop()
            elif j not in self.next:
                continue
            elif state.get(j) == 1:
                self.loop = self.loop or (i, j)
            elif j not in state:
                state[j] = 1
                stack.append((j, iter(self.next[j])))
        ends, inf = set(self.ends), float("inf")
        low = {i: 1 if i in ends else inf for i in self.reached}
        for _ in self.reached:
            before = dict(low)
            for i in order:
                low[i] = min([low[i]] + [1 + low[j] for j in self.next[i] if j in low])
            if low == before:
                break
        self.shortest = None if low[0] == inf else low[0]
        self.longest = None
        if self.loop is None and self.shortest:
            high = {}
            for i in order:
                high[i] = max([1 if i in ends else -inf] + [1 + high[j] for j in self.next[i] if j in high])
            self.longest = high[0]

    def origins(self):
        """For each register at each instruction: from which start values it may be computed."""
        start = {r: frozenset([f"x{r}"]) for r in range(31)} | {31: frozenset(["sp"])}
        before, todo = {0: start}, [0]
        while todo:
            i = todo.pop()
            after = self.effect(i, before[i])
            for j in self.next[i]:
                if j not in self.next:
                    continue
                old = before.get(j)
                new = after if old is None else {r: old[r] | after[r] for r in after}
                if new != old:
                    before[j] = new
                    todo.append(j)
        self.before = before
        self.accesses, written = [], {}
        for i in self.reached:
            row, regs = self.rows[i], before[i]
            if mem := memory(row):
                base, size, lanes, offset, _ = mem
                source = regs[base]
                if offset is None and row.fields[-5] != 31:
                    source = source | regs[row.fields[-5]]
                store = is_store(row)
                value = frozenset().union(*(regs[r] for r in lanes if r != 31)) if store else frozenset()
                self.accesses.append(dict(index=i, store=store, size=size, lanes=len(lanes), offset=offset,
                                          base=base, source=source, value=value))
            for r in self.writes(row):
                written.setdefault(r, i)
        self.written = written
        self.result = frozenset().union(*(self.effect(i, before[i])[0] for i in self.ends)) if self.ends else frozenset()

    @staticmethod
    def writes(row):
        entry = entry_of(row)
        if row.tag in ("bl", "blr"):
            return frozenset(range(19)) | {30}              # x18 too: Linux does not reserve it.
        if entry is None:
            mem = memory(row)
            if mem is None:
                return frozenset()
            regs = set() if is_store(row) else set(mem[2]) - {31}
            return frozenset(regs | ({mem[0]} if mem[4] is not None else set()))
        return entry.writes(row, memory(row))

    def effect(self, i, regs):
        row, out = self.rows[i], dict(regs)
        mem, entry = memory(row), entry_of(row)
        if row.tag in ("bl", "blr"):
            source = frozenset(["call"])
        elif row.tag in ("adr", "adrp"):
            source = frozenset(["program"])
        elif mem:
            source = frozenset(["stack" if "sp" in regs[mem[0]] else "memory"])
        elif entry:
            source = frozenset().union(*(regs[r] for r in entry.reads(row, mem)))
        else:
            source = frozenset(["unknown"])
        for r in self.writes(row):
            out[r] = regs[mem[0]] if mem and mem[4] is not None and r == mem[0] else source
        return out


def arguments(source):
    return {x for x in source if x[0] == "x"}


def at(accesses, one="", more=""):
    """The instructions of these accesses, with the verb for one or for more of them. Without any, the text is not used."""
    some = [str(a["index"]) for a in accesses[:3]] + ["others"] * (len(accesses) > 3)
    if len(some) < 2:
        return f"instruction {''.join(some)} {one}".rstrip()
    return f"instructions {', '.join(some[:-1])} and {some[-1]} {more}".rstrip()


VECTOR_NEEDS = ["the program may run vector instructions, as ordinary Linux programs may, but most kernel code may not",
                "the function does not return double, float, a vector or a struct made of these: the claim says nothing about v0",
                "as a rule, a caller of the function needs this claim text, too"]


def forms(f):
    """For each claim text: does it fit (possible, weaker, no), why, and what the reader must check if it is possible.
    `must_check` holds conditions. Nothing here tests them."""
    data = f.accesses
    stack = [a for a in data if "sp" in a["source"]]
    other = [a for a in data if "sp" not in a["source"]]
    loads, stores = [a for a in other if not a["store"]], [a for a in other if a["store"]]
    calls = [i for i, _ in f.calls + f.tails]
    # `table[x]` has an argument in its address, too, but starts in the program file. An index can come from memory or from a call.
    lost = [a for a in other if not arguments(a["source"]) or a["source"] & {"program", "unknown"}]
    which = "It" if len(lost) == 1 else "At least one"
    far = (lost, "this text needs addresses that come from arguments, but " +
           at(lost, "uses another one", "use other ones") +
           (f". {which} starts from a place in the program file" if any("program" in a["source"] for a in lost)
            else f". {which} was itself loaded from memory" if any("memory" in a["source"] for a in lost) else ""))
    def only_index(kind, what):
        some = [a for a in other if a not in lost and kind in a["source"]]
        return some, f"{what} is only the index, not the pointer: " + at(some, "uses it for its address", "use it for their addresses")

    index = only_index("memory", "the number that was loaded from memory")

    def apart(some, n=2):
        """`n` accesses with addresses from arguments, of which no two can have theirs from the same argument."""
        first = {frozenset(arguments(a["source"])): a for a in reversed(some)}
        first = [a for source, a in first.items() if source][::-1]
        return next((sorted(x, key=lambda a: a["index"]) for x in combinations(first, n)
                     if all(not arguments(a["source"]) & arguments(b["source"]) for a, b in combinations(x, 2))), None)

    pointers = set().union(*(arguments(a["source"]) for a in other)) if other else set()
    straight = not any(len(f.next[i]) > 1 for i in f.reached)
    out = []

    def form(name, no, *, needs=(), weaker=()):
        """`weaker`: tests with the reason why another text says at least as much. The first that holds counts."""
        weaker = [reason for test, reason in weaker if test]
        if any(x is far for x in no):
            needs = [*needs, index]
        no = [reason for test, reason in no if test]
        if no:
            out.append((name, "no", no, []))
        elif weaker:
            out.append((name, "weaker", weaker[:1], []))
        else:
            out.append((name, "possible", [], [condition for test, condition in needs if test]))

    returns = (not f.ends, "no path through the function returns")
    off = (f.outside, "a path runs past the end of the function")
    touches = (data, "this text says that the function touches no data, but " + at(data, "loads or stores", "load or store"))
    alone = (calls, f"this text cannot name a called function, and instruction {calls[0] if calls else 0} calls one")
    beside = (other, "this text allows only the stack frame, but " + at(other, "uses another address", "use other addresses"))
    signs = [i for i in f.reached if f.rows[i].tag in SIGNING]
    key = (signs, f"this text has no place for the conditions in docs/MATRIX.md, \"Branch protection\", and instruction {signs[0] if signs else 0} signs or checks the "
           "return address. State the conditions in a claim of your own")
    basic = [returns, off, key]
    extra = sorted(set(f.written) - {0, 31})
    form("Scalar", basic + [touches])
    form("Exact", basic + [touches, alone], needs=[
        (extra, "these registers end with their old values, because only the result may change: " +
         ", ".join(f"x{r}" for r in extra))])
    form("NumberLoop", basic + [touches, alone], weaker=[(
        f.loop is None, "there is no loop, and Scalar also gives the number of steps")])
    form("Frame", basic + [alone, beside], weaker=[(not data, "the function uses no stack, and Scalar says so")])
    form("Calls", basic + [(not calls, "this text is for functions that call another, and this one does not"), beside])

    framed = (stack, "this text allows no use of the stack, but " + at(stack, "uses it", "use it"))
    reading = basic + [(stores, "this text says that memory stays as it was, but " + at(stores, "stores", "store")), framed, alone, far]
    idle = (not other, "the function reads no data, and Scalar says so")
    # With `ends`, a second argument holds the address behind the last element. So two arguments can lead to one array.
    several = lambda some, n, what, how: (found := apart(some, n), found and
        f"this text has {what}, but instructions {' and '.join(str(a['index']) for a in found)} {how} through different arguments")
    one = several(loads, 2, "one pointer", "read")
    ends = several(loads, 3, "one pointer and at most one end address", "read")
    behind = lambda some: (apart(some), "one of the arguments that lead to the data holds the end address of the array")
    empty = (other and straight, "this text must also hold for an array without elements, but the function has no branch and "
             "always reads or stores")
    single = lambda better: (len(pointers) < 2, "all addresses come from one argument, and "
                             f"{better} says the same without a second array")
    value = lambda better: (not arguments(f.result), "this text says that x0 is the address of an element, but x0 is "
                            f"not computed from an argument. Take {better} if x0 is something else")
    place = (not f.result & pointers, "x0 holds the address of an element. It is computed only from arguments through "
             "which the function reads nothing, so one of these must hold the pointer or the end address of the array")
    count = (True, "another argument register holds, in all its bits, the number of elements or the end address")
    fixed = (f.shortest != f.longest, "every call takes the same number of steps, " +
             (f"although the paths have from {f.shortest} to {f.longest}" if f.longest else "so the loop has a fixed number of rounds"))
    form("Array", reading + [ends, empty], needs=[count, behind(loads)], weaker=[idle])
    form("ArrayLoop", reading + [one, empty], needs=[count], weaker=[
        idle, (f.loop is None, "there is no loop, and Array also gives the number of steps")])
    same = (True, "both arrays have the same number of elements")
    form("TwoArrays", reading + [empty], needs=[count, same], weaker=[idle, single("Array")])
    form("Search", reading + [ends, empty], needs=[count, behind(loads), place], weaker=[idle, value("Array")])
    form("SearchTwo", reading + [empty], needs=[count, same, place], weaker=[idle, value("TwoArrays"), single("Search")])
    form("Records", reading + [one, empty], needs=[count, (True, "the elements are records with named fields")], weaker=[idle])
    form("Tables", reading, needs=[fixed, (True, "each pointer leads to a fixed number of equal elements")], weaker=[idle])
    form("ReadsBlocks", reading, needs=[(True, "each pointer leads to one struct of fixed size, or may be 0")], weaker=[idle])

    writing = basic + [(not stores, "this text is for functions that store outside their stack, and this one does not"), framed, alone, far]
    target = several(stores, 2, "one destination", "store")
    targets = several(stores, 3, "one destination and at most one end address", "store")
    given = [a for a in stores if arguments(a["value"]) - pointers]
    words = [a for a in other if a["size"] < 4]
    narrow = (words, "the data can be described as words of 32 bits, although " + at(words, "loads or stores", "load or store") + " fewer bits")
    form("InPlace", writing + [target,
                               several(other, 2, "one pointer", "go")],
         needs=[fixed, narrow, (True, "the pointer leads to a fixed number of words of 32 bits"),
                (given, "the new contents depend on the old contents only. Nothing of another argument may be left in what "
                 + at(given, "stores", "store"))])
    sources = (loads, "all sources lie apart from the destination, or are the destination itself")
    form("Writes", writing + [targets, empty], needs=[count, behind(stores), sources])
    form("Updates", writing + [targets, empty], needs=[count, behind(stores), sources])
    form("Overlap", writing + [target, empty], needs=[count, narrow], weaker=[single("Updates")])
    # `Works` counts places from x0 to x7 (x8 for a result struct), from SP, and from pointers that such a place holds.
    fixed_place = [a for a in lost if a["source"] & {"program", "call", "unknown"}]
    reloaded = [a for a in data if a["source"] & {"stack"}]
    high = [a for a in other if {int(x[1:]) for x in arguments(a["source"])} - set(range(9))]
    followed = [a for a in other if "memory" in a["source"]]
    form("Memory.Works", [returns, key, (fixed_place, "this text needs addresses that come only from arguments or from pointers in memory, but " +
                                    at(fixed_place, "uses", "use") + " a place in the program file, the result of a call, or a value that the tool cannot trace"),
                          (high, "this text allows only x0 to x7 as pointers, and x8 for a struct that the function fills, but " + at(high, "uses another register", "use another register"))],
         # With vector registers none of these shorter claims fits.
         weaker=[(not other and not f.outside and not any(is_vector(f.rows[i]) for i in f.reached), f"the function touches no data of the caller, and {'Calls' if calls else 'Frame' if stack else 'Scalar'} says the same in a shorter way")],
         needs=[(True, "by hand only: it is in Works.lean, you prove Certified there"),
                (True, "all data lies in structs of fixed size, or in arrays whose length is fixed, is in a register or in a struct, is computed from such a number, is given by an end pointer, or ends at a stop value"),
                (followed, "a number from memory that leads to data is either an index, or a pointer that stands at a fixed offset in such a struct (place .stored): " + at(followed, "uses one", "use one")),
                (reloaded, "the function keeps an address on its stack and takes it from there again: check that it comes from an argument or from such a pointer: " +
                 at(reloaded, "uses it", "use it")),
                only_index("call", "the result of a call"),        # A pointer from memory is allowed here.
                (stores, "no written area overlaps another one, or the claim names the pair"),
                (any("x8" in a["source"] for a in other), "x8 points to a struct that the function only fills"),
                (calls, "each called function returns, and the claim names its code"),
                (f.outside, "a condition on the inputs shuts out the path that runs past the end, for example a call that never returns. "
                            "About these inputs the claim then says nothing")])
    found = [i for i in f.reached if is_vector(f.rows[i])]
    works = next(x for x in out if x[0] == "Memory.Works")
    if found:
        reason = f"this text says that all vector registers stay as they were, but instruction {found[0]} uses one"
        out = [(name, "no", [reason], []) for name, *_ in out]
        out.append(("Memory.WorksVector", works[1], works[2], [
            "by hand only: it is in WorksVector.lean, you prove WorksVector, or CertifiedVector there", *VECTOR_NEEDS, *works[3][1:]] if works[1] == "possible" else []))
    return [dict(form=f"{CLAIM}.{name}", fits=verdict, why=reasons, must_check=conditions) for name, verdict, reasons, conditions in out]


def lean_name(name):
    return f"«{name}»" if name in KEYWORDS else name


# Loads and stores that have a library rule without a condition on the address.
ANY_ADDRESS = ("ldrU", "ldrPost", "ldrhPost", "ldp", "ldur", "ldrhU", "ldurh", "ldrshU", "ldrswU", "ldursh", "ldursw",
               "ldrReg", "ldrhReg", "ldrshReg", "ldrswReg", "strU", "stur", "strhU", "sturh")


def any_address(rows, chosen):
    """The chosen loads and stores, after a check that the library has a rule for them without a condition on the address."""
    for i in chosen:
        if not 0 <= i < len(rows):
            raise ValueError(f"--any-address {i}: the function has instructions 0 to {len(rows) - 1}")
        if rows[i] is None or rows[i].tag not in ANY_ADDRESS:
            tag = "unknown" if rows[i] is None else rows[i].tag
            raise ValueError(f"--any-address {i}: instruction {i} ({tag}) is not a load or store that this is supported for: {', '.join(ANY_ADDRESS)}")
    return frozenset(chosen)


# A function with more instructions than this gets the theorems of its listing in pieces of PIECE instructions. Lean needs less memory then: 2.0 GB
# in place of 4.5 GB for 1037 instructions. The statements are the same. Shorter functions keep the text that finished proofs were written for.
IN_PIECES, PIECE = 256, 64


def in_pieces(words, aligned=None):
    """The theorems about each piece of a long listing, then the proof of `words`, the proof that all rows fit (`rowsOK`)
    and the proof about the alignments, which join them. `aligned`: what is asked about the alignment of instruction `i`, None for nothing."""
    theorems, all_words, all_rows, all_aligned = [], "", "", ""
    for i in reversed(range(0, len(words), PIECE)):
        some = words[i:i + PIECE]
        theorems.append(f"""private theorem words_{i} : (List.range' {i} {len(some)}).map listing.words = [{", ".join(f"{w:#010x}" for w in some)}] := by
  decide +kernel
private theorem rows_{i} : Layout.rowsIn listing width {i} {len(some)} = true := by decide +kernel""" + (f"""
private theorem aligned_{i} : (List.range' {i} {len(some)}).all (fun i => {aligned}) = true := by decide +kernel""" if aligned else ""))
        at = f"(s := {i}) (n := {PIECE}) (m := {len(words) - i - PIECE})"       # Without these numbers Lean starts to compute rows to find them.
        all_words = f"(Layout.wordsIn_add {at} words_{i} {all_words})" if all_words else f"words_{i}"
        all_rows = f"(Layout.rowsIn_add {at} rows_{i} {all_rows})" if all_rows else f"rows_{i}"
        all_aligned = f"(Layout.all_add {at} aligned_{i} {all_aligned})" if all_aligned else f"aligned_{i}"
    return "\n".join(reversed(theorems)), f"Layout.words_of_wordsIn (c := {len(words)}) rfl {all_words}", f"Layout.rowsOK_of_rowsIn (c := {len(words)}) rfl {all_rows}", f"Layout.all_of_pieces (c := {len(words)}) rfl {all_aligned}"


def alignments(rows, loose):
    """The alignment of each access, 1 where there is none and at the instructions `loose`. `check` asks for the same numbers."""
    return [vectors.width(row) if vectors.is_apart(row) else 1 if i in loose or (access := memory(row)) is None else 16 if row.tag == "stpPre" else access[1] for i, row in enumerate(rows)]


def lean(name, pc, words, rows, digest, loose=frozenset(), moved=False):
    """One Lean module: `listing`, `code` and what the kernel can check about them alone."""
    widths = alignments(rows, loose)
    if len(rows) > LONG:
        operations, chain = trees(rows, widths)
    else:
        operations = cases("ops", "Listing.Op", [operand(row) for row in rows]).rstrip()
        chain = "".join(f"if i = {i} then {w} else " for i, w in enumerate(widths) if w != 1)
    fits = f"if i ∈ {sorted(loose)} then width i == 1 else width i == Claim.align (ops i)" if loose else "width i == Claim.align (listing.op i)"
    pieces, all_words, all_rows, all_aligned = in_pieces(words, fits) if len(words) > IN_PIECES else ("", "by\n  decide +kernel", "by decide +kernel", "by decide +kernel")
    alignment = f"theorem aligned : code.aligned = true := {all_aligned}"
    if moved:
        alignment = f"""theorem aligned (base : BitVec 64) : (code base).aligned = true :=
  ({all_aligned} : ((List.range listing.count).all fun i => {fits}) = true)"""
    if loose:
        alignment = f"""/-- Nothing is said about the alignment of the loads and stores at the instructions {sorted(loose)}. Every other access has the
alignment of the library, so `code.aligned` does not hold. -/
theorem aligned_except : ((List.range listing.count).all fun i =>
    {fits}) = true := {all_aligned}"""
    if pieces:
        pieces = f"/-! {PIECE} instructions at a time: they are these words, and each row fits its word. -/\n{pieces}\n\n"
    def show(row):
        if isinstance(row, vectors.ScalarFpRow):
            return row.form + " " + ", ".join(vectors.registers(row))
        return operand(row)

    table = "\n".join(f"  {i:4} {pc + 4*i:#x}  {w:#010x}  {show(row)}" for i, (w, row) in enumerate(zip(words, rows)))
    return f"""/- Written by tools/open_door/listing.py. Do not edit.
Function {name} of the program file with sha256
{digest}.
Nothing in this file proves that the program file holds these words. Compare them with the file.

  word address  instruction
{table}
-/
module
public import CertiFFI.Card.Entry.CallSafety.{"CodePieces" if pieces else "LayoutPlan"}
public import CertiFFI.Card.Entry.CallSafety.{"Anywhere" if moved else "Claim"}

@[expose] public noncomputable section
namespace OpenDoor.{lean_name(name)}
open CertiFFI.Card.Entry CertiFFI.Card.Entry.CallSafety
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep
set_option autoImplicit false
set_option maxRecDepth 16000

{operations}

/-- The instructions, in the order of their addresses. -/
def listing : Listing.Text where
  entry := 0
  count := {len(rows)}
  words i := (ops i).encode
  op := ops
  flow i := (ops i).indices i

/-- The alignment of each access to data, in bytes. -/
def width ({"i" if chain else "_"} : Nat) : Nat := {chain}1

/-- What the claim texts call the code of the function.{" Linux moves the whole file by `base`." if moved else ""} -/
def code{" (base : BitVec 64)" if moved else ""} : Claim.Code := ⟨{"base + " if moved else ""}{pc:#x}, listing, width⟩

{pieces}/-- The instructions above are these words. -/
theorem words : (List.range listing.count).map listing.words = [{", ".join(f"{w:#010x}" for w in words)}] := {all_words}

{alignment}

{placed(pc, moved, all_rows)}

end OpenDoor.{lean_name(name)}
end
"""


LONG = 128  # instructions. In a longer function Lean finds entry i through a tree of tests, not by counting up to i


def tree(values, first=0):
    """The value for `i`, from values[i - first]. Equal neighbours share one answer."""
    if len(set(values)) == 1:
        return values[0]
    half = (len(values) + 1) // 2
    return f"if i < {first + half} then ({tree(values[:half], first)})\n  else ({tree(values[half:], first + half)})"


def trees(rows, widths):
    """The instructions and the alignments of a function with more than LONG instructions. Paths.lean has to say the same words: a proof hands the
    `Loaded` of the claim, which speaks of the listing, to the step proofs, and Lean accepts that only if both are the same by definition."""
    return ("def ops (i : Nat) : Listing.Op :=\n  " + tree([operand(row) for row in rows]), f"if i < {len(rows)} then {tree(list(map(str, widths)))} else ")


def placed(pc, moved, rows="by decide +kernel"):
    """The access plan of the listing, and that the loaded function fits it."""
    if not moved:
        return f"""/-- An access plan that fits this function alone. -/
def accessPlan := Layout.plan (fun _ => code.pc) (fun _ => width) [listing]

theorem loaded {{E : Env}} (h : ∀ i < listing.count, E.code (Layout.pc code.pc listing i) (listing.words i)) :
    Layout.Placed accessPlan E code.pc listing width :=
  Layout.placed (base := fun _ => code.pc) (width := fun _ => width)
    (ts := [listing]) (by decide +kernel) (by simp) h ({rows})"""
    return f"""/-- An access plan that fits this function alone. -/
def accessPlan (base : BitVec 64) := Layout.plan (fun _ => (code base).pc) (fun _ => width) [listing]

theorem loaded {{E : Env}} {{base : BitVec 64}} (page : base.toNat % 4096 = 0) (low : base.toNat < 2^54)
    (h : ∀ i < listing.count, E.code (Layout.pc (code base).pc listing i) (listing.words i)) :
    Layout.Placed (accessPlan base) E (code base).pc listing width :=
  Layout.placed_moved (address := {pc:#x}) (by decide +kernel) page low h ({rows})"""


def register(r):
    return "sp" if r == 31 else f"x{r}"


def effects(row):
    """The registers and flags that an instruction uses and changes, and its access to data. The registers of a
    call are those that a called function may change by the calling convention."""
    mem, entry = memory(row), entry_of(row)
    found = dict(reads=None if entry is None else [register(r) for r in sorted(entry.reads(row, mem))],
                 writes=[register(r) for r in sorted(Facts.writes(row))],
                 reads_flags=entry and entry.flags_in, writes_flags=entry and entry.flags_out, data=None)
    if mem:
        base, size, lanes, offset, back = mem
        found["data"] = dict(
            store=is_store(row), base=register(base), offset=offset,
            index=register(row.fields[-5]) if offset is None and row.fields[-5] != 31 else None,
            bytes=size * len(lanes), element=size // len(vectors.registers(row)) if is_vector(row) else size,
            registers=vectors.registers(row) if is_vector(row) else ["zero" if r == 31 else f"x{r}" for r in lanes], base_moves_by=back)
    return found


def joint_outer(args, selected, own=None):
    """{place: name} of the variables of --outer that the function loads. ValueError if one is missing, not given, or can't stand beside another."""
    data, found = Path(args.elf).read_bytes(), {}
    if not shifted.movable(data):
        if args.outer:
            raise ValueError("--outer is only for a file that Linux may load at any address. In this program the linker has fixed the addresses")
        return found
    read(args.elf, args.function, args.constant, args.never, args.variable, selected, args.exit, outer=args.outer, outside=found, own=own)
    outer.distances(found, shifted.raw_function(data, args.function)[1], args.outer)
    return found


def switches(data, name, pc, rows, asked):
    """{`br`: the instructions to which it jumps}, for each jump through a table that the user names with --constant and that `jump_table` can read.
    One that it can't read, or whose table doesn't fit, is left out here: `paths` says why."""
    jumps = [i for i, row in enumerate(rows) if row.tag == "br"]
    tables = [(c.name, c.at, c.raw) for c in constant_ranges(data, asked, [(name, pc, len(rows))])] if jumps and asked else []
    found = {}
    for i in jumps if tables else ():
        try:
            found[i] = jump_table.read(rows, pc, i, tables, Facts.writes).lands
        except (jump_table.Unread, ValueError):
            pass
    return found


def describe(path, name, loose=(), asked=(), never=(), places=(), selected=(), exits=(), outer=None):
    """The JSON report and the Lean text, or None if the function cannot be written as a listing."""
    digest, pc, words, names = read(path, name, asked, never, places, selected, exits, outer=outer)
    rows, gaps = rows_of(name, words)
    loose = any_address(rows, loose)
    for i, row in enumerate(rows):
        if row is not None and row.tag in ("ldur", "stur") and i not in loose:
            rn, size, _, off, _ = memory(row)
            if rn == 31 and off % size:
                gaps.append((i, "paths", f"SP must be 16-byte aligned. The offset {off} is no multiple of {size}. "
                             f"Give --any-address {i} to listing, paths and check for this access in normal memory"))
    report = dict(schema=SCHEMA, kind="reading aid, not a pass", file=dict(name=Path(path).name, sha256=digest),
                  function=name, address=pc, instructions=[], gaps=[dict(index=i, blocks=b, why=w) for i, b, w in gaps],
                  steps=None, loop=None, calls=[], accesses=[], forms=[], lean=None)
    if isinstance(name, naming.Span):
        report["kind"] += ". " + name.notice()
    for i, (word, row) in enumerate(zip(words, rows)):
        report["instructions"].append(dict(index=i, address=pc + 4*i, word=f"{word:#010x}") | (
            dict(op=None) if row is None else dict(op=row.tag, fields=list(row.fields), lean=operand(row),
                                                   next=list(row.targets)) | effects(row)))
    if None in rows:
        return report, None
    # In a file that Linux may load at any address, each call in the code needs an option, whether a way leads there or not (shifted.alone).
    data = Path(path).read_bytes()
    lands = switches(data, name, pc, rows, asked)
    f = Facts(rows, lands, shifted.movable(data))
    called = lambda sites: [dict(index=i, address=pc + 4*j, names=sorted(map(printed, names.get(pc + 4*j, ()))), tail=t) | ({} if i in f.next else dict(unreached=True)) for t, s in sites for i, j in s]
    report.update(
        steps=dict(shortest=f.shortest, longest=f.longest, without_called_functions=bool(f.calls or f.tails)), loop=f.loop and dict(zip(("from", "to"), f.loop)),
        unreached=[i for i in range(len(rows)) if i not in f.next],
        calls=called([(False, f.calls), (True, f.tails)]),
        accesses=[dict(index=a["index"], store=a["store"], address_from=sorted(a["source"])) for a in f.accesses],
        forms=forms(f), lean=f"{name}.lean")
    if lands:                                              # Only then, too.
        report["switches"] = [dict(index=i, lands=sorted(set(to))) for i, to in lands.items()]
    if report["calls"]:
        naming.check_calls(Path(path).read_bytes(), report["calls"])
    if len(rows) in f.next.get(len(rows) - 1, ()):          # Only then: every other report has no such key.
        report["runs_on"] = dict(index=len(rows) - 1, address=pc + 4*len(rows), names=sorted(map(printed, names.get(pc + 4*len(rows), ()))),
                                 call=rows[-1].tag in ("bl", "blr"))
    text = lean(name, pc, words, rows, digest, loose, shifted.movable(Path(path).read_bytes()))
    if isinstance(name, naming.Span):
        text = f"-- {name.notice()}\n" + text
    return report, text


WITH_CALLEE = " With --callee the check accepts only the nine claims named in chapter 11, not a statement of your own."


def library(elf, name):
    """{function of the C library: its BLs in `name`}, for those that `check --library` takes in this program file. So the
    hint and the check agree on the linker's stubs, tail calls and programs that need the loader."""
    from . import check     # It imports this file.
    found = {}
    for contract in check.CONTRACTS:
        try:
            found |= {given: sites for given, (*_, sites) in check.library_calls(elf, name, [contract]).items()}
        except (SystemExit, ValueError):
            pass
    return found


def tail_call(index, names, address):
    return (f" At instruction {index} it calls {' or '.join(names) or f'{address:#x}'} by a plain branch at its end (a tail call). Give it with "
            "--callee and a proof of its own; --assumed and --library support that only with the joint claim (docs/by-hand/joint-claim.md). The compiler option -fno-optimize-sibling-calls can avoid it; that is "
            "another program, so ask first.")


def for_calls(calls, library=()):
    """What a function with calls needs besides."""
    known = {i for sites in dict(library).values() for i in sites}
    others = [c for c in calls if not c["tail"] and c["names"] and c["index"] not in known]
    return ((WITH_CALLEE if calls else "")
            + (" If you can't prove a called function, see --assumed in chapter 1, or --never if it doesn't come back." if others else "")
            + (" For memcpy, memset and memcmp there is --library, see chapter 13." if known else "")
            + "".join(tail_call(c["index"], c["names"], c["address"]) for c in calls if c["tail"]))


def go_on(report, library=()):
    """The last line: what to do next. Nothing if `paths` would refuse an instruction, or if no path returns."""
    if report["gaps"] or not report["steps"]["shortest"]:
        return []
    then = "Then let tools/open_door/paths.py write the step proofs, see chapter 5." + for_calls(report["calls"], library)
    if all(form["fits"] == "no" for form in report["forms"]):
        return ["None of these claim texts fits, but that is not the end. Go on: write a statement of your own, see chapter 4 of "
                f"docs/by-hand/README.md; examples/set_b there has one. {then}"]
    return ["Go on: read the definition of each claim text that is possible, and choose one, or write a statement of your own, see "
            f"chapter 4 of docs/by-hand/README.md. {then}"]


def main(argv=None):
    parser = argparse.ArgumentParser(description="Program file and function to Lean text and JSON. A reading aid, not a pass.")
    parser.add_argument("--elf", type=Path, required=True, help="the program file (ELF for AArch64)")
    parser.add_argument("--function", required=True, help="the name of the function in it")
    parser.add_argument("--callee", action="append", default=[], help="check a called function by name, as for paths")
    parser.add_argument("--out", type=Path, required=True, metavar="DIR",
                        help="the files are DIR/OpenDoor/NAME.lean and DIR/OpenDoor/NAME.json")
    parser.add_argument("--any-address", action="append", default=[], type=int, metavar="N",
                        help="the load or store at instruction N may start at any byte of normal memory. Repeat for each such instruction. The joint claim refuses it for `ldp`")
    parser.add_argument("--never", action="append", default=[], metavar="NAME",
                        help="only for a file loaded at any address: a called function that does not come back; code that leads only to its call may take any address")
    parser.add_argument("--exit", action="append", default=[], metavar="NAME",
                        help="a function that this one jumps into or calls, and at whose first instruction the statement may end, as for paths, NAME or 'NAME at 0xADDRESS'; needed only beside --callee")
    parser.add_argument("--assumed", action="append", default=[], metavar="NAME",
                        help="a called function described in the joint claim, NAME, NAME from \"SYMBOL\" or NAME at 0xADDRESS")
    parser.add_argument("--outer", action="append", default=[], metavar="NAME",
                        help="a variable that the loader finds by its name, such as stderr. The code only reads it. Or a function whose address the code loads as a number. For a file that Linux may load at any address")
    parser.add_argument("--variable", action="append", default=[], metavar="NAME",
                        help="only for a file loaded at any address: a variable of the program that the function reads or changes; NAME=ADDRESS if the file has several of that name, NAME=ADDRESS:BYTES if unnamed")
    parser.add_argument("--constant", action="append", default=[], metavar="NAME",
                        help="a constant table or text of the program file (NAME, or NAME=ADDRESS:BYTES); needed for ADR/ADRP in files loaded at any address")
    args = parser.parse_args(argv)
    try:
        data = args.elf.read_bytes()
        assumed = naming.descriptions(data, args.assumed, (args.function, *args.callee))
        args.exit = naming.exits(data, args.exit)
        args.function, callees, _, book = naming.take(data, args.function, args.callee, described=assumed)
        from tools.open_door import joint
        joint.only_open(shifted.movable(data), args.never, (), args.variable, args.exit, args.outer)
        if args.never and not shifted.movable(args.elf.read_bytes()):
            raise ValueError("--never is only for a file that is loaded at any address")
        if args.variable and not shifted.movable(args.elf.read_bytes()):
            raise ValueError("--variable is only for a file that is loaded at any address")
        joint.refuse_unfit(assumed, delete=True)
        selected = [*callees, *(n for n in assumed if naming.by_address(n))]
        if callees or args.exit or assumed:
            from . import paths
            paths.reached(args.elf, args.function, callees, args.never, asked=args.constant, book=book, places=args.variable, library=None, outside={}, allow_never=shifted.movable(data), exits=args.exit, described=assumed, foreign=args.outer)
        found_outside = joint_outer(args, selected, found_own := {})
        report, text = describe(args.elf, args.function, args.any_address, args.constant, args.never, args.variable, selected, args.exit, args.outer)
        chosen = naming.lines(data, [args.function, *callees])
        chosen.extend(n.notice() for n in assumed if naming.by_address(n))
    except (ValueError, OSError) as exc:
        print(f"ERROR: {exc}", file=sys.stderr)
        return 2
    except SystemExit as stop:
        print(stop.code, file=sys.stderr)
        return 2
    folder = args.out / "OpenDoor"                          # So `import OpenDoor.NAME` finds it from DIR.
    folder.mkdir(parents=True, exist_ok=True)
    here = folder / args.function
    (folder / f"{args.function}.json").write_text(json.dumps(report, indent=1, ensure_ascii=False) + "\n")
    if text is None:
        (folder / f"{args.function}.lean").unlink(missing_ok=True)   # An older text would look like the answer.
    else:
        (folder / f"{args.function}.lean").write_text(text)
    print(LEGEND)
    if chosen:
        print("\n".join(chosen) + "\n")
    for gap in report["gaps"]:
        print(f"instruction {gap['index']}: {gap['why']}")
    for form in report["forms"]:
        fits = "possible if" if form["must_check"] else form["fits"]
        print(f"{form['form'].rsplit('.', 1)[1]:12} {fits:12} {'. Also: '.join(form['why'] + form['must_check'])}".rstrip())
    print()
    skipped, taken = set(), {}
    _, at, words, known = read(args.elf, args.function, args.constant, args.never, args.variable, selected, args.exit, skipped, taken, args.outer)
    if found_outside:
        print("\n".join(outer.lines(found_outside)))
    if found_own:
        print("\n".join(own_names.told(found_own)))
    if taken:
        print("\n".join(stack_guard.alone_lines(taken)))
    if numbers := code_address.told(Path(args.elf).read_bytes(), {args.function: (at, words)}, assumed=args.assumed, outside=outer.numbers(found_outside)):
        print("\n".join(numbers))
    if skipped := {i for fn, i in skipped if fn == args.function}:
        from . import paths
        bare, to = shifted.strays(words), {i: stack_guard.target(at, i, words[i] | 1 << 31) for i in skipped}
        print("\n".join(paths.stray_lines({(args.function, i): (" or ".join(sorted(known.get(to[i], ()))) or hex(to[i]), to[i], i in bare) for i in skipped}, (*args.never, *args.exit))))
    rows, _ = rows_of(args.function, words)
    for line in alignment.warnings(rows, any_address(rows, args.any_address), ANY_ADDRESS):
        print(line)
    if text is None:
        print(f"No Lean text, for the reasons above. Written: {here}.json")
        return 1
    print(f"Written: {here}.lean and {here}.json")
    if shifted.movable(data):
        place = stack_guard.used(shifted.File(data), at, words)
        print(stack_guard.how(place) if place is not None else shifted.HOW)
    print("\n".join(["This is a reading aid. Nothing is proved.", *go_on(report, library(args.elf, args.function))]))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
