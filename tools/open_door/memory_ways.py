# SPDX-License-Identifier: Apache-2.0
"""The ways through one function as theorems about the values of memory.py.

`FromN r m x0 x1 …` says: a call that stands at instruction N, with this memory and these registers, ends as `r` says. Each way
from a cut to the next one, or to the return, gives a theorem `wayK` that goes backwards along it. No machine word is left in them:
a register that holds the address of element i is the number i, a load is a field or an element, a branch a condition on values.
What stays open for the author stands in front of each theorem: is the index inside, which way does the branch go, what comes next.
Nothing here is trusted: these are theorems like any other.
"""
from dataclasses import dataclass, replace as changed
import pathlib
import re
from textwrap import indent

from tools.open_door import constants, listing, memory_parts, paths
from tools.open_door.memory import name, req_numbers
from walk_gen.safety import loop_memory, scalar_value  # noqa: E402  (paths sets the search path)
from walk_gen.safety.compose import Gap  # noqa: E402
from walk_gen.safety.hand import LONGEST, opposite, plain as product, replace  # noqa: E402
from walk_gen.safety.loop_paths import Segment  # noqa: E402
from walk_gen.safety.scalar import Entry, reduce, rewrites  # noqa: E402
from walk_gen.safety.scalar_flow import _bit  # noqa: E402
from walk_gen.safety.scalar_frame import bounded, grouped  # noqa: E402

LONG = 60  # characters of a value used more than once before it gets a `let` name
_VAR_RE = re.compile(r"(?<!\.)\bv\d+\b")

RAW = ("raw",)
SIGNED_LR = 31  # Pac.linkAt s s.regs.gpr[30] s.regs.SP_EL0 (the signed return address at entry)
OWN = 32        # a value of the function's own at place k of its stack has the number OWN + k, behind the registers
SIGN_EXPR = "(Pac.linkAt s (s.regs.gpr[30]) s.regs.SP_EL0)"


def adjusts_sp(row):
    """`sub sp, sp, #n` and `add sp, sp, #n`: by how much the stack pointer moves, or None."""
    if row.tag not in ("addImm", "subImm") or tuple(row.fields[:3]) != (1, 31, 31):
        return None
    n = row.fields[3] << (12 * row.fields[4])
    return n if row.tag == "addImm" else -n


def on_stack(step):
    """The distances from the stack pointer and the registers of a load or a store there."""
    if not step.access or step.access[0] != 31 or step.access[3] is None:
        return []
    _, size, lanes, off, _ = step.access
    return [(off + size * j, r) for j, r in enumerate(lanes if isinstance(lanes, tuple) else (lanes,))]


MANY = 100          # so many mentions of loaded elements in one proof, and each of them gets a name
ELEMENT = re.compile(r"\bm\.\w+\[[^\[\]]+\](?:'\([^()]*\))?(?!')")


def named_loads(way):
    """The text of a way. If its proof mentions loaded elements very often, each gets a name in the first lines of the proof.

    At each mention of `m.a[i]` Lean looks for the proof that `i` lies in the array. A loop over two arrays with a call before it, 29
    instructions, stopped at the time limit after 156 seconds; with two names it takes 22. The statement of the way stays as it is."""
    start = re.search(r":= by\n(?:  let img [^\n]*\n)?  intro [^\n]*\n", way)
    if not start:
        return way
    head, proof = way[:start.end()], way[start.end():]
    known = set(re.findall(r"\w+", head)) | {"by", "have", "simp", "omega", "exact"}
    # A name stands before everything that the proof itself introduces, so the index must be known in the statement.
    found = [e for e in ELEMENT.findall(proof) if {x for x in re.findall(r"\w+", e) if not x[0].isdigit()} - {"h"} <= known]
    if len(found) < MANY:
        return way
    names = {e: f"load{i}" for i, e in enumerate(dict.fromkeys(found))}
    if any(re.search(rf"\b{n}\b", way) for n in names.values()):
        return way
    # A comparison of loaded values: the condition in the statement has the elements, the proof their names.
    loaded = {n for n, text in re.findall(r"^    \((when\d+) : (.*)\)$", head, re.M) if ELEMENT.search(text)}
    proof = re.sub(r"(iff_of_eq \(by simp only \[[^\]\n]*\])(\)\)\)\.trans \(decide_eq_(?:true|false) (when\d+)\))",
                   lambda x: f"{x[1]} <;> rfl{x[2]}" if x[3] in loaded else x[0], proof)
    return head + "".join(f"  let {n} := {e}\n" for e, n in names.items()) + ELEMENT.sub(lambda x: names.get(x[0], x[0]), proof)


@dataclass(frozen=True)
class Frame:
    """The function's own stack at one place of the code. `sp`: the distance from the lowest lent byte. `slots`: (distance, register, size in bytes), newest first:
    what this register held at the call stands there. With a number from OWN on it is a value of the function's own. `dirty`: the registers from 18 on that do not hold now what they held at the call."""
    sp: int
    slots: tuple = ()
    dirty: frozenset = frozenset()
    lr_signed: bool = False

    def outside(self, start, length):
        """Indices of slots disjoint from the whole store, including both lanes of a pair."""
        return [i for i, (k, _, size) in enumerate(self.slots) if k + size <= start or start + length <= k]

    def saved(self, offset):
        return next(r for k, r, _ in self.slots if k == offset)

    def show(self, own):
        def slot(k, r, size):
            value = SIGN_EXPR if r == SIGNED_LR else own(r) if r >= OWN else f"s.regs.gpr[{r}]"
            if size in (1, 2, 4):
                tag = {4: "w", 2: "h", 1: "b"}[size]
                value = f"SlotVal.{tag} {atom(value)}"
            return f"({k}, {value})"
        return "[" + ", ".join(slot(*p) for p in self.slots) + "]"


MOVED = "IsaWitness.Release.Export.Entry.CallSafety.Claim.Memory.WriteGen."   # `data_b` and `two_x` stand in IsaWitness, the others of WriteGen in CertiFFI


def atom(text):
    return text if re.fullmatch(r"[\w.«»]+", text) or bracketed(text) else f"({text})"


def bracketed(text):
    """One pair of brackets around all of it, not `(a) + (b)`."""
    depth = 0
    for i, c in enumerate(text):
        depth += (c in "([{") - (c in ")]}")
        if not depth:
            return i == len(text) - 1 and i > 0 and text[0] == "("
    return False


def plus(x, n):
    """The number text x + n."""
    if not n:
        return x
    if x.isdigit():
        return str(int(x) + n)
    m = re.fullmatch(r"(.*) \+ (\d+)", x)
    return f"{m[1]} + {int(m[2]) + n}" if m else f"{x} + {n}"


def position(a, x, back=0, var=False):
    """The address of an element, or of the place `back` elements in front of it. A name with ' at its end is a constant of the program file."""
    if a[-1] == "'":
        assert not back
        return f"({a[:-1]}At {atom(x)})"
    arr = f"({a}Array s)" if var else f"{a}Array"
    if back:
        return f"(itemAt s {arr} {atom(x)} - BitVec.ofNat 64 ({arr}.size * {back}))"
    return f"(itemAt s {arr} {atom(x)})"


def block_address(name, offset):
    if offset < 0:
        return f"({name}Block.base s + BitVec.ofInt 64 ({offset}))"
    return f"({name}Block.base s{f' + {offset}#64' if offset else ''})"


def pointer(text):
    """("base", struct, offset), ("pos", array, index), or ("back", array, index, elements), if the text is the address of a thing."""
    if not bracketed(text):
        return None
    if m := re.fullmatch(r"\((\w+)Block\.base s(?: \+ (\d+)#64)?\)", text):
        return "base", m[1], int(m[2] or 0)
    if m := re.fullmatch(r"\((\w+)Block\.base s \+ BitVec\.ofInt 64 \((-\d+)\)\)", text):
        return "base", m[1], int(m[2])
    if m := re.fullmatch(r"\(itemAt s \((\w+)Array s\) (.*) - BitVec\.ofNat 64 \(\((\w+)Array s\)\.size \* (\d+)\)\)", text, re.S):
        if m[1] == m[3] and int(m[4]) > 0:
            x = m[2]
            return "back", m[1], x[1:-1] if bracketed(x) else x, int(m[4])
    if m := re.fullmatch(r"\(itemAt s \((\w+)Array s\) (.*)\)", text, re.S):
        x = m[2]
        return "pos", m[1], x[1:-1] if bracketed(x) else x
    if m := re.fullmatch(r"\(itemAt s (\w+)Array (.*) - BitVec\.ofNat 64 \((\w+)Array\.size \* (\d+)\)\)", text, re.S):
        if m[1] == m[3] and int(m[4]) > 0:
            x = m[2]
            return "back", m[1], x[1:-1] if bracketed(x) else x, int(m[4])
    if m := re.fullmatch(r"\(itemAt s (\w+)Array (.*)\)", text, re.S):
        x = m[2]
        return "pos", m[1], x[1:-1] if bracketed(x) else x
    if m := re.fullmatch(r"\((\w+)At (?:base )?(.*)\)", text, re.S):
        x = m[2]
        return "pos", m[1] + "'", x[1:-1] if bracketed(x) else x
    if m := re.fullmatch(r"\(below s \d+ \+ BitVec\.ofNat 64 (\d+)\)", text):
        return "stack", int(m[1])
    return None


def split_shift(text):
    """If `text` is `(INNER <<< (K : Nat))` with balanced parentheses in INNER, return `(INNER, K)`."""
    if not bracketed(text):
        return None
    inner = text[1:-1]
    m = re.search(r" <<< \((\d+) : Nat\)$", inner)
    if not m:
        return None
    lhs, depth = inner[:m.start()], 0
    for c in lhs:
        depth += (c in "([{") - (c in ")]}")
        if depth < 0:
            return None
    return (lhs, int(m[1])) if depth == 0 else None


def split_const_sum(text):
    """Split top-level `C#64 + Y`, `Y + C#64`, or `Y - C#64` outside brackets."""
    s = text[1:-1] if bracketed(text) else text
    depth = 0
    for i, c in enumerate(s):
        depth += (c in "([{") - (c in ")]}")
        if depth == 0 and s[i:i + 3] in (" + ", " - "):
            lhs, op, rhs = s[:i], s[i + 1], s[i + 3:]
            if op == "+" and (m := re.fullmatch(r"(\d+)#64", lhs)):
                return "left", "+", int(m[1]), rhs
            if m := re.fullmatch(r"(\d+)#64", rhs):
                return "right", op, int(m[1]), lhs
    return None


def sides(prop):
    """`A op B` at the outside of a condition."""
    depth = 0
    for i, c in enumerate(prop):
        depth += (c in "([{") - (c in ")]}")
        if not depth and (m := re.match(r" (=|≠|<|≤) ", prop[i + 1:])):
            return prop[:i + 1], m[1], prop[i + 1 + len(m[0]):]
    return None


def loop_cuts(program, sites=()):
    """The cuts that lie on at least one cycle in the control-flow graph."""
    adj = {}
    for p in program.paths:
        if isinstance(p, Segment):
            adj.setdefault(p.words[0], set()).add(p.stop)
    for i in sites:
        adj.setdefault(i, set()).add(i + 1)
    on_cycle = set()
    for start in adj:
        seen, stack = set(), list(adj[start])
        while stack:
            u = stack.pop()
            if u == start:
                on_cycle.add(start)
                break
            if u not in seen:
                seen.add(u)
                stack.extend(adj.get(u, ()))
    return frozenset(on_cycle)


def prepare_writer(writer, program, sites=()):
    """Decide which outArrays use prefixObj (Goal B loop) vs fillArrayObj (Goal A <= 16)."""
    cycles = loop_cuts(program, sites)
    writer.prefix_arrays = set()
    for t in writer.m.arrays:
        if not t.fill:
            continue
        if len(t.length) != 1 or cycles:
            writer.prefix_arrays.add(t.name)
        elif t.length[0] > 16:
            raise Gap(0, program.rows[0].tag, "memory",
                      f"outArray {t.name} has fixed length {t.length[0]}; element-by-element filling without a loop supports at most 16 elements")


def with_bounds(proof):
    """Write the bound of each register in the steps for arithmetic. Without it Lean searches all facts of the way for a proof that 5 < 31:
    about one second for each register, six times for each instruction in a way of a hundred instructions. And let simp itself see that two
    register numbers differ: a proof of its own for each pair costs more the longer the way is."""
    out, inside = [], False
    for line in proof:
        start = line.lstrip()
        inside = start.startswith("have stepEq :=") or inside and not start.startswith("have h := stepEq")
        if inside:
            line = re.sub(r"\b(baseRegs|r)\[(\d+)\](?!')", r"(\1[\2]'(by decide))", line)
        elif re.match(r"have arg\d+_\d+ : ", start):
            line = re.sub(r"simp \(disch := decide \+kernel\) only \[(write\d[^]]*)\]$", r"simp only [\1, ne_eq, Nat.reduceEqDiff, not_false_eq_true]", line)
        out.append(line)
    return out


class Way:
    """The memory along one way. It takes the place of the struct loads in scalar.reduce."""
    same_file = True

    def __init__(self, ways, index, path):
        self.w, self.m, self.index, self.path = ways, ways.writer.m, index, path
        self.texts, self.binders, self.known, self.there, self.pointers = [], [], {}, {}, set()
        self.step = 0               # `now` speaks of the memory in front of this step
        self.now, self.widths, self.long, self.data = "now", {}, {}, {}
        self.frame, self.slots, self.sps = ways.frame[path.words[0]], "slots", 0
        self.spilled = {r: ways.text(path.words[0], r) for _, r, _ in self.frame.slots if r >= OWN}      # the function's own values on its stack
        self.said, self.apart, self.inner = {}, {}, {}      # what a name v5 stands for; the text of a distance in an array -> (array, position)
        # What each field holds now, and the arrays.
        self.cur, self.changed = {}, set()
        self.indexed = {}  # base plus scaled index, before adding the field offset
        for t in ways.writer.all:
            if t.struct:
                for f, *_ in t.struct.fields:
                    self.cur[t.name, f] = f"{'y_' + t.name if t.null else 'm.' + t.name}.{ways.name(f)}"
            else:
                self.cur[t.name] = f"m.{t.name}"
        cut = path.words[0]
        self.ws = {}
        self.prefix = {}
        self.prefix_stores = {}
        for t in ways.fills:
            if t.struct:
                self.ws[t.name] = [(o, sz, fn, ways.fill_var(t.name, fn)) for o, sz, fn in ways.filled[cut][t.name]]
            elif ways.writer.is_prefix(t):
                self.prefix[t.name] = "[]" if cut == 0 else f"ys_{t.name}"
                self.prefix_stores[t.name] = []
            else:
                self.ws[t.name] = [(eidx, ways.fill_var(t.name, eidx)) for eidx in ways.filled[cut][t.name]]

    def here_type(self, snap_expr, mem=None):
        mem = mem or self.memory()
        if not self.w.fills:
            return f"Here s m0 {mem} {snap_expr}.V"
        parts = []
        for t in self.w.fills:
            if t.struct:
                parts.append("[" + ", ".join(f"⟨{o}, {sz}, {val}⟩" for o, sz, _, val in self.ws[t.name]) + "]")
            elif self.w.writer.is_prefix(t):
                parts.append(self.prefix[t.name])
            else:
                parts.append("[" + ", ".join(f"({eidx}, {val})" for eidx, val in self.ws[t.name]) + "]")
        return f"FillHere s m0 {mem} {' '.join(parts)} {snap_expr}.V"

    def gap(self, word, reason):
        return Gap(word, self.w.rows[word].tag, "memory", reason)

    def bind(self, name, text, given=""):
        if name not in self.known:
            self.known[name] = text
            self.binders.append(f"({name} : {text}{given})")
        return name

    # --- what scalar.reduce asks for
    def loaded(self, k):
        return "".join(self.texts[:k])

    def pointer(self, text):
        return text in self.indexed or pointer(text) is not None

    def read(self, i, reg):
        """A proof of what a register holds in front of step i."""
        first = [f"h{reg}"] if reg in self.w.live[self.path.words[0]] else []
        if not first and reg == 30 and self.w.frame[self.path.words[0]].lr_signed:
            first = ["hlr"]
        if not first and reg >= 18 and reg not in self.w.frame[self.path.words[0]].dirty:
            first = [f"kept {reg} (by decide) (by decide) (by decide)" if self.w.framed else f"kept {reg} (by decide) (by decide)"]
        rules = [f"write{k}" for k in reversed(range(i))] + ["Vector.getElem_setIfInBounds_ne", "Vector.getElem_setIfInBounds_self"] * bool(i) + first
        return f"by simp (disch := decide +kernel) only [{', '.join(rules)}]"

    def settled(self, word, row, reading):
        return reading

    def computed(self, word, row, text, values):
        self.said[f"v{word}"] = text
        m = re.fullmatch(r"BitVec\.setWidth 64 (\(.*\))", text, re.S)
        if m:
            self.long[f"v{word}"] = m[1]

    def bring(self, i, snap, frame=None):
        """`now` in front of step i. The steps between write no memory. Each equation opens one state only: with `rfl` Lean compares
        whole states, all registers too, and does not end. Use rw since dsimp can leave the same reflexivity proof."""
        if self.step == i:
            return []
        between = range(self.step, i)
        lines = [f"have same{k} : {snap(k + 1)}.V = {snap(k)}.V := by rw [path{self.index}.after{self.path.words[k]}]" for k in between]
        rules = ", ".join(f"same{k}" for k in reversed(between))
        lines.append(f"have at{i} : {self.here_type(snap(i))} := by rw [{rules}]; exact {self.now}")
        if self.w.stack:
            lines.append(f"have saved{i} : Saves s {self.w.stack} {self.slot_list(frame or self.frame)} {snap(i)}.V := by rw [{rules}]; exact {self.slots}")
            self.slots = f"saved{i}"
        self.step, self.now = i, f"at{i}"
        return lines

    # --- the memory as one Lean value
    def memory(self, include_fills=False):
        parts = []
        for t in self.w.writer.all:
            if t.struct and t.fill:
                if include_fills:
                    vals = ", ".join(f"{self.w.name(f)} := {self.cur[t.name, f]}" for f, *_ in t.struct.fields)
                    parts.append(f"{t.name} := {{ {vals} }}")
            elif t.struct:
                new = [f"{self.w.name(f)} := {self.cur[t.name, f]}" for f, *_ in t.struct.fields if (t.name, f) in self.changed]
                new.extend(f"{f}_count := by simp [m.{t.name}.{f}_count]" for f in t.struct.counts if (t.name, f) in self.changed)
                if new:
                    old = f"y_{t.name}" if t.null else f"m.{t.name}"
                    value = f"{{ {old} with {', '.join(new)} }}"
                    parts.append(f"{t.name} := " + (f"some {value}" if t.null else value))
            elif not t.struct and t.fill:
                if include_fills:
                    parts.append(f"{t.name} := {self.cur[t.name]}")
            elif t.name in self.changed:
                parts.append(f"{t.name} := {self.cur[t.name]}")
        return f"{{ m with {', '.join(parts)} }}" if parts else "m"

    def length_of(self, a):
        """`X ≤ length now` from `X ≤ m0.length`, and back."""
        return f"({a}_length now)"

    def array_expr(self, a):
        return f"({a}Array s)" if a[-1] != "'" and self.w.writer.thing(a).var else f"{a}Array"

    def pos(self, a, x, back=0):
        if self.m.anywhere and a.endswith("'"):
            return f"({a[:-1]}At base {atom(x)})"
        return position(a, x, back, var=(a[-1] != "'" and self.w.writer.thing(a).var))

    @property
    def table_base(self):
        return "base" if self.m.anywhere else "0"

    def item(self, a):
        """How the rules for addresses begin, and what they get first."""
        return ("entryAt", f"{self.table_base} {a[:-1]}_ {self.w.writer.thing(a).size}") if a[-1] == "'" else ("itemAt", f"s {self.array_expr(a)}")

    def number(self, text):
        """The address as a number, if it stands in the program file and depends on nothing."""
        if m := re.fullmatch(r"\(base \+ (\d+)#64\)" if self.m.anywhere else r"(\d+)#64", text):
            return int(m[1])
        at = pointer(text)
        if at and at[1][-1] == "'" and at[2].isdigit():
            return self.w.writer.bytes[at[1][:-1]][0] + self.w.writer.thing(at[1]).size * int(at[2])
        return None

    def in_table(self, number):
        """(constant, index) for an address in the program file, or None."""
        for t in self.m.constants:
            at, raw = self.w.writer.bytes[t.name]
            if at <= number < at + len(raw) and (number - at) % t.size == 0:
                return t.name + "'", (number - at) // t.size
        return None

    def byte_table_bound(self, word, text, count):
        """The low byte plus a whole row selected by a zero-filled bit-field insert."""
        column = r"\(BitVec\.setWidth 64 \(BitVec\.setWidth 8 x\d+\)\)\.toNat"
        hit = re.fullmatch(column + r" \+ (.*)", text)
        if not hit:
            return None
        row = re.fullmatch(r"256 \* \(BitVec\.setWidth (\d+) x\d+\)\.toNat", hit[1])
        if not row or 256 << int(row[1]) > count:
            return None                                     # The author proves the bound, as for every other index.
        return "(by simp only [BitVec.toNat_setWidth]; omega)"

    def inside(self, word, a, x, more=0, original=False):
        """A proof of x + more < length, at the values of now (or original m)."""
        if a[-1] == "'":
            count, text = self.w.writer.thing(a).count, plus(x, more)
            if text.isdigit():
                if int(text) >= count:
                    raise self.gap(word, f"a load of entry {text} of {a[:-1]}, which has {count} entries")
                return "(by decide)"
            if proof := self.byte_table_bound(word, text, count):
                return proof
            return next((n for n, t in self.known.items() if t == f"{text} < {count}"), None) or self.bind(f"in{word}", f"{text} < {count}")
        thing = self.w.writer.thing(a)
        if self.w.writer.is_fill_array(thing):
            nf, text = thing.length[0], plus(x, more)
            if not text.isdigit():
                raise self.gap(word, f"store to fixed-length outArray {a} at non-constant index {x}; element-by-element filling requires constant indices")
            if int(text) >= nf:
                raise self.gap(word, f"a store to element {text} of outArray {a}, which has {nf} elements")
            return "(by decide)"
        if self.w.writer.is_prefix(thing):
            text = f"{plus(x, more)} < m0.{a}.length"
            return next((n for n, t in self.known.items() if t == text), None) or self.bind(f"in{word}", text)
        text = f"{plus(x, more)} < m.{a}.length"
        for n, t in self.known.items():
            if t == text or t.endswith(f" ∧ {text}"):
                return self.still(a, n if t == text else f"{n}.2", original)
        return self.still(a, self.bind(f"in{word}", text), original)

    def still(self, a, proof, original=False):
        """A bound on the length in `m`, for the array as it is now."""
        return proof if (original or a not in self.changed) else f"(by simp only [List.length_set]; exact {proof})"

    def whole(self, a):
        """An array of the caller's that may be read: only there may an address stand in front of an element, or an index count bytes."""
        return a[-1] != "'" and not getattr(self.w.writer.thing(a), "fill", False)

    def inside_back(self, word, a, raw_x, back, more=0):
        """Bind `back ≤ raw_x ∧ raw_x - back + more < m.a.length`; return `(lt_proof, ge_proof)`."""
        x = f"{raw_x} - {back}"
        text = f"{back} ≤ {raw_x} ∧ {plus(x, more)} < m.{a}.length"
        name = next((n for n, t in self.known.items() if t == text), None) or self.bind(f"in{word}", text)
        lt = self.still(a, f"{name}.2")
        return lt, f"{name}.1"

    def inside_bytes(self, word, a, item, size, number):
        """Bind `size ∣ number.toNat ∧ item < m.a.length`; return `(lt_proof, div_proof)`."""
        text = f"{size} ∣ {atom(number)}.toNat ∧ {item} < m.{a}.length"
        name = next((n for n, t in self.known.items() if t == text), None) or self.bind(f"in{word}", text)
        lt = self.still(a, f"{name}.2")
        return lt, f"{name}.1"

    def inside_bytes_back(self, word, a, raw_item, size, number, back):
        """Bind `(size ∣ number.toNat ∧ back ≤ raw_item) ∧ raw_item - back < m.a.length`; return `(lt_proof, div_proof, ge_proof)`."""
        text = f"({size} ∣ {atom(number)}.toNat ∧ {back} ≤ {raw_item}) ∧ {raw_item} - {back} < m.{a}.length"
        name = next((n for n, t in self.known.items() if t == text), None) or self.bind(f"in{word}", text)
        lt = self.still(a, f"{name}.2")
        return lt, f"{name}.1.1", f"{name}.1.2"

    def known_ge(self, k, x):
        """A proof of `k ≤ x` already in `self.known`, or None."""
        prefix = f"{k} ≤ {x} ∧ "
        for n, t in self.known.items():
            if t == f"{k} ≤ {x}":
                return n
            if t.startswith(prefix):
                return f"{n}.1"
        return None

    def bound(self, word, a, x, side):
        """A proof of x ≤ m0.length."""
        if x == "0":
            return "(Nat.zero_le _)"
        if x == f"m0.{a}.length":
            return "(Nat.le_refl _)"
        thing = self.w.writer.thing(a)
        if thing.fill:
            for n, t in self.known.items():
                if t == f"{x} < m0.{a}.length":
                    return f"(Nat.le_of_lt {n})"
                if m := re.fullmatch(rf"(.*) < m0\.{a}\.length", t):
                    if plus(m[1], 1) == x:
                        return n
            if self.w.writer.is_fill_array(thing) and x.isdigit() and int(x) <= thing.length[0]:
                return f"(c.call.{a}_count.symm ▸ (by decide : {x} ≤ {thing.length[0]}))"
            text = f"{x} ≤ m0.{a}.length"
            return next((n for n, t in self.known.items() if t == text), None) or self.bind(f"le{word}{side}", text)
        for n, t in self.known.items():
            if t == f"{x} < m.{a}.length":
                return f"(le_length (Nat.le_of_lt {n}) {self.length_of(a)})"
            if m := re.fullmatch(rf"(.*) < m\.{a}\.length", t):
                body = m[1]
                if " ∧ " in body:
                    rhs = body.rsplit(" ∧ ", 1)[1]
                    if rhs == x:
                        return f"(le_length (Nat.le_of_lt {n}.2) {self.length_of(a)})"
                    if plus(rhs, 1) == x:
                        return f"(le_length {n}.2 {self.length_of(a)})"
                    if rhs == f"{x} - 1" and body.startswith(f"1 ≤ {x} ∧ "):
                        return f"(le_length (by have := {n}; omega) {self.length_of(a)})"
                elif plus(body, 1) == x:
                    return f"(le_length {n} {self.length_of(a)})"
        text = f"{x} ≤ m.{a}.length"
        name = next((n for n, t in self.known.items() if t == text), None) or self.bind(f"le{word}{side}", text)
        return f"(le_length {name} {self.length_of(a)})"

    def exists(self, t):
        """The proof that a pointer that may be NULL is not."""
        if not t.null:
            return ""
        if t.name not in self.there:
            self.there[t.name] = True
            self.known[f"there_{t.name}"] = ""
            self.binders += [f"{{y_{t.name} : {t.struct.name}}}", f"(there_{t.name} : m.{t.name} = some y_{t.name})"]
        return " rfl" if any(k[0] == t.name for k in self.changed if isinstance(k, tuple)) else f" there_{t.name}"

    # --- the function's own stack
    def pointer_to_stack(self, i, snap):
        """`sp` in front of step i. The steps between do not move it."""
        lines = [f"have still{k} : {snap(k + 1)}.sp = {snap(k)}.sp := by rw [path{self.index}.after{self.path.words[k]}]" for k in range(self.sps, i)]
        now = f"sp{self.sps}" if self.sps else "sp"
        if i > self.sps:
            rules = ", ".join(f"still{k}" for k in reversed(range(self.sps, i)))
            lines.append(f"have sp{i} : {snap(i)}.sp = below s {self.w.stack} + BitVec.ofNat 64 {self.frame.sp} := by rw [{rules}]; exact {now}")
        self.sps = i
        return lines, f"sp{i}" if i else "sp"

    def slot_text(self, r):
        return SIGN_EXPR if r == SIGNED_LR else self.spilled[r] if r >= OWN else f"s.regs.gpr[{r}]"

    def slot_list(self, frame):
        return frame.show(self.spilled.__getitem__)

    def pointer_to_sp_unframed(self, i, snap):
        lines = [f"have still{k} : {snap(k + 1)}.sp = {snap(k)}.sp := by rw [path{self.index}.after{self.path.words[k]}]" for k in range(self.sps, i)]
        now = f"sp{self.sps}" if self.sps else "sp"
        if i > self.sps:
            rules = ", ".join(f"still{k}" for k in reversed(range(self.sps, i)))
            lines.append(f"have sp{i} : {snap(i)}.sp = s.regs.SP_EL0 := by rw [{rules}]; exact {now}")
        self.sps = i
        return lines, f"sp{i}" if i else "sp"

    def signing(self, i, word, row, snap, g):
        """`paciasp` or `autiasp`: sign or authenticate x30 using SP_EL0 and the kernel key."""
        old = self.arrived(word)
        self.frame, pre = self.w.over(old, word), snap(i)
        self.texts += [""] * (i + 1 - len(self.texts))
        if self.w.framed:
            lines, sp_h = self.pointer_to_stack_at(i, snap, old)
            sp_eq = f"sp_eq{word}"
            lines.append(f"have {sp_eq} : {pre}.sp = s.regs.SP_EL0 := {sp_h}.trans (FrameSlots.top _ _).symm")
        else:
            lines, sp_eq = self.pointer_to_sp_unframed(i, snap)
        if row.tag == "paciasp":
            self.texts[i], self.data[f"lr{word}"] = f" {SIGN_EXPR}", SIGN_EXPR
            lines += [
                f"have lr_in{word} : {pre}.g[30] = s.regs.gpr[30] := {self.read(i, 30)}",
                f"have link{word} : {SIGN_EXPR} = Pac.linkAt s ({pre}.g[30]) {pre}.sp := by rw [lr_in{word}, {sp_eq}]",
                f"have user{word} : ∀ j, Pac.topBit s ≤ j → ({pre}.g[30]).getLsbD j = false := by rw [lr_in{word}]; exact c.canSign.2",
                f"have write{i} : {g(i + 1)} = {g(i)}.setIfInBounds 30 {SIGN_EXPR} := rfl",
            ]
            return lines, SIGN_EXPR
        self.texts[i], self.data[f"lr{word}"] = " (s.regs.gpr[30])", "(s.regs.gpr[30])"
        lines += [
            f"have lr_in{word} : {pre}.g[30] = {SIGN_EXPR} := {self.read(i, 30)}",
            f"have link{word} : {pre}.g[30] = Pac.linkAt s (s.regs.gpr[30]) {pre}.sp := by rw [lr_in{word}, {sp_eq}]",
            f"have user{word} : ∀ j, Pac.topBit s ≤ j → (s.regs.gpr[30]).getLsbD j = false := c.canSign.2",
            f"have write{i} : {g(i + 1)} = {g(i)}.setIfInBounds 30 s.regs.gpr[30] := rfl",
        ]
        return lines, "s.regs.gpr[30]"

    def moved(self, i, word, wb, proof, snap):
        """`have` for the stack pointer behind step i, which moves it by wb bytes."""
        self.sps = i + 1
        how = f"(saved_sp _ _ _).trans {proof}" if self.w.rows[word].tag == "stpPre" else f"by dsimp only [path{self.index}.after{word}]; exact {proof}"
        return f"have sp{i + 1} : {snap(i + 1)}.sp = below s {self.w.stack} + BitVec.ofNat 64 {self.frame.sp} := {how}"

    def is_live_after(self, i, reg):
        """Whether `reg` is read behind step `i` of this way (before being overwritten) or live at its end."""
        live = set(self.w.live[self.path.stop]) if isinstance(self.path, Segment) else set(self.w.result)
        moves = list(self.w.moves(self.path))
        n = len(moves)
        for writes, reads in moves[:n - 1 - i]:
            live = (live - writes) | reads
        return reg in live

    def no_stack_escape(self, word, text):
        at = pointer(text)
        if (at and at[0] == "stack") or "below s " in text:
            raise self.gap(word, "the address of a local variable on the stack cannot be stored in memory or returned")

    def moved_address(self, i, word, row, snap, g):
        """Use the instruction's file PC. Only the comparison of two file offsets is closed."""
        low, high, rd = row.fields
        pc = self.w.pc + 4 * word
        if row.tag == "adrp":
            dest = self.w.program_page(word, row)
            rule = "adrp_moved c.page"
        else:
            delta = high << 2 | low
            dest = pc + delta - (delta >> 20 << 21)
            rule = "adr_moved (base := base)"
        found = self.in_table(dest) if row.tag == "adr" else None
        text = self.pos(found[0], str(found[1])) if found else f"(base + {dest}#64)"
        fields = f"⟨{low}, {high}, {rd}⟩"
        return [f"have write{i} : {g(i + 1)} = {g(i)}.setIfInBounds {rd} {text} := by",
                f"  rw [path{self.index}.after{word}, show site img {word} = base + {pc}#64 from pc_moved (addr := {self.w.pc}) (i := {word}) (t := listing) rfl]",
                f"  apply congrArg (fun z => {g(i)}.setIfInBounds {rd} z)",
                f"  exact ({rule} {g(i)} {fields} {pc} {snap(i)}.sp (dist := {dest}) (by decide +kernel)).trans (by {self.file_offset()})"
                if found else f"  exact {rule} {g(i)} {fields} {pc} {snap(i)}.sp (by decide +kernel)"], rd, text

    def file_offset(self):
        """Cancel the common base before deciding equality of two table addresses."""
        names = ", ".join(t.name + "At" for t in self.m.constants)
        return f"simp only [{names}, entryAt, Constant.start, BitVec.add_assoc] <;> exact congrArg (base + ·) (by decide +kernel)"

    def copies_sp(self, i, word, row, values, snap, g):
        """`mov x29, sp` (dead): nobody needs its value. Live `add/sub rd, sp, #imm`: stack place. `sub/add sp`: moves sp. None for all else."""
        if self.w.stack and (by := adjusts_sp(row)) is not None:
            lines, sp = self.pointer_to_stack(i, snap)
            self.frame, self.sps = self.w.over(self.frame, word), i + 1
            lines += [f"have sp{i + 1} : {snap(i + 1)}.sp = below s {self.w.stack} + BitVec.ofNat 64 {self.frame.sp} := "
                      f"(IsaWitness.Release.Export.KitL1.addSubImmU_val64 _ _ _ rfl).trans (FrameSlots.{'lower' if by < 0 else 'move'} {sp} (by decide +kernel))",
                      f"have write{i} : {g(i + 1)} = {g(i)} := by rw [path{self.index}.after{word}]"]
            return lines, None, None
        if self.m.anywhere and self.m.constants and row.tag in ("adr", "adrp"):
            return self.moved_address(i, word, row, snap, g)
        if (self.m.constants or self.m.variables) and row.tag == "adrp":
            rd = row.fields[2]
            page = self.w.program_page(word, row)
            return [f"have write{i} : {g(i + 1)} = {g(i)}.setIfInBounds {rd} {page}#64 := congrArg (fun z => {g(i)}.setIfInBounds {rd} z)",
                    f"  (page_address _ ⟨{', '.join(map(str, row.fields))}⟩ (site image {word}) _ (by decide +kernel))"], rd, f"{page}#64"
        if (self.m.constants or self.m.variables) and row.tag == "addImm" and row.fields[0] and (self.m.anywhere or not row.fields[4]) and 31 not in row.fields[1:3] and (
                start := self.number(values.get(row.fields[2], ""))) is not None:
            # A compiler also builds the address of a table or variable from that of another one.
            _, rd, rn, low, shift = row.fields
            low <<= 12 * shift
            found = self.in_table(start + low)
            if not found and self.m.variables:
                from tools.open_door import memory_variables
                return memory_variables.add_imm_for_var(self, i, word, rd, rn, low, start, values, g)
            if self.m.anywhere:
                text = self.pos(found[0], str(found[1])) if found else f"(base + {start + low}#64)"
                lines = [f"have page{word} : {g(i)}[{rn}] = {values[rn]} := {self.read(i, rn)}",
                         f"have write{i} : {g(i + 1)} = {g(i)}.setIfInBounds {rd} {text} := by",
                         f"  rw [path{self.index}.after{word}]",
                         f"  apply congrArg (fun z => {g(i)}.setIfInBounds {rd} z)",
                         f"  rw [IsaWitness.Release.Export.KitL1.addSubImmU_val64 _ _ _ rfl]",
                         f"  change {g(i)}[{rn}] + {low}#64 = _",
                         f"  rw [page{word}]",
                         f"  {self.file_offset()}"]
                return lines, rd, text
            text = position(found[0], str(found[1])) if found else f"{start + low}#64"
            return [f"have page{word} : {g(i)}[{rn}] = {values[rn]} := {self.read(i, rn)}",
                    f"have write{i} : {g(i + 1)} = {g(i)}.setIfInBounds {rd} {text} := congrArg (fun z => {g(i)}.setIfInBounds {rd} z)",
                    f"  (low_address (site image {word}) _ {rd} {rn} {low} (page := {values[rn]}) (by decide) page{word} (by decide +kernel))"], rd, text
        if not self.w.stack or row.tag not in ("addImm", "subImm") or row.fields[0] != 1 or row.fields[2] != 31 or row.fields[1] == 31:
            return None
        rd, imm, sh = row.fields[1], row.fields[3], row.fields[4]
        if row.tag == "addImm" and not self.is_live_after(i, rd):
            lines, _ = self.pointer_to_stack(i, snap)
            return lines + [f"obtain ⟨z{word}, write{i}⟩ : ∃ z, {g(i + 1)} = {g(i)}.setIfInBounds {rd} z := ⟨_, rfl⟩"], rd, f"z{word}"
        delta = imm << (12 * sh)
        k = self.frame.sp + (delta if row.tag == "addImm" else -delta)
        if k < 0:
            raise self.gap(word, f"local address reaches below sp (stack offset {k}; sp is at {self.frame.sp})")
        lines, sp = self.pointer_to_stack(i, snap)
        target = f"(below s {self.w.stack} + BitVec.ofNat 64 {k})"
        how = "lower" if row.tag == "subImm" else "move"
        proof = f"congrArg (fun z => {g(i)}.setIfInBounds {rd} z) ((IsaWitness.Release.Export.KitL1.addSubImmU_val64 _ _ _ rfl).trans (FrameSlots.{how} {sp} (by decide +kernel)))"
        return lines + [f"have write{i} : {g(i + 1)} = {g(i)}.setIfInBounds {rd} {target} := {proof}"], rd, target

    def own(self, i, word, row, step, values, snap, g):
        """A load or a store on the function's own stack: a register that it saves for its caller, or a value of its own."""
        _, size, lanes, off, wb = step.access
        lanes = lanes if isinstance(lanes, tuple) else (lanes,)
        store, two, N = row.tag.startswith("st"), len(lanes) == 2, self.w.stack
        old = self.arrived(word)
        self.frame = self.w.over(old, word)
        k, tail = old.sp + off, " := by decide"
        lines, sp = self.pointer_to_stack_at(i, snap, old)
        pre, post = snap(i), snap(i + 1)
        if not two:
            address = f"({loop_memory.effective(row, pre, frame=loop_memory.OPEN_FRAME)})"
        elif row.tag == "stpPre":
            address = f"({pre}.sp + LoadStore.StpPre.offset ⟨{', '.join(map(str, row.fields))}⟩)"
        elif row.tag.endswith("Post"):
            address = f"{pre}.sp"
        else:
            address = f"(baseOf {pre}.g {pre}.sp 31 + BitVec.ofInt 64 ({off}))"
        how = f"FrameSlots.move {sp} (by decide)" if not row.tag.endswith("Post") else sp
        lines += [f"have addr{word} : {address} = below s {N} + BitVec.ofNat 64 {k} := {how}",
                  f"have stack{word} : stackOK {pre}.sp 31 := stack_ok c.call.room {sp} (by decide) (by decide)"]
        lines += self.bring(i, snap, old)
        self.texts += [""] * (i + 1 - len(self.texts))
        al = 16 if row.tag == "stpPre" else 8
        places = [k + size * j for j in range(len(lanes))]
        if store:
            stay = old.outside(k, size * len(lanes))
            if len(stay) < len(old.slots):          # what stood there is gone
                rest = self.slot_list(changed(old, slots=tuple(old.slots[n] for n in stay)))
                lines.append(f"have rest{word} : Saves s {N} {rest} {pre}.V := {self.slots}.pick {stay} rfl")
                self.slots = f"rest{word}"
        given = f"{self.now} c.call.room {self.slots} (p := {address}) addr{word}"
        if store:
            parts = []
            for j, rt in enumerate(lanes):
                text = f"s.regs.gpr[{rt}]"
                saved = self.frame.saved(places[j])
                if saved == SIGNED_LR:
                    text = SIGN_EXPR
                elif saved >= OWN:
                    kept = 18 <= rt <= 30 and rt not in old.dirty
                    text = "0#64" if rt == 31 else values.get(rt, text if kept else None)
                    if text is None:
                        raise self.gap(word, f"the tool does not know the value of x{rt} that is stored")
                    self.no_stack_escape(word, text)
                    if size in (1, 2, 4):
                        low, why = self.low(text, 8 * size)
                        self.spilled[OWN + places[j]] = low
                        letter = {4: "w", 2: "h", 1: "b"}[size]
                        if rt == 31:
                            parts.append("rfl" if two else "((Sail.BitVec.castWidth_eq _).trans rfl)")
                        else:
                            read = "WriteGen.half_w" if two else f"{MOVED if letter == 'b' else ''}data_{letter}"
                            parts.append(f"(({read} _ {rt} (by decide) src{word}_{j}).trans ({why}))")
                    else:
                        self.spilled[OWN + places[j]] = text
                if rt != 31:
                    lines.append(f"have src{word}_{j} : {pre}.g[{rt}] = {text} := {self.read(i, rt)}")
            if size == 4 and two:
                whole = f"(d := IsaWitness.Release.Export.KitStp.stpLEW (IsaWitness.Forms.Impl.LdstKit.storeData 32 {lanes[0]} (IsaWitness.Release.Export.KitL1.onGpr {pre}.g)) (IsaWitness.Forms.Impl.LdstKit.storeData 32 {lanes[1]} (IsaWitness.Release.Export.KitL1.onGpr {pre}.g)))"
                lines.append(f"have acc{word} := Now.pushTwoW {given} rfl (by decide) (by decide) rfl {whole} (WriteGen.two_w {parts[0]} {parts[1]})")
            elif size in (1, 2, 4):
                suf = {4: "W", 2: "H", 1: "B"}[size]
                whole = f"(d := Sail.BitVec.castWidth (IsaWitness.Forms.Impl.LdstKit.storeData {8 * size} {lanes[0]} (IsaWitness.Release.Export.KitL1.onGpr {pre}.g)))"
                lines.append(f"have acc{word} := Now.push{suf} {given} (by decide) (by decide) rfl {whole} {parts[0]}")
            elif two:
                whole = f"(d := IsaWitness.Release.Export.KitStp.stpLE (IsaWitness.Forms.Impl.LdstKit.storeData 64 {lanes[0]} (IsaWitness.Release.Export.KitL1.onGpr {pre}.g)) (IsaWitness.Forms.Impl.LdstKit.storeData 64 {lanes[1]} (IsaWitness.Release.Export.KitL1.onGpr {pre}.g)))"
                data = " ".join("rfl" if rt == 31 else f"((IsaWitness.Release.Export.Entry.CallSafety.Claim.Memory.stored_x _ {rt} (by decide)).trans src{word}_{j})" for j, rt in enumerate(lanes))
                lines.append(f"have acc{word} := Now.pushTwo (al := {al}) {given} rfl (by decide) (by decide) (by decide) rfl {whole} (IsaWitness.Release.Export.Entry.CallSafety.Claim.Memory.WriteGen.two_x {data})")
            else:
                whole = f"(d := Sail.BitVec.castWidth (IsaWitness.Forms.Impl.LdstKit.storeData 64 {lanes[0]} (IsaWitness.Release.Export.KitL1.onGpr {pre}.g)))"
                data = "((Sail.BitVec.castWidth_eq _).trans rfl)" if lanes[0] == 31 else f"(data_x _ {lanes[0]} (by decide) src{word}_0)"
                lines.append(f"have acc{word} := Now.push {given} (by decide) (by decide) rfl {whole} {data}")
            lines += [f"have span{word} := acc{word}.1", f"have perm{word} := acc{word}.2.1",
                      f"have now{word} : {self.here_type(post)} := acc{word}.2.2.1",
                      f"have slots{word} : Saves s {N} {self.slot_list(self.frame)} {post}.V := acc{word}.2.2.2",
                      f"have write{i} : {g(i + 1)} = {g(i)} := " + ("saved_regs _ _ _" if row.tag == "stpPre" else f"by rw [path{self.index}.after{word}]")]
            self.now, self.step, self.slots = f"now{word}", i + 1, f"slots{word}"
            result = []
        else:
            at = [next(n for n, slot in enumerate(old.slots) if slot[0] == k + size * j) for j in range(len(lanes))]
            values_ = [self.slot_text(old.slots[n][1]) for n in at]
            # A restored register can itself be an argument inside a snapshot read.
            # Group it here, since grouped() can match the whole outer read.
            held = [atom(x) for x in values_]
            if two:
                if size == 4:
                    lines.append(f"have acc{word} := Now.popTwoW {given} rfl (by decide) {at[0]} {at[1]} rfl rfl")
                else:
                    lines.append(f"have acc{word} := Now.popTwo (al := 8) {given} rfl (by decide) (by decide) {at[0]} {at[1]} rfl rfl")
                self.data[f"lo{word}"], self.data[f"hi{word}"] = held
            else:
                suf = {8: "", 4: "W", 2: "H", 1: "B"}[size]
                lines.append(f"have acc{word} := Now.pop{suf} {given} (by decide) {at[0]} rfl")
                self.data[f"d{word}"] = held[0]
            self.texts[i] = "".join(" " + x for x in held)
            pre, post = snap(i), snap(i + 1)
            lines += [f"have span{word} := acc{word}.1", f"have perm{word} := acc{word}.2"]
            target = g(i)
            if size in (1, 2, 4):
                self.widths.update((x, 8 * size) for x in held)
                held = values_ = [f"(BitVec.setWidth 64 {x})" for x in held]
            for rt, x in zip(lanes, held):
                target = f"({target}.setIfInBounds {rt} {x})"
            ready = "IsaWitness.Release.Export.Entry.CallSafety.Transfer.loadW _ (by decide)" if size in (1, 2, 4) else "Transfer.loadX _"
            proof = "rfl" if two else f"congrArg (fun z => {g(i)}.setIfInBounds {lanes[0]} z) ({ready})"
            lines.append(f"have write{i} : {g(i + 1)} = {target} := {proof}")
            if len(lanes) == 2:
                self.inner[i] = {lanes[0]}
            result = list(zip(lanes, values_))
        if wb is not None:
            lines.append(self.moved(i, word, wb, f"addr{word}" if row.tag.endswith("Pre") else f"FrameSlots.move {sp} (by decide)", snap))
        return lines, result

    def arrived(self, word):
        """The own stack in front of this instruction. A register that got a new value since the last step on the stack no longer holds the
        caller's one: a store of it keeps a value of the function's own."""
        words, frame = self.path.words, self.w.frame[self.path.words[0]]
        for i in words[:words.index(word)]:
            frame = self.w.over(frame, i)
        return changed(self.frame, dirty=frame.dirty, lr_signed=frame.lr_signed)

    def pointer_to_stack_at(self, i, snap, frame):
        now, self.frame = self.frame, frame
        found = self.pointer_to_stack(i, snap)
        self.frame = now
        return found

    def incoming_load(self, i, word, snap, off):
        """Discharge the SP check and give the address proof for the ordinary field rule."""
        name, pre = self.w.incoming.name, snap(i)
        if self.w.stack:
            lines, sp = self.pointer_to_stack(i, snap)
            ok = f"stack_ok c.call.room {sp} (by decide) (by decide)"
            how = f"incomingAddress (s := s) (off := {off}) {sp} (by decide)"
        else:
            lines, sp = self.pointer_to_sp_unframed(i, snap)
            block = name + "Block"
            ok = f"incomingAligned (s := s) (size := {block}.size) (ps := {block}.parts) {sp} c.call.{name}_given.aligned"
            how = f"by change {pre}.sp + _ = s.regs.SP_EL0 - 0#64 + _; rw [{sp}, BitVec.sub_zero]; rfl"
        lines.append(f"have stack{word} : stackOK {pre}.sp 31 := {ok}")
        return lines, how

    # --- loads and stores
    def selected_address(self, i, word, rm, lines, g):
        slot = self.m.indexed
        eq = self.bind(f"ix{word}", f"x{rm}.toNat = Selection.ix.val")
        same = self.bind(f"table{word}", f"m.{slot.table} = m0.{slot.table}", " := by rfl")
        lines.extend([
            f"have off{word} : regOffsetG {rm} 3 3 {g(i)} = BitVec.ofNat 64 (8 * Selection.ix.val) := by",
            f"  have ix : {g(i)}[{rm}] = x{rm} := {self.read(i, rm)}",
            f"  refine (index_offset (rm := {rm}) (k := 3) (by decide) (by decide) rfl ix).trans ?_",
            "  apply BitVec.eq_of_toNat_eq",
            f"  rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, BitVec.toNat_ofNat, {eq}, Nat.mul_comm]",
        ])
        return (["selected"], f"{slot.table}Block.base s + BitVec.ofNat 64 (8 * Selection.ix.val)",
                f"congr_two (fun x y => x + y) base{word} off{word}", f"{slot.table}_selected", f" {same}")

    def indexed_fields(self, i, word, row, thing, start, size, rm, opt, shift, plain_byte, values, pre, lines, swapped, rn):
        """Choose one ordinary field. The rules for a counted field are separate."""
        w, a = self.w.writer, thing.name
        fields = sorted((o, b, f) for f, b, o in thing.struct.fields if o >= start)
        n = len(fields)
        if row.tag.startswith("st"):
            raise self.gap(word, f"an index into the struct {a} cannot be used for a store across named fields")
        if (thing.fill or any((a, f) in self.m.position for _, _, f in fields)
                or row.tag not in ("ldrReg", "ldrhReg", "ldrbReg")):
            raise self.gap(word, f"an index into the struct {a} needs an ordinary unsigned load of a value field")
        if start < 0 or not 2 <= n <= 16 or any(b != size or o != start + j * size for j, (o, b, _) in enumerate(fields)):
            raise self.gap(word, f"an index into the struct {a} needs 2 to 16 consecutive fields of {size} bytes, from offset {start} to the end of the struct")
        value = values.get(rn if swapped else rm)
        if not value or self.pointer(value):
            raise self.gap(word, f"x{rm} is not a known numeric index into {a}")
        v, rule = atom(value), "index_offset"
        if opt != 3:
            ext, rule = ("setWidth", "index_low") if opt == 2 else ("signExtend", "index_signed")
            v = f"(BitVec.{ext} 64 (BitVec.setWidth 32 {v}))"
        base = f"{a}Block.base s" + (f" + {start}#64" if start else "")
        if swapped:
            lines += [f"have index{word} : {pre}.g[{rm}] = {base} := {self.read(i, rm)}",
                      f"have off{word} : IsaWitness.Release.Export.KitL1.rd64G {rm} {pre}.g = {base} := (WordResult.read64 (g := {pre}.g) {rm} (by decide)).trans index{word}"]
        elif plain_byte:
            lines += [f"have index{word} : {pre}.g[{rm}] = {v} := {self.read(i, rm)}",
                      f"have off{word} : IsaWitness.Release.Export.KitL1.rd64G {rm} {pre}.g = {v} <<< (0 : Nat) := ((WordResult.read64 (g := {pre}.g) {rm} (by decide)).trans index{word}).trans (BitVec.shiftLeft_zero _).symm"]
        else:
            lines.append(f"have off{word} : regOffsetG {rm} {opt} {shift} {pre}.g = {v} <<< ({shift} : Nat) := {rule} (rm := {rm}) (k := {shift}) (by decide) (by decide) rfl ({self.read(i, rm)})")
        stride = 1 if shift else size
        def index(x):
            return f"{x}.toNat" if stride == 1 else f"({x}.toNat / {size})"
        def bound(x):
            return ("" if stride == 1 else f"{size} ∣ {x}.toNat ∧ ") + f"{index(x)} < {n}"
        key = f"fields_{a}_{start}_{shift}"
        if key not in w.part_rules:
            fill = f" {w.fill_implicit()}" if w.fills else ""
            hyp = f" {{y : {thing.struct.name}}} (some_ : m.{a} = some y)" if thing.null else ""
            y = "y" if thing.null else f"m.{a}"
            xs = "[" + ", ".join(f"{y}.{self.w.name(f)}" for _, _, f in fields) + "]"
            choices = " ∨ ".join(f"v.toNat = {j * stride}" for j in range(n))
            cases = " | ".join("e" for _ in fields)
            branches = []
            for j, (_, _, f) in enumerate(fields):
                branches += [f"  · have eq : v = {j * stride}#64 := BitVec.eq_of_toNat_eq e",
                             "    subst v",
                             f"    exact load_{a}_{f} call now{' some_' if thing.null else ''} at_"]
            assoc = "  rw [BitVec.add_assoc] at at_\n" if start else ""
            w.part_rules["fields_get"] = """theorem fields_get {α : Type} (xs : List α) (d : α) (i : Nat) (h : i < xs.length) :
    xs.getD i d = xs[i] := by simp [List.getD, h]"""
            w.part_rules[key] = f"""theorem load_{key} (call : Call E s m0){fill} (now : {w.here()}){hyp} (v : BitVec 64) {{p : BitVec 64}}
    (at_ : p = {base} + (v <<< ({shift} : Nat))) (hi : {bound("v")}) :
    SpanAt (InAreas (touched s m0)) p {size} {size} ∧ ReadOK s V p {size} ({xs}.getD {index("v")} 0) := by
{assoc}  have choices : {choices} := by omega
  rcases choices with {cases}
{chr(10).join(branches)}"""
        raw = "([" + ", ".join(self.cur[a, f] for _, _, f in fields) + f"].getD {index(v)} 0)"
        return (f"{base} + ({v} <<< ({shift} : Nat))", key, self.exists(thing) + f" {v}",
                self.bind(f"in{word}", bound(v)), raw)

    def load(self, i, word, row, step, values, snap, g, base):
        rn, size, lanes, off, wb = step.access
        lanes = lanes if isinstance(lanes, tuple) else (lanes,)
        store = row.tag.startswith("st")
        self.texts += [""] * (i + 1 - len(self.texts))
        if rn == 31 and word in getattr(self.w.writer, "loose", ()):
            raise self.gap(word, "--any-address for the stack is not supported")
        incoming = self.w.incoming_offset(self.frame, word) if rn == 31 else None
        if rn == 31 and incoming is None:
            if not self.w.stack:
                raise self.gap(word, "a load or a store on the function's own stack. Say in the description how many bytes its caller lends it: "
                                     "`stack 32` behind the result, a multiple of 16")
            return self.own(i, word, row, step, values, snap, g)
        by_index = self.indexed.get(values.get(rn, ""))
        where, far = by_index[0] if by_index else pointer(values.get(rn, "")), None
        if incoming is not None:
            where = ("base", self.w.incoming.name, incoming - off)
        elif (self.m.constants or self.m.variables) and off is not None and wb is None and (start := self.number(values.get(rn, ""))) is not None:
            far = self.in_table(start + off)        # adrp, and the rest of the address in the load itself
            where = far and ("pos", far[0], str(far[1]))
            if where is None and self.m.variables:
                from tools.open_door import memory_variables
                where = memory_variables.in_var(self.w.writer, start + off)
        # GCC adds a byte index to a wider table's base, then supplies the
        # distance to the byte table in LDRB. Only the fixed part selects it.
        byte_addr = None
        if where is None and self.m.constants and row.tag == "ldrbU":
            add = re.fullmatch(r"(\((\w+)At (?:base )?0\)) \+ ([xv]\d+)", self.seen(values.get(rn, "")))
            if add and self.w.writer.thing(add[2] + "'").size > 1:
                other = self.in_table(self.number(add[1]) + off)
                if other and self.w.writer.thing(other[0]).size == 1:
                    at = ("pos", other[0], str(other[1]))
                    text, proof = self.scaled(at, add[3], 0)
                    where = pointer(text)
                    delta = f"BitVec.ofInt 64 ({off})"
                    eq = self.file_offset() if self.m.anywhere else "decide +kernel"
                    byte_addr = (f"(congrArg (fun z => z + {delta}) base{word}).trans (by "
                                 f"change {add[1]} + {add[3]} + {delta} = _; "
                                 f"rw [BitVec.add_assoc, BitVec.add_comm {add[3]}, ← BitVec.add_assoc, "
                                 f"show {add[1]} + {delta} = {self.pos(at[1], at[2])} by {eq}]; exact {proof})")
        swapped = False         # gcc writes ldrb w0, [index, address], too: for bytes it is the same sum
        if where is None and row.tag == "ldrbReg" and row.fields[-4:-2] == (3, 0):
            where = pointer(values.get(row.fields[-5], ""))
            swapped = where is not None
        if where is None:
            raise self.gap(word, f"the address comes from x{rn} = {values.get(rn, '?')}. The memory line names nothing at this address")
        if where[0] == "stack":
            raise self.gap(word, f"a load or store through a copy of the stack pointer (x{rn}) is not supported yet")
        pre, post = snap(i), snap(i + 1)
        whole, moved = size * len(lanes), wb is not None
        if len(lanes) == 2:
            start = f"(baseOf {pre}.g {pre}.sp {rn})"
            address = start if row.tag.endswith("Post") else f"({start} + BitVec.ofInt 64 ({off}))"
        else:
            address = f"({loop_memory.effective(row, pre, frame=loop_memory.OPEN_FRAME)})"
        lines = self.bring(i, snap)
        if incoming is None:
            lines += [f"have base{word} : {g(i)}[{rn}] = {values[rn]} := {base}"]
        else:
            alignment, incoming_addr = self.incoming_load(i, word, snap, incoming)
            lines += alignment
        selected = self.m.indexed and where[0] == "base" and where[1] == self.m.indexed.table
        if selected and store:
            raise self.gap(word, "a write to the pointer table could change the selected target")
        after = off is not None and row.tag.endswith("Post")
        if off is None:
            rm, opt, shift = row.fields[-5:-2]
            shift = shift and size.bit_length() - 1
            if selected:
                if (row.tag != "ldrReg" or where[2] or size != 8 or opt != 3 or shift != 3
                        or rm != self.m.indexed.reg or values.get(rm) != f"x{rm}" or self.path.words[0]):
                    raise self.gap(word, "use the original U64 index scaled by 8 from the start of the pointer table")
            if opt not in (2, 3, 6) or rm == 31 or row.tag not in ("ldrReg", "ldrhReg", "ldrbReg", "ldrswReg", "ldrshReg", "ldrsbReg", "strReg", "strhReg", "strbReg"):
                raise self.gap(word, "a load or a store with this kind of index register. Only ldr, ldrh, ldrb, ldrsw, ldrsh, ldrsb, str, strh and strb are supported yet, with an index of 64 bits or of 32 bits (uxtw, sxtw)")
            plain_byte = row.tag in ("ldrbReg", "strbReg") and (opt, row.fields[-3]) == (3, 0) and lanes[0] != 31       # its address has the register itself, not an extended one
        thing = self.w.writer.thing(where[1])
        if where[1][-1] == "'" and (store or len(lanes) == 2):
            raise self.gap(word, f"a store into {thing.name}, a constant" if store else f"a load of two entries of {thing.name} at once. That is not supported yet")
        if where[1][-1] == "'" and row.tag.startswith(("ldrs", "ldurs")):
            raise self.gap(word, f"a load that keeps the sign, from {thing.name}, a constant. That is not supported yet")
        # Which field or element is it?
        in_proof = parts = None
        count = len(lanes)
        loose = word in getattr(self.w.writer, "loose", ())
        align = 1 if loose else size
        hint = (f" Give --any-address {word} to listing, paths and memory." if row.tag in listing.ANY_ADDRESS and not store
                else " --any-address does not support this instruction.")
        if loose and store:         # listing and paths can do it. The rules here ask for the alignment of a store.
            raise self.gap(word, "--any-address for a store is not supported by memory yet")
        if loose and (thing in self.m.constants or thing.fill or selected or where[0].startswith("var_")):
            raise self.gap(word, "--any-address for a constant, a variable, an output area or a table of pointers is not supported")
        inner = choice = None
        if selected and off is None:
            fields, target, how, rule, extra = self.selected_address(i, word, rm, lines, g)
        elif where[0] in ("var_scalar", "var_struct", "var_array"):
            from tools.open_door import memory_variables
            target, how, rule, fields, extra, x = memory_variables.resolve_var_load(self, word, where, thing, off, size, lanes, store)
            a = where[1]
        elif where[0] == "base" and off is None and not thing.struct.counts:
            if by_index:
                raise self.gap(word, "unsupported computed struct base")
            target, rule, extra, in_proof, choice = self.indexed_fields(
                i, word, row, thing, where[2], size, rm, opt, shift, plain_byte, values, pre, lines, swapped, rn)
            how = f"congr_two (fun x y => x + y) base{word} off{word}"
            if swapped:
                how = f"({how}).trans ((BitVec.add_comm _ _).trans (congrArg (fun z => _ + z) (BitVec.shiftLeft_zero _).symm))"
        elif where[0] == "base" and (by_index or off is None):
            if moved or len(lanes) != 1 or (store and not thing.writes) or swapped or (by_index and off is None):
                raise self.gap(word, "unsupported access to an array inside a struct")
            a = thing.name
            total = where[2] + (off or 0)
            field = next((f for f, b, o in thing.struct.fields if b == size and o == total and f in thing.struct.counts), None)
            if not field:
                raise self.gap(word, f"no array field of {size}-byte elements starts at offset {total} in {a}")
            if by_index:
                _, scale, inner = by_index
                if scale != size:
                    raise self.gap(word, f"the index counts {scale} bytes but {a}.{field} has elements of {size} bytes")
                how = f"by rw [show baseOf {pre}.g {pre}.sp {rn} = {values[rn]} from base{word}, BitVec.add_assoc, BitVec.add_comm (BitVec.ofNat 64 ({size} * {inner})), BitVec.ofNat_add] <;> rfl"
            else:
                number = values.get(rm)
                if not number or opt != 3 or 1 << shift != size or pointer(number):
                    raise self.gap(word, f"the index must count whole elements of {a}.{field}")
                inner = f"{atom(number)}.toNat"
                if plain_byte:
                    lines += [f"have index{word} : {pre}.g[{rm}] = {number} := {self.read(i, rm)}",
                              f"have off{word} : IsaWitness.Release.Export.KitL1.rd64G {rm} {pre}.g = {number} := (WordResult.read64 (g := {pre}.g) {rm} (by decide)).trans index{word}"]
                    step = f"(BitVec.shiftLeft_zero {atom(number)}).symm.trans (fieldShift _ 0)"
                else:
                    lines.append(f"have off{word} : regOffsetG {rm} {opt} {shift} {pre}.g = {number} <<< ({shift} : Nat) := index_offset (rm := {rm}) (k := {shift}) (by decide) (by decide) rfl ({self.read(i, rm)})")
                    step = f"fieldShift {atom(number)} {shift}"
                how = f"(congr_two (fun x y => x + y) base{word} (off{word}.trans ({step}))).trans (by rw [BitVec.ofNat_add, ← BitVec.add_assoc]" + (" <;> rfl)" if total else " <;> simp)")
            fields, rule = [field], f"{a}_{field}"
            target = f"{a}Block.base s + BitVec.ofNat 64 ({total} + {size} * {inner})"
            extra = f" (i := {inner})"
            in_proof = self.bind(f"in{word}", f"{inner} < {thing.struct.counts[field]}")
        elif where[0] == "base":
            total = where[2] + (0 if after else off)
            if any(f in thing.struct.counts and o < total + whole and total < o + b * thing.struct.counts[f] for f, b, o in thing.struct.fields):
                raise self.gap(word, "an array inside a struct needs a whole element at an index")
            try:
                hit = memory_parts.field_parts(thing.struct.fields, total, size, len(lanes))
            except ValueError as e:
                raise self.gap(word, f"bytes {total} to {total+whole-1} of {thing.name} are not one field of the struct line: {e}")
            fields = [lane[0].field for lane in hit]
            if any(len(lane) != 1 or lane[0].width != size for lane in hit):
                if self.w.fills or thing.null or any((thing.name, p.field) in self.m.position for lane in hit for p in lane):
                    raise self.gap(word, f"bytes {total} to {total+whole-1} of {thing.name} are not one field of the struct line; parts with output areas, nullable structs or positions are not supported")
                if store and (not thing.writes or len(lanes) != 1):
                    raise self.gap(word, "a store of parts needs one register and a writable struct")
                parts = hit
            if thing.struct.align % align or total % align:
                raise self.gap(word, f"bytes {total} to {total+whole-1} of {thing.name} need alignment {align}, but the struct gives {thing.struct.align} at offset 0.{hint}")
            target = f"{thing.name}Block.base s + BitVec.ofNat 64 {total}"
            how = f"congrArg (fun z => z + BitVec.ofInt 64 ({off})) base{word}"
            if where[2]:
                how = f"({how}).trans (BitVec.add_assoc _ _ _)"
            if after:
                how = f"base{word}" if where[2] else f"base{word}.trans (BitVec.add_zero _).symm"
            if incoming is not None:
                how = incoming_addr
            rule = "_".join([thing.name, *fields])
            if parts:
                rule = memory_parts.struct_rule(self.w.writer, thing, parts, total, size, align, store)
            extra = self.exists(thing)
        else:
            a, x = where[1], where[2]
            base_back = where[3] if where[0] == "back" else 0
            if not store and not a.endswith("'") and thing.length[0] == "until" and whole > thing.size:
                raise self.gap(word, f"a load wider than one element of {a} with `until` is not supported")
            if thing.size != size:
                reason = f"{size} bytes at a time from {a}, whose elements have {thing.size}."
                if a.endswith("'") or size < thing.size or off is None or off < 0 or base_back or self.w.fills:
                    raise self.gap(word, reason + " That is not supported yet")
                count = whole // thing.size
                if len(thing.length) == 1 and x.isdigit():
                    start = int(x) * thing.size + (0 if after else off)
                    if start + whole > thing.size * thing.length[0]:
                        raise self.gap(word, f"bytes {start} to {start+whole-1} go past the end of {a}")
                if not loose:
                    raise self.gap(word, reason + f" The access needs alignment {size}, but the array gives {thing.size}.{hint}")
            if off is None:
                number, rule, short = values.get(rm, ""), "index_offset", ""
                if number and opt != 3:         # the low half of the register counts, made longer with zeros or with its sign
                    widen = "setWidth" if opt == 2 else "signExtend"
                    half = next((n for n, w in self.widths.items() if w == 32 and number == f"(BitVec.setWidth 64 {n})"), None)
                    if half:
                        short = f".trans (congrArg (fun z => (BitVec.{widen} 64 z) <<< ({shift} : Nat)) (narrow32 {atom(half)}))"
                    number = f"(BitVec.{widen} 64 {half or f'(BitVec.setWidth 32 {atom(number)})'})"
                    rule = "index_low" if opt == 2 else "index_signed"
                found = self.scaled(where, values[rn] if swapped else number, shift)
                in_bytes = found is None and opt == 3 and not shift and size > 1 and number and not pointer(number) and self.whole(a)
                if found is None and not in_bytes:
                    raise self.gap(word, f"x{rn if swapped else rm} = {values.get(rn if swapped else rm, '?')} does not count whole elements of {a}")
                zero = "" if shift else ".trans (BitVec.shiftLeft_zero _)"
                if plain_byte:
                    lines += [f"have index{word} : {pre}.g[{rm}] = {number} := {self.read(i, rm)}",
                              f"have off{word} : IsaWitness.Release.Export.KitL1.rd64G {rm} {pre}.g = {number} := (WordResult.read64 (g := {pre}.g) {rm} (by decide)).trans index{word}"]
                else:
                    off_p = f"({rule} (rm := {rm}) (k := {shift}) (by decide) (by decide) rfl ({self.read(i, rm)}))"
                    off_p = f"({off_p}{short})" if short and zero else f"{off_p}{short}"
                    lines.append(f"have off{word} : regOffsetG {rm} {opt} {shift} {pre}.g = {number}{f' <<< ({shift} : Nat)' if shift else ''} := {off_p}{zero}")
                if in_bytes:                    # a counter that counts bytes
                    self.w.writer.uses_items = True
                    j = f"{atom(number)}.toNat / {size}" if x == "0" else f"{x} + {atom(number)}.toNat / {size}"
                    if base_back:
                        in_proof, div, ge = self.inside_bytes_back(word, a, j, size, number, base_back)
                    else:
                        in_proof, div = self.inside_bytes(word, a, j, size, number)
                    arr = self.array_expr(a)
                    turned = f"itemAt_add_bytes s {arr} {atom(x)} {atom(number)} {div}"
                    if x == "0":
                        turned = f"({turned}).trans (congrArg (itemAt s {arr}) (Nat.zero_add _))"
                    if base_back:
                        turned = f"itemAt_back_add_index s {arr} ({turned})"
                    how = f"(congr_two (fun x y => x + y) base{word} off{word}).trans ({turned})"
                    x = j
                    if base_back:
                        how = f"({how}).trans (itemAt_sub s {arr} {atom(j)} {base_back} {ge})"
                        x = f"{j} - {base_back}"
                else:
                    arr = self.array_expr(a)
                    turned = f"(BitVec.add_comm _ _).trans ({found[1]})" if swapped else found[1]
                    res = pointer(found[0])
                    x, how = res[2], f"(congr_two (fun x y => x + y) base{word} off{word}).trans ({turned})"
                    if res[0] == "back":
                        self.w.writer.uses_items = True
                        in_proof, ge = self.inside_back(word, a, x, res[3], len(lanes) - 1)
                        how = f"({how}).trans (itemAt_sub s {arr} {atom(x)} {res[3]} {ge})"
                        x = f"{x} - {res[3]}"
            elif after:
                if base_back:
                    self.w.writer.uses_items = True
                    in_proof, ge = self.inside_back(word, a, x, base_back, len(lanes) - 1)
                    how = f"base{word}.trans (itemAt_sub s {self.array_expr(a)} {atom(x)} {base_back} {ge})"
                    x = f"{x} - {base_back}"
                else:
                    how = f"base{word}"
            elif byte_addr:
                how = byte_addr
            elif far:
                eq = self.file_offset() if self.m.anywhere else "decide +kernel"
                how = f"(congrArg (fun z => z + BitVec.ofInt 64 ({off})) base{word}).trans (by {eq})"
            else:
                other = (a[-1] == "'" and (off < 0 or off >= len(self.w.writer.bytes[thing.name][1]))
                         and self.in_table(self.w.writer.bytes[thing.name][0] + off))
                if other and self.w.writer.thing(other[0]).size == size:
                    src = thing.name
                    eq = self.file_offset() if self.m.anywhere else "decide +kernel"
                    a, thing = other[0], self.w.writer.thing(other[0])
                    if other[1] == 0:
                        how = f"(congrArg (fun z => z + BitVec.ofInt 64 ({off})) base{word}).trans (entryAt_shift_table {self.table_base} {src}_ {thing.name}_ {size} {atom(x)} (BitVec.ofInt 64 ({off})) (by {eq}))"
                    else:
                        how = f"(congrArg (fun z => z + BitVec.ofInt 64 ({off})) base{word}).trans (entryAt_other {self.table_base} {src}_ {thing.name}_ {size} {atom(x)} {other[1]} (BitVec.ofInt 64 ({off})) (by {eq}))"
                        x = plus(x, other[1])
                else:
                    if off % size:
                        raise self.gap(word, f"{off} bytes behind an element of {a} is not the start of an element")
                    if off < 0 and not self.whole(a):
                        raise self.gap(word, "an address in front of the one in the register. That is not supported yet")
                    if a[-1] == "'" and off >= len(self.w.writer.bytes[thing.name][1]):
                        raise self.gap(word, f"a load {off} bytes behind the start of {thing.name}, which has {len(self.w.writer.bytes[thing.name][1])} bytes")
                    delta = off // thing.size
                    net = delta - base_back
                    if not base_back and net >= 0:
                        how = f"(congrArg (fun z => z + BitVec.ofInt 64 ({off})) base{word}).trans ({self.item(a)[0]}_add {self.item(a)[1]} {atom(x)} {delta})"
                        x = plus(x, delta)
                    elif not base_back:
                        self.w.writer.uses_items = True
                        k = -net
                        in_proof, ge = self.inside_back(word, a, x, k, len(lanes) - 1)
                        how = f"(congrArg (fun z => z + BitVec.ofInt 64 ({off})) base{word}).trans (itemAt_add_neg_eq s {self.array_expr(a)} {atom(x)} {k} {ge})"
                        x = f"{x} - {k}"
                    else:
                        self.w.writer.uses_items = True
                        arr = self.array_expr(a)
                        step = f"congrArg (fun z => z + BitVec.ofInt 64 ({off})) base{word}"
                        if net == 0:
                            how = f"({step}).trans (itemAt_back_add_zero s {arr} {atom(x)} {base_back} (BitVec.ofInt 64 ({off})) (by decide))"
                        elif net > 0:
                            how = f"({step}).trans (itemAt_back_add_pos s {arr} {atom(x)} {base_back} {net} (BitVec.ofInt 64 ({off})) (by decide))"
                            x = plus(x, net)
                        else:
                            k = -net
                            in_proof, ge = self.inside_back(word, a, x, k, len(lanes) - 1)
                            how = f"(({step}).trans (itemAt_back_add_neg s {arr} {atom(x)} {base_back} {k} (BitVec.ofInt 64 ({off})) (by decide))).trans (itemAt_sub s {arr} {atom(x)} {k} {ge})"
                            x = f"{x} - {k}"
            target, fields = self.pos(a, x)[1:-1], None
            rule = thing.name + ("_two" if len(lanes) == 2 else "")
            if count != len(lanes):
                rule = memory_parts.array_rule(self.w.writer, thing, size, len(lanes))
            extra = ""
        lines.append(f"have addr{word} : {address} = {target} := {how}")
        call = f"c.call {self.now}{extra} (p := {address}) addr{word}"
        indexed = where[0] not in ("base", "var_scalar", "var_struct")
        if inner is not None or choice is not None:
            call += " " + in_proof
        fill_found = None
        if not store and indexed and getattr(thing, "fill", False):
            if self.w.writer.is_prefix(thing):
                if len(thing.length) != 1:
                    raise self.gap(word, f"cannot load from {thing.name}: {thing.name} is an outArray whose length is not fixed (filled by a loop, write-only); loading from it is not supported")
                raise self.gap(word, f"cannot load from {thing.name}: {thing.name} is an outArray filled by a loop (write-only); loading from it is not supported")
            if not x.isdigit():
                raise self.gap(word, f"cannot load from {thing.name}: {thing.name} is an outArray (write-only, no read permission) and element {thing.name}[{x}] is not a constant index known to be written on every way before this load")
            ix, nf = int(x), thing.length[0]
            if ix + len(lanes) - 1 >= nf:
                raise self.gap(word, f"a load of element {ix + len(lanes) - 1} of outArray {thing.name}, which has {nf} elements")
            fill_found = []
            for j in range(len(lanes)):
                found = next(((idx, val) for idx, (eidx, val) in enumerate(self.ws[thing.name]) if eidx == ix + j), None)
                if found is None:
                    raise self.gap(word, f"cannot load from {thing.name}: {thing.name} is an outArray (write-only, no read permission) and element {thing.name}[{ix + j}] is not written on every way before this load")
                fill_found.append(found)
            if self.w.kinds_done:
                self.w.writer.fill_loads.add(("array_two" if len(lanes) == 2 else "array", thing.name))
        if indexed:
            if store and self.w.writer.is_prefix(thing):
                if len(lanes) == 2:
                    raise self.gap(word, f"a pair store (stp) into loop-filled outArray {thing.name} is not supported; only a loop writing one element after the other from 0 is supported")
                call += " " + self.prefix_at_end(word, thing, x) + " " + self.inside(word, a, x, 0)
            else:
                call += " " + (in_proof or self.inside(word, a, x, count - 1))
        result = []
        if store:
            lines += self.store(i, word, row, size, lanes, thing, fields, where, rule, call, values, post, pre, x if indexed else None, 0 if after else off, parts, inner)
            target = g(i)
        else:
            if where[0] == "base" and thing.fill:
                fill_found = []
                for j, fname in enumerate(fields):
                    foff = total + size * j
                    found = next(((idx, val) for idx, (o, sz, _, val) in enumerate(self.ws[thing.name]) if o == foff and sz == size), None)
                    if found is None:
                        raise self.gap(word, f"cannot load {thing.name}.{fname}: {thing.name} is an outStruct (write-only, no read permission) and field {thing.name}.{fname} is not written on every way before this load")
                    fill_found.append(found)
                if self.w.kinds_done:
                    key = ("struct_two", thing.name, fields[0], fields[1]) if len(lanes) == 2 else ("struct", thing.name, fields[0])
                    self.w.writer.fill_loads.add(key)
            if fill_found is not None:
                call += " " + " ".join(f"{idx} rfl" for idx, _ in fill_found)
            sign_bits = (64 if size == 4 or row.fields[0] == 0 else 32) if row.tag in loop_memory.SIGNED else 0
            if self.m.anywhere and thing in self.m.constants:
                call = "c.page c.lowBase " + call
            lines.append(f"have acc{word} := load_{rule} {call}")
            raws, nice, proofs = [], [], []
            for j, rt in enumerate(lanes):
                if choice is not None:
                    raw, text, proof = self.shown(choice, size, sign_bits)
                elif inner is not None:
                    raw = f"({atom(self.cur[thing.name, fields[0]])}.getD {inner} 0)"
                    raw, text, proof = self.shown(raw, size, sign_bits)
                elif parts:
                    raw = memory_parts.fields_value(parts[j], lambda f: atom(self.cur[thing.name, f]))
                    raw, text, proof = self.shown(raw, size, sign_bits)
                elif count != len(lanes):
                    each = size // thing.size
                    raw = memory_parts.elements_value(atom(self.cur[a]), plus(x, j * each), each, thing.size)
                    raw, text, proof = self.shown(raw, size, sign_bits)
                else:
                    raw, text, proof = (self.shown(atom(fill_found[j][1]), size, sign_bits) if fill_found is not None else
                                    self.value(word, thing, fields[j] if fields else None, plus(x, j) if indexed else None, size, sign_bits))
                raws.append(raw)
                nice.append(text)
                proofs.append(proof)
            data = raws[0] if len(lanes) == 1 else f"({'IsaWitness.Release.Export.SvebM1b.pair16' if size == 8 else 'Pair32.pair8'} {raws[0]} {raws[1]})"
            self.texts[i] = "".join(" " + r for r in raws)
            for name, raw in zip([f"d{word}"] if len(lanes) == 1 else [f"lo{word}", f"hi{word}"], raws):
                self.data[name] = raw
            pre, post = snap(i), snap(i + 1)
            span = f"acc{word}.1"
            if loose and not parts and count == len(lanes):
                span = f"(show SpanAt _ _ _ 1 from ⟨{span}.low, Nat.mod_one _, {span}.covers⟩)"
            lines += [f"have span{word} := {span}", f"have perm{word} : ReadOK s {pre}.V {address} {whole} {data} := acc{word}.2"]
            result = list(zip(lanes, nice))
            target = g(i)
        # The registers behind it.
        steps = []
        if not store:
            if len(lanes) == 2:
                for rt, text in result:
                    target = f"({target}.setIfInBounds {rt} {text})"
                old = g(i)
                step_ = ("rfl" if all(p == "rfl" for p in proofs) else
                         f"congr_two (fun x y => ({old}.setIfInBounds {lanes[0]} x).setIfInBounds {lanes[1]} y) ({proofs[0]}) ({proofs[1]})")
            else:
                (rt, text), = result
                target = f"({target}.setIfInBounds {rt} {text})"
                if sign_bits == 64:
                    ready = "Transfer.loadSX _ (by decide)"
                elif sign_bits == 32:
                    ready = "Transfer.loadSW _ (by decide)"
                else:
                    ready = "Transfer.loadX _" if size == 8 else "IsaWitness.Release.Export.Entry.CallSafety.Transfer.loadW _ (by decide)"
                if proofs[0] != "rfl":
                    ready = f"({ready}).trans ({proofs[0]})"
                step_ = f"congrArg (fun z => {g(i)}.setIfInBounds {rt} z) ({ready})"
            steps = [step_]
        if moved:
            steps, target, result = self.move(word, row, where, thing, rn, wb, x if where[0] != "base" else None, steps, target, result, g(i), store, lanes)
        if len(result) > 1:
            self.inner[i] = {r for r, _ in result[:-1]}
        lines.append(f"have write{i} : {snap(i + 1)}.g = {target} := {steps[0] if steps else f'by rw [path{self.index}.after{word}]'}")
        return lines, result

    def move(self, word, row, where, thing, rn, wb, x, steps, target, result, g, store, lanes):
        """The address register behind a load or a store that moves it."""
        if not store and len(lanes) == 2 and where[0] == "base":
            offset = where[2] + wb
            text = block_address(thing.name, offset)
            proof = f"congrArg (fun z => z + BitVec.ofInt 64 ({wb})) base{word}"
            if where[2]:
                proof = f"({proof}).trans (BitVec.add_assoc _ _ _)"
            if not offset:
                proof = f"({proof}).trans (BitVec.add_zero _)"
            return self.pair_move(rn, text, proof, steps, target, result)
        if where[0] not in ("pos", "back") or wb % thing.size or (wb < 0 and not self.whole(where[1])):
            raise self.gap(word, f"the address in x{rn} moves by {wb} bytes. Only whole elements of an array are supported, and backwards only in an array of the caller's that may be read")
        arr = self.array_expr(where[1])
        if where[0] == "pos" and wb >= 0:
            n = wb // thing.size
            text = self.pos(where[1], plus(where[2], n))
            proof = f"(congrArg (fun z => z + BitVec.ofInt 64 ({wb})) base{word}).trans ({self.item(where[1])[0]}_add {self.item(where[1])[1]} {atom(where[2])} {n})"
        elif row.tag.endswith("Pre"):
            text = self.pos(where[1], x)
            proof = f"addr{word}"
        elif wb >= 0:
            n = wb // thing.size
            text = self.pos(where[1], plus(x, n))
            proof = f"(congrArg (fun z => z + BitVec.ofInt 64 ({wb})) addr{word}).trans (itemAt_add s {arr} {atom(x)} {n})"
        else:
            self.w.writer.uses_items = True
            k = (-wb) // thing.size
            text = self.pos(where[1], x, k)
            proof = f"(congrArg (fun z => z + BitVec.ofInt 64 ({wb})) addr{word}).trans (itemAt_add_neg s {arr} {atom(x)} {k})"
        if store:
            return [f"congrArg (fun z => {g}.setIfInBounds {rn} z) ({proof})"], f"({g}.setIfInBounds {rn} {text})", [(rn, text)]
        if len(lanes) == 2:
            return self.pair_move(rn, text, proof, steps, target, result)
        (rt, value), = result
        first = re.fullmatch(r"congrArg \(fun z => .*?\) \((.*)\)", steps[0], re.S)
        inner = steps[0].split(" z) ", 1)[1]
        assert first and inner
        both = f"congr_two (fun x y => ({g}.setIfInBounds {rt} x).setIfInBounds {rn} y) {inner} ({proof})"
        return [both], f"(({g}.setIfInBounds {rt} {value}).setIfInBounds {rn} {text})", [(rt, value), (rn, text)]

    def pair_move(self, rn, text, proof, steps, target, result):
        # Paths writes both lanes first and the address last.
        both = f"congr_two (fun (r : Vector (BitVec 64) 31) z => r.setIfInBounds {rn} z) ({steps[0]}) ({proof})"
        return [both], f"({target}.setIfInBounds {rn} {text})", result + [(rn, text)]

    def value(self, word, thing, f, x, size, sign_bits=0):
        """What a load gives: as the memory says it, as the register shows it, and why both are the same."""
        if self.m.indexed and thing.name == self.m.indexed.table and f == "selected":
            base = f"({self.m.indexed.target}Block.base s)"
            return base, base, "rfl"
        if getattr(thing, "var_scalar", False):
            raw = atom(self.cur[thing.name])
        elif f is None:
            a = thing.name
            if thing in self.m.constants:
                raw = f"{a} {atom(x)}"
            else:
                now = self.cur[a]
                def _tail(t):
                    return t.rsplit(" ∧ ", 1)[1] if " ∧ " in t else t
                name = next(n for n, t in self.known.items() if _tail(t).startswith(f"{x} < m.{a}.") or _tail(t).startswith(f"{plus(x, 1)} < m.{a}."))
                conj = " ∧ " in self.known[name]
                exact = _tail(self.known[name]).startswith(f"{x} < ")
                pf = f"{name}.2" if conj else name
                raw = (f"{now}[{x}]" if a not in self.changed and exact else
                       f"{atom(now)}[{x}]'(by {'simpa using' if exact else 'have h := ' + pf + '; simp;'} {pf if exact else 'omega'})")
            raw = f"({raw})"
        else:
            a = self.w.writer.m.position.get((thing.name, f))
            raw = position(a, self.cur[thing.name, f]) if a else atom(self.cur[thing.name, f])
            if a:
                return raw, raw, "rfl"
            to = next((t for t in self.w.writer.all if t.of == (thing.name, f)), None)
            if to:
                if (thing.name, f) in self.changed:
                    raise self.gap(word, f"{thing.name}.{f} is the address of {to.name}, and the function has written to it. That is not supported yet")
                if thing.null:
                    same = self.bind(f"ptr_{to.name}", f"∀ y0, m0.{thing.name} = some y0 → y_{thing.name}.{self.w.name(f)} = y0.{self.w.name(f)}", " := by simp_all")
                    was = f"({thing.name}_there {self.now}{self.exists(thing)}).choose_spec"
                    return raw, f"({to.name}Block.base s)" if to.struct else position(to.name, "0"), f"({same} _ {was}).trans (c.call.{to.name}_at {was})"
                same = self.bind(f"ptr_{to.name}", f"m.{thing.name}.{self.w.name(f)} = m0.{thing.name}.{self.w.name(f)}", " := by rfl")
                return raw, f"({to.name}Block.base s)" if to.struct else position(to.name, "0"), f"{same}.trans c.call.{to.name}_at"
        return self.shown(raw, size, sign_bits)

    def shown(self, raw, size, sign_bits):
        """The loaded value `raw` of `size` bytes, as it stands in the register afterwards."""
        if size == 8:
            return raw, raw, "rfl"
        if sign_bits == 64:
            return raw, f"(BitVec.signExtend 64 {raw})", "rfl"
        if sign_bits == 32:
            inner = f"(BitVec.signExtend 32 {raw})"
            self.widths[inner] = 32
            return raw, f"(BitVec.setWidth 64 {inner})", "rfl"
        self.widths[raw] = 8 * size
        return raw, f"(BitVec.setWidth 64 {raw})", "rfl"

    def spoken(self, word, text):
        """An address that the function stores or gives back, as a number that a model can name, and why it is the same (None: as it stands)."""
        self.no_stack_escape(word, text)
        at = pointer(text)
        if at is None:
            return text, None
        thing = self.w.writer.thing(at[1])
        if thing in self.m.constants or getattr(thing, "var", False):
            raise self.gap(word, f"the address of {thing.name} in the program file as a value. That is not supported yet")
        if at[0] == "back" or (at[0] == "pos" and at[2] != "0"):
            raise self.gap(word, f"the address of an element of {at[1]} as a number. If it goes into a field, write `position THING.FIELD in {at[1]}`; "
                                 "a result of this kind is not supported yet")
        off = at[2] if at[0] == "base" else 0
        if off < 0:
            raise self.gap(word, "a pointer before a struct cannot be returned or stored as a number")
        if at[0] == "base" and not off and thing.null:
            if none := next((n for n, v in self.known.items() if v == f"m.{thing.name} = none"), None):
                return "0#64", f"({thing.name}_is c.call now).mpr {none}"
        if thing.of and self.w.writer.thing(thing.of[0]).null:
            raise self.gap(word, f"the address of {at[1]}, which stands behind a pointer that may be NULL, as a number. That is not supported yet")
        if thing.of:
            field = f"m0.{thing.of[0]}.{self.w.name(thing.of[1])}"
            why = f"c.call.{at[1]}_at.symm"
            return (f"({field} + {off}#64)", f"congrArg (fun z => z + {off}#64) ({why})") if off else (field, why)
        if thing.reg not in [r for *_, r in self.m.numbers]:
            raise self.gap(word, f"the address of {at[1]} becomes a value here, and the model has no name for it. Add ({at[1]}_at : U64 @ x{thing.reg}) to the memory line")
        return text, None

    def low(self, text, bits):
        """The low bits of a register, and a proof of `text.extractLsb' 0 bits = …`."""
        if m := re.fullmatch(r"(\d+)#64", text):
            value = f"{int(m[1]) % (1 << bits)}#{bits}"
            return value, f"show BitVec.extractLsb' 0 {bits} {text} = {value} by decide"   # `Eq.trans` alone does not tell Lean the value
        if bits == 32 and text in self.long:
            short, used = self.narrow(self.long[text])
            more = f"(narrow32 _).trans (by simp only [{', '.join([*used, 'narrow32'])}] <;> rfl)" if short != self.long[text] else "narrow32 _"
            return short, f"(CompareValue.lowPart 32 (by decide) _).trans ({more})"
        for inner, width in self.widths.items():
            if width == bits and text in (f"(BitVec.setWidth 64 {inner})", f"BitVec.setWidth 64 {inner}"):
                return inner, f"(CompareValue.lowPart {bits} (by decide) _).trans (narrow_wide (by decide) _)"
        return f"(BitVec.setWidth {bits} {text})", f"CompareValue.lowPart {bits} (by decide) _"

    def prefix_at_end(self, word, thing, x):
        """Proof of `x = cur_ys.length` for a sequential store into a prefixObj outArray."""
        cut = self.path.words[0]
        cur_ys = self.prefix[thing.name]
        if cut == 0:
            k = len(self.prefix_stores[thing.name])
            if x.isdigit():
                if int(x) != k:
                    raise self.gap(word, f"outArray {thing.name} must be written sequentially from element 0 (expected element {k}, got {x})")
                return "rfl"
            return self.bind(f"atEnd{word}", f"{x} = {k}")
        if x.isdigit() and self.w.kinds_done and cut in self.w.cycle_cuts:
            raise self.gap(word, f"loop writes outArray {thing.name} at constant index {x}; only a loop writing one element after the other from 0 is supported")
        return self.bind(f"atEnd{word}", f"{x} = {cur_ys}.length")

    def store(self, i, word, row, size, lanes, thing, fields, where, rule, call, values, post, pre, x, step_off=0, parts=None, inner=None):
        lines, given, data = [], [], []
        letter = {8: "x", 4: "w", 2: "h", 1: "b"}[size]
        new = []
        for j, rt in enumerate(lanes):
            if rt == 31:
                text, src = "0#64", None
            else:
                text = values.get(rt)
                if text is None:
                    raise self.gap(word, f"the tool does not know the value of x{rt} that is stored")
                lines.append(f"have src{word}_{j} : {pre}.g[{rt}] = {text} := {self.read(i, rt)}")
                src = f"src{word}_{j}"
            a = self.w.writer.m.position.get((thing.name, fields[j])) if fields else None
            if a:
                to = pointer(text)
                if to is None or to[:2] != ("pos", a):
                    raise self.gap(word, f"{thing.name}.{fields[j]} is a position in {a}, but the function stores {text} there")
                value, why, name = to[2], None, "k" if len(lanes) == 1 else f"j{j + 1}"
            elif size == 8:
                value, why = self.spoken(word, text)
                name = "v" if len(lanes) == 1 else ("v" if j == 0 else "w") if not fields else f"v{j + 1}"
            else:
                self.no_stack_escape(word, text)
                value, why = self.low(text, 8 * size)
                name = "v" if len(lanes) == 1 else ("v" if j == 0 else "w") if not fields else f"v{j + 1}"
            given.append(f"({name} := {value})")
            if len(lanes) == 1:
                if src:
                    ready = f"{MOVED if letter == 'b' else ''}data_{letter} _ {rt} (by decide) {src}"
                else:
                    ready = "(Sail.BitVec.castWidth_eq _).trans rfl"
                data.append(f"({ready}).trans ({why})" if why and src else ready)
            else:
                ready = f"{MOVED if letter == 'x' else 'WriteGen.'}half_{letter} _ {rt} (by decide) {src}" if src else "rfl"
                data.append(f"({ready}).trans ({why})" if why and src else ready)
            new.append(value)
        if len(lanes) == 1:
            whole = f"(d := Sail.BitVec.castWidth (IsaWitness.Forms.Impl.LdstKit.storeData {8 * size} {lanes[0]} (IsaWitness.Release.Export.KitL1.onGpr {pre}.g)))"
            proof = data[0]
        else:
            kit = "stpLE" if size == 8 else "stpLEW"
            whole = f"(d := IsaWitness.Release.Export.KitStp.{kit} (IsaWitness.Forms.Impl.LdstKit.storeData {8 * size} {lanes[0]} (IsaWitness.Release.Export.KitL1.onGpr {pre}.g)) (IsaWitness.Forms.Impl.LdstKit.storeData {8 * size} {lanes[1]} (IsaWitness.Release.Export.KitL1.onGpr {pre}.g)))"
            proof = f"{MOVED if letter == 'x' else 'WriteGen.'}two_{letter} ({data[0]}) ({data[1]})"
        fill_tail = ""
        if fields and thing.fill:
            total = where[2] + (step_off or 0)
            stay = [idx for idx, (o, sz, _, _) in enumerate(self.ws[thing.name]) if o + sz <= total or total + size * len(lanes) <= o]
            if len(stay) < len(self.ws[thing.name]):
                self.ws[thing.name] = [self.ws[thing.name][idx] for idx in stay]
                lines.append(f"have drop{word} : {self.here_type(pre)} := {self.now}.pickFill (i := {self.w.writer.at[thing.name]}) rfl {stay} rfl")
                call = call.replace(f"c.call {self.now}", f"c.call drop{word}", 1)
                self.now = f"drop{word}"
            fill_tail = " rfl"
        elif not fields and self.w.writer.is_fill_array(thing):
            ix = int(x)
            stay = [idx for idx, (eidx, _) in enumerate(self.ws[thing.name]) if eidx < ix or eidx >= ix + len(lanes)]
            if len(stay) < len(self.ws[thing.name]):
                self.ws[thing.name] = [self.ws[thing.name][idx] for idx in stay]
                lines.append(f"have drop{word} : {self.here_type(pre)} := {self.now}.pickFillArray (k := {self.w.writer.at[thing.name]}) rfl {stay} rfl")
                call = call.replace(f"c.call {self.now}", f"c.call drop{word}", 1)
                self.now = f"drop{word}"
            fill_tail = " rfl"
        lines.append(f"have acc{word} := store_{rule} {call} {' '.join(given)} {whole} ({proof}){fill_tail}")
        lines += [f"have span{word} := acc{word}.1", f"have perm{word} := acc{word}.2.1"]
        before_there = self.exists(thing).strip() if thing.null else None
        if fields and thing.fill:
            total = where[2] + (step_off or 0)
            added = [(total + size * j, size, fields[j], new[j]) for j in reversed(range(len(lanes)))]
            self.ws[thing.name] = added + self.ws[thing.name]
        elif not fields and self.w.writer.is_fill_array(thing):
            ix = int(x)
            added = [(ix + j, new[j]) for j in reversed(range(len(lanes)))]
            self.ws[thing.name] = added + self.ws[thing.name]
        elif not fields and self.w.writer.is_prefix(thing):
            cur_ys = self.prefix[thing.name]
            self.prefix[thing.name] = f"[{new[0]}]" if cur_ys == "[]" else f"({cur_ys} ++ [{new[0]}])"
            self.prefix_stores[thing.name].append((word, x))
        elif inner is not None:
            key = thing.name, fields[0]
            self.cur[key] = f"({atom(self.cur[key])}.set {inner} {atom(new[0])})"
            self.changed.add(key)
        elif parts:
            for f, value in memory_parts.stored(parts[0], lambda f: atom(self.cur[thing.name, f]), atom(new[0])):
                self.cur[thing.name, f] = value
                self.changed.add((thing.name, f))
        else:
            for j, value in enumerate(new):
                if fields:
                    self.cur[thing.name, fields[j]] = value
                    self.changed.add((thing.name, fields[j]))
                elif getattr(thing, "var_scalar", False):
                    self.cur[thing.name] = value
                    self.changed.add(thing.name)
                else:
                    self.cur[thing.name] = f"({self.cur[thing.name]}.set {atom(plus(x, j))} {atom(value)})"
                    self.changed.add(thing.name)
        lines.append(f"have now{word} : {self.here_type(post)} := acc{word}.2.2")
        if self.w.stack:
            at = self.w.writer.at[thing.name]
            there = f"({thing.name}_slot (m0 := m0) (s := s) {before_there})" if thing.null else "rfl"
            off = f"{thing.size} * {atom(x)}" if x is not None else (0 if getattr(thing, "var_scalar", False) else where[2] + (step_off or 0))
            n = size * len(lanes)
            if getattr(thing, "var_scalar", False):
                fit = f"(show 0 + {n} ≤ {thing.size} from by decide)"
            elif x is None:
                fit = f"(show {off} + {n} ≤ {thing.struct.size} from by decide)"
            elif self.w.writer.is_fill_array(thing):
                fit = f"(show {off} + {n} ≤ {size} * m0.{thing.name}.length from items_fit (size := {size}) (k := {len(lanes)}) (c.call.{thing.name}_count.symm ▸ (by decide : {plus(x, len(lanes) - 1)} < {thing.length[0]})))"
            elif self.w.writer.is_prefix(thing):
                fit = f"(show {off} + {n} ≤ {size} * m0.{thing.name}.length from items_fit (size := {size}) (k := {len(lanes)}) {self.inside(word, thing.name, x, len(lanes) - 1)})"
            else:
                fit = f"(show {off} + {n} ≤ {size} * m0.{thing.name}.length from items_fit (size := {size}) (k := {len(lanes)}) (le_length {self.inside(word, thing.name, x, len(lanes) - 1, original=True)} {self.length_of(thing.name)}))"
            # The written bytes in full: with holes, Lean may unfold `patch` instead of the program's step and then finds no solution.
            address = call.split("(p := ", 1)[1].split(f") addr{word}", 1)[0]
            wrote = f"({whole[6:-1]} : BitVec (8 * {n})).extractLsb' (8 * j) 8"
            lines.append(f"have slots{word} : Saves s {self.w.stack} {self.slot_list(self.frame)} {post}.V := Now.apartStack {self.now} c.call.room {self.slots} (i := {at - 1}) "
                         f"{there} rfl (off := {off}) (n := {n}) {fit} addr{word} (Versions.Effect.ofPatch {pre}.V ({address}) {n} (fun j => {wrote}))")
            self.slots = f"slots{word}"
        self.now, self.step = f"now{word}", i + 1
        return lines

    # --- numbers: shorter texts, with the proof that they are the same
    def plain(self, row, values):
        tag, f = row.tag, row.fields
        if tag in ("addImm", "subImm") and f[0] and f[2] < 31 and (at := pointer(values.get(f[2], ""))) and at[0] == "stack":
            delta = f[3] << (12 * f[4])
            new_k = at[1] + (delta if tag == "addImm" else -delta)
            if new_k < 0:
                word = next(i for i, other in enumerate(self.w.rows) if other is row)
                raise self.gap(word, f"local address reaches below sp (stack offset {new_k})")
            how = "lower" if tag == "subImm" else "move"
            return f"(below s {self.w.stack} + BitVec.ofNat 64 {new_k})", f"FrameSlots.{how} rfl (by decide +kernel)"
        if tag == "addImm" and f[0] and not f[4] and f[2] < 31 and (at := pointer(values.get(f[2], ""))):
            if at[0] == "base":
                if at[2] < 0:
                    offset = at[2] + f[3]
                    proof = "BitVec.add_assoc _ _ _" if offset else "(BitVec.add_assoc _ _ _).trans (BitVec.add_zero _)"
                    return block_address(at[1], offset), proof
                return f"({at[1]}Block.base s + {at[2] + f[3]}#64)", "rfl" if not at[2] else "BitVec.add_assoc _ _ _"
            size = self.w.writer.thing(at[1]).size
            if f[3] % size == 0:
                if at[0] == "pos":
                    return self.pos(at[1], plus(at[2], f[3] // size)), f"{self.item(at[1])[0]}_add {self.item(at[1])[1]} {atom(at[2])} {f[3] // size}"
                self.w.writer.uses_items = True
                arr = self.array_expr(at[1])
                net = f[3] // size - at[3]
                if net == 0:
                    return self.pos(at[1], at[2]), f"itemAt_back_add_zero s {arr} {atom(at[2])} {at[3]} {f[3]}#64 (by decide)"
                if net > 0:
                    return self.pos(at[1], plus(at[2], net)), f"itemAt_back_add_pos s {arr} {atom(at[2])} {at[3]} {net} {f[3]}#64 (by decide)"
                return self.pos(at[1], at[2], -net), f"itemAt_back_add_neg s {arr} {atom(at[2])} {at[3]} {-net} {f[3]}#64 (by decide)"
        if tag == "subImm" and f[0] and not f[4] and f[2] < 31 and (at := pointer(values.get(f[2], ""))) and at[0] in ("pos", "back") and self.whole(at[1]):
            size = self.w.writer.thing(at[1]).size
            if f[3] and f[3] % size == 0:
                self.w.writer.uses_items = True
                arr = self.array_expr(at[1])
                k = f[3] // size
                if at[0] == "pos":
                    return self.pos(at[1], at[2], k), "rfl"
                if ge := self.known_ge(at[3], at[2]):
                    return self.pos(at[1], f"{at[2]} - {at[3]}", k), f"congrArg (· - BitVec.ofNat 64 ({arr}.size * {k})) (itemAt_sub s {arr} {atom(at[2])} {at[3]} {ge})"
                return self.pos(at[1], at[2], at[3] + k), f"itemAt_back_sub s {arr} {atom(at[2])} {at[3]} {k}"
        # gcc adds the scaled index first, then gives the field offset in the load or store.
        if tag in ("addShift", "addExtend") and f[0] and (f[1] == 0 if tag == "addShift" else f[2] in (2, 3)):
            base = values.get(f[4], "")
            at = pointer(base)
            number = values.get(f[2] if tag == "addShift" else f[1], "")
            if at and at[0] == "base" and not at[2] and self.w.writer.thing(at[1]).struct.counts and number and not pointer(number):
                k = f[3]
                if tag == "addExtend" and f[2] == 2:
                    number = f"(BitVec.setWidth 64 (BitVec.setWidth 32 {atom(number)}))"
                idx = f"{atom(number)}.toNat"
                text = f"({base} + BitVec.ofNat 64 ({1 << k} * {idx}))"
                self.indexed[text] = at, 1 << k, idx
                shift = f"fieldShift {atom(number)} {k}"
                if not k:
                    shift = f"(BitVec.shiftLeft_zero _).symm.trans ({shift})"
                return text, f"congrArg (fun z => {base} + z) ({shift})"
        if tag == "addShift" and f[0] and f[1] == 0 and max(f[2], f[4]) < 31 and (at := pointer(values.get(f[4], ""))) and at[0] in ("pos", "back"):
            return self.scaled(at, values.get(f[2], ""), f[3])
        if tag == "addShift" and f[0] and f[1] == f[3] == 0 and max(f[2], f[4]) < 31 and (at := pointer(values.get(f[2], ""))) and at[0] in ("pos", "back") and at[1][-1] != "'":
            turned = self.scaled(at, values.get(f[4], ""), 0)       # `add x5, x2, x0`: the address is the second one
            return turned and (turned[0], f"(BitVec.add_comm _ _).trans ({turned[1]})")
        # GCC adds a byte to the constant table base before adding the row offset.
        if tag == "addExtend" and f[0] and f[2:4] == (0, 0) and max(f[1], f[4]) < 31:
            at = pointer(values.get(f[4], ""))
            if at and at[0] == "pos" and at[1].endswith("'") and self.w.writer.thing(at[1]).size == 1:
                return self.scaled(at, scalar_value.extension(values[f[1]], True, 0, 0), 0)
        if tag == "addExtend" and f[0] and f[2] in (2, 3, 6) and max(f[1], f[4]) < 31 and (at := pointer(values.get(f[4], ""))) and at[0] in ("pos", "back"):
            word = next(i for i, other in enumerate(self.w.rows) if other is row)
            if f[2] == 6 and word not in self.w.addr_words:
                return None
            return self.scaled(at, values.get(f[1], ""), f[3], f[2] == 2, bool(f[3]), f[2] == 6, word in self.w.addr_words)
        if tag == "subShift" and f[0] and f[1] == f[3] == 0 and max(f[2], f[4]) < 31:
            a, b = pointer(values.get(f[4], "")), pointer(values.get(f[2], ""))
            if a and b and a[0] == b[0] == "pos" and a[1] == b[1] and b[2] == "0" and a[1][-1] != "'":
                text = f"(BitVec.ofNat 64 ({self.w.writer.thing(a[1]).size} * {atom(a[2])}))"
                self.apart[text] = a[1:]
                return text, f"item_diff s {self.array_expr(a[1])} {atom(a[2])}"
        if tag == "sbfm" and f[0] and f[3] == 63 and f[2] and (far := self.apart.get(self.seen(values.get(f[4], "")))):
            a, x = far
            more, rest = divmod(1 << f[2], self.w.writer.thing(a).size)
            if more and not rest:
                word = next(i for i, other in enumerate(self.w.rows) if other is row)
                return (f"(BitVec.ofNat 64 {atom(x) if more == 1 else f'({atom(x)} / {more})'})",
                        f"item_far{'_one' if more == 1 else ''} c.call.{a}_given.low {self.bound(word, a, x, '')} (k := {f[2]}) {'' if more == 1 else f'(more := {more}) '}(by decide) (by decide)")
        if tag == "ubfm" and f[0] and f[3] + 1 < f[2] and f[4] < 31:
            k, w = 64 - f[2], f[3] + 1      # the low w bits, times 2^k
            src = values.get(f[4], "")
            proof = f"field_index (x := {src}) (k := {k}) (w := {w}) (by decide) (by decide) (by decide) (by decide +kernel)"
            narrow = next((n for n, bits in self.widths.items() if bits == w and src == f"(BitVec.setWidth 64 {n})"), None)
            if narrow:
                return f"((BitVec.setWidth 64 {narrow}) <<< ({k} : Nat))", f"({proof}).trans (congrArg (fun z => (BitVec.setWidth 64 z) <<< ({k} : Nat)) (narrow_wide (by decide) {atom(narrow)}))"
            return f"((BitVec.setWidth 64 (BitVec.setWidth {w} {src})) <<< ({k} : Nat))", proof
        if tag in ("msub", "umaddl", "smaddl") or tag == "madd" and not f[0]:
            text, proof = product(row, values)      # Else the width of the value is a computed one, and Lean finds no + or & for it.
            return f"({text})", proof.replace("DivideValue.", "Products.")
        return None

    def seen(self, text):
        return self.said.get(text, text)

    def scaled(self, at, number, shift, low=False, always=False, signed=False, raw_low=False):
        """`element i + number <<< shift` as an element: its text and the proof, or None. With shift 0 the sum has no `<<< 0`, but for `always`.
        `low`: only the low half of the register counts (`uxtw`). `signed`: low 32 bits sign-extended (`sxtw`)."""
        if at[0] == "back":
            inner = self.scaled(("pos", at[1], at[2]), number, shift, low, always, signed, raw_low)
            if inner is None:
                return None
            res = pointer(inner[0])
            if res[0] != "pos":
                return None
            self.w.writer.uses_items = True
            return self.pos(at[1], res[2], at[3]), f"itemAt_back_add_index s {self.array_expr(at[1])} ({inner[1]})"
        a, i = at[1], at[2]
        (fn, first), size = self.item(a), self.w.writer.thing(a).size
        bare = shift == 0 and not always
        narrow = next((n for n, w in self.widths.items() if w == 32 and number == f"(BitVec.setWidth 64 {n})"), None)
        if bare and not low and not signed and self.whole(a) and (folded := split_const_sum(self.seen(number))):
            side, op, c, other = folded
            if (base_res := self.scaled(at, other, 0)) is not None:
                base_at = pointer(base_res[0])
                if base_at and base_at[0] == "pos":
                    j, hy, arr = base_at[2], base_res[1], self.array_expr(a)
                    if 0 < c < (1 << 63) and c % size == 0:
                        d = c // size
                        self.w.writer.uses_items = True
                        if side == "left":
                            return self.pos(a, plus(j, d)), f"itemAt_add_left_pos s {arr} ({hy}) (d := {d}) (by decide)"
                        if op == "+":
                            return self.pos(a, plus(j, d)), f"itemAt_add_right_pos s {arr} ({hy}) (d := {d}) (by decide)"
                        return self.pos(a, j, d), f"itemAt_add_sub_neg s {arr} ({hy}) (k := {d}) (by decide)"
                    if c >= (1 << 63) and ((1 << 64) - c) % size == 0:
                        k = ((1 << 64) - c) // size
                        self.w.writer.uses_items = True
                        if side == "left":
                            return self.pos(a, j, k), f"itemAt_add_left_neg s {arr} ({hy}) (k := {k}) (by decide)"
                        if op == "+":
                            return self.pos(a, j, k), f"itemAt_add_right_neg s {arr} ({hy}) (k := {k}) (by decide)"
                        return self.pos(a, plus(j, k)), f"itemAt_add_sub_pos s {arr} ({hy}) (d := {k}) (by decide)"
        value, k, wide, before = number, shift, True, None
        if signed:
            if narrow is not None:
                value = f"(BitVec.signExtend 64 {atom(narrow)})"
                before = f"congrArg (fun z => _ + (BitVec.signExtend 64 z){f' <<< ({shift} : Nat)' if shift else ''}) (narrow_wide (by decide) {atom(narrow)})"
            else:
                value = f"(BitVec.signExtend 64 (BitVec.setWidth 32 {atom(number)}))"
            if bare:
                z = "congrArg (fun z => _ + z) (BitVec.shiftLeft_zero _).symm"
                before, bare = (f"({before}).trans ({z})" if before else z), False
        elif low:
            if narrow is not None:
                value, wide = narrow, False
                rhs = f"(BitVec.setWidth 64 z) <<< ({shift} : Nat)" if shift else "BitVec.setWidth 64 z"
                before = f"congrArg (fun z => _ + {rhs}) (narrow_wide (by decide) {atom(narrow)})"
                if bare:
                    before, bare = f"({before}).trans (congrArg (fun z => _ + z) (BitVec.shiftLeft_zero _).symm)", False
            elif raw_low:
                value, wide = f"(BitVec.setWidth 32 {atom(number)})", False
            else:
                return None
        elif m := bare and re.fullmatch(r"\(\(BitVec\.setWidth 64 (.*)\) <<< \((\d+) : Nat\)\)", self.seen(number), re.S):
            value, k, wide, bare = m[1], int(m[2]), False, False
        elif sh := bare and split_shift(self.seen(number)):
            lhs, k = sh
            if m := re.fullmatch(r"\(BitVec\.setWidth 64 (.*)\)", lhs, re.S):
                value, wide, bare = m[1], False, False
            else:
                value, bare = lhs, False
        elif narrow:
            value, wide = narrow, False
        if (1 << k) % size:
            return None
        if bare:                            # the rules speak of `<<< 0`
            zero = "congrArg (fun z => _ + z) (BitVec.shiftLeft_zero _).symm"
            before = f"({before}).trans ({zero})" if before else zero
        more = (1 << k) // size
        text = (f"{more} * " if more > 1 else "") + f"{atom(value)}.toNat"
        proof = f"{fn}_shift{'64' if wide else ''}{'_more' if more > 1 else ''} {first} {atom(i)} {atom(value)} {k} " + (f"{more} (by decide)" if more > 1 else "rfl")
        if before:
            proof = f"({before}).trans ({proof})"
        if i == "0":
            row = f"{a[:-1]}At" if a[-1] == "'" else f"(itemAt s {self.array_expr(a)})"
            if self.m.anywhere and a.endswith("'"):
                row = f"({row} base)"
            proof = f"({proof}).trans (congrArg {row} (Nat.zero_add _))"
        return self.pos(a, text if i == "0" else f"{i} + {text}"), proof

    def narrow(self, text):
        """`setWidth 32 (setWidth 64 x)` is x. Returns the shorter text and the names that have to be opened to see it."""
        used, old = [], None
        while old != text:
            old = text
            for v, inner in self.long.items():
                if f"(BitVec.setWidth 32 {v})" in text:
                    text = text.replace(f"(BitVec.setWidth 32 {v})", inner)
                    used.append(v)
            for v, whole in self.said.items():
                if f"(BitVec.setWidth 32 {v})" in text and (m := re.fullmatch(r"\(BitVec\.ofNat 64 (.*)\)", whole, re.S)):
                    text = text.replace(f"(BitVec.setWidth 32 {v})", f"(BitVec.ofNat 32 {m[1]})")
                    used += [v, "narrow_ofNat"]
            for inner, width in self.widths.items():
                if width == 32:
                    text = text.replace(f"(BitVec.setWidth 32 (BitVec.setWidth 64 {inner}))", inner)
        return text, used

    def settle(self, word, prop):
        """A condition on addresses as one on positions. Returns the condition and a proof of `prop ↔ condition`, or None."""
        cut = sides(prop)
        if cut:
            a, op, b = cut
            pa, pb = pointer(a), pointer(b)
            if any(x and x[1][-1] == "'" for x in (pa, pb)):
                raise self.gap(word, "a comparison with an address in a table of the program file. That is not supported yet")
            if pa and pb and pa[0] == pb[0] == "pos" and pa[1] == pb[1]:
                h = f"{self.bound(word, pa[1], pa[2], 'a')} {self.bound(word, pb[1], pb[2], 'b')}"
                same = {"=": f"c.call.{pa[1]}_same {h}", "≠": f"not_congr (c.call.{pa[1]}_same {h})", "<": f"c.call.{pa[1]}_less {h}",
                        "≤": f"c.call.{pa[1]}_le {h}"}[op]
                end = f"m0.{pa[1]}.length"
                if end in (pa[2], pb[2]) and not self.w.writer.thing(pa[1]).fill:      # an end pointer: say it with the array as it is now
                    x, y = (f"m.{pa[1]}.length" if p[2] == end else p[2] for p in (pa, pb))
                    return f"{x} {op} {y}", f"({same}).trans (iff_of_eq (by rw [{self.length_of(pa[1])}]))"
                return f"{pa[2]} {op} {pb[2]}", same
            if pa and pb and pa[0] in ("pos", "back") and pb[0] in ("pos", "back") and pa[1] == pb[1] and op in ("=", "≠"):
                arr = pa[1]
                ba = pa[3] if pa[0] == "back" else 0
                bb = pb[3] if pb[0] == "back" else 0
                if ba == bb:
                    self.w.writer.uses_items = True
                    h = f"c.call.{arr}_given.low (by decide) {self.bound(word, arr, pa[2], 'a')} {self.bound(word, arr, pb[2], 'b')}"
                    same = f"itemAt_back_inj {h}"
                    return f"{pa[2]} {op} {pb[2]}", same if op == "=" else f"not_congr ({same})"
                if ba == 0:
                    self.w.writer.uses_items = True
                    lhs = plus(pa[2], bb)
                    h = f"c.call.{arr}_given.low (by decide) {self.bound(word, arr, lhs, 'a')} {self.bound(word, arr, pb[2], 'b')}"
                    same = f"itemAt_eq_back_inj {h}"
                    return f"{lhs} {op} {pb[2]}", same if op == "=" else f"not_congr ({same})"
                if bb == 0:
                    self.w.writer.uses_items = True
                    rhs = plus(pb[2], ba)
                    h = f"c.call.{arr}_given.low (by decide) {self.bound(word, arr, pa[2], 'a')} {self.bound(word, arr, rhs, 'b')}"
                    same = f"itemAt_back_eq_inj {h}"
                    return f"{pa[2]} {op} {rhs}", same if op == "=" else f"not_congr ({same})"
            if pa and pa[0] == "base" and not pa[2] and self.w.writer.thing(pa[1]).null and re.fullmatch(r"0(#64)?", b) and op in "=≠":
                same = f"{pa[1]}_is c.call now"
                return f"m.{pa[1]} {op} none", same if op == "=" else f"not_congr ({same})"
            for inner, width in self.widths.items():
                if width < 32 and a == f"(BitVec.setWidth 32 (BitVec.setWidth 64 {inner}))" and b == "0#32" and op in "=≠":
                    same = f"narrow_zero (by decide) {atom(inner)}"
                    return f"{inner} {op} 0#{width}", same if op == "=" else f"not_congr ({same})"
        short, used = self.narrow(prop)
        return (short, f"iff_of_eq (by simp only [{', '.join([*used, 'narrow32'])}])") if short != prop else None


class Ways:
    vectors = {}            # {instruction: its row} for the vector instructions, see memory_vectors.py

    def program_page(self, word, row):
        """The page that `adrp` at this instruction gives."""
        low, high = row.fields[:2]
        far = high << 2 | low
        return ((self.pc + 4 * word >> 12) + far - (far >> 20 << 21) << 12) % 2**64

    def __init__(self, writer, program, sites={}, callees={}, pc=None, callee_pcs=None):
        self.pc, self.callee_pcs = pc, callee_pcs or {}
        self.writer, self.program, self.rows, self.name = writer, program, program.rows, name
        self.steps = {s.word: s for b in program.blocks for s in b.steps}
        self.sites, self.callees, self.stack = sites, callees, writer.m.stack       # {instruction: name}, {name: its Writer}
        self.incoming = next((t for t in writer.m.structs if t.incoming), None)
        self.signed, self.anywhere = writer.m.signed, writer.m.anywhere
        self.has_sign = any(r.tag in ("paciasp", "autiasp") for r in self.rows)
        # With an assumed function nothing is known of the steps in it, so the points say `Library.Reached` in place of a run.
        self.reached = bool(writer.m.assumes)
        self.jumps = {i for i in sites if self.rows[i].tag == "jump"}
        self.framed = bool(self.stack or self.jumps)
        if not self.stack and sites.keys() - self.jumps:
            raise Gap(min(sites.keys() - self.jumps), "bl", "memory", "stack 0 calls is only for jumps at the end, not BL")
        self.cycle_cuts = loop_cuts(program, [*sites, *self.vectors])
        for t in writer.m.arrays:
            if t.fill and not writer.is_prefix(t) and len(t.length) == 1 and t.length[0] > 16:
                raise Gap(0, program.rows[0].tag, "memory",
                          f"outArray {t.name} has fixed length {t.length[0]}; element-by-element filling without a loop supports at most 16 elements")
        self.fills = writer.fills
        if self.jumps and self.fills:
            i = min(self.jumps)
            raise Gap(i, "jump", "memory",
                      f"a jump at the end into {sites[i]} in a function with outStruct or outArray ({', '.join(t.name for t in self.fills)}) is not supported yet")
        for i in sorted(self.jumps):
            if callees[sites[i]].fills:
                raise Gap(i, "jump", "memory",
                          f"a jump at the end into {sites[i]}, which has outStruct or outArray ({', '.join(t.name for t in callees[sites[i]].fills)}), is not supported yet")
        if self.signed:
            if self.fills:
                raise Gap(0, program.rows[0].tag, "memory",
                          f"outStruct or outArray ({', '.join(t.name for t in self.fills)}) together with `signed` is not supported yet")
            from tools.open_door import memory as _mem
            for i in sorted(sites):
                callee = callees[sites[i]]
                if callee.fills:
                    raise Gap(i, self.rows[i].tag, "memory",
                              f"calling {sites[i]}, which has outStruct or outArray ({', '.join(t.name for t in callee.fills)}), from a `signed` function is not supported yet")
                if any(t.null for t in callee.m.structs):
                    raise Gap(i, self.rows[i].tag, "memory",
                              f"calling {sites[i]}, which has a struct that may be NULL (`or null`), from a `signed` function is not supported yet")
                if _mem.needs_amounts(callee.m):
                    raise Gap(i, self.rows[i].tag, "memory",
                              f"calling {sites[i]}, which has a C int or scaled array length, from a `signed` function is not supported yet")
        self.filled = {0: {t.name: () for t in self.fills if not writer.is_prefix(t)}}
        self.cuts = sorted({p.words[0] for p in program.paths} | set(sites) | set(self.vectors))
        self.result = {writer.m.returns[1]} if writer.m.returns else set()
        for p in program.paths:
            if isinstance(p, Segment) and p.stop not in self.cuts:
                raise Gap(p.stop, self.rows[p.stop].tag, "control", "a way ends here, and none begins here. A call? That is not supported yet")
        self.given = {i: self._given(i, callees[c]) for i, c in sites.items()}
        self._frames()
        self._check_locals()
        if self.jumps and (self.locals or self.local_arrays):
            i = min(self.jumps)
            raise Gap(i, "jump", "memory",
                      f"a jump at the end into {sites[i]} together with a local struct or local array is not supported yet")
        self._live()
        self.kinds_done = False
        self._addr_uses()
        self._kinds()
        self.kinds_done = True
        self._check_prefix_loops()

    # --- calls and the own stack
    def _given(self, i, callee):
        """The argument registers of the function that instruction i calls."""
        m = callee.m
        for t in callee.all:
            if t.incoming:
                raise Gap(i, self.rows[i].tag, "memory", f"calling {callee.name} with arguments at sp is not supported yet")
            if t.struct and t.of or m.position:
                raise Gap(i, "bl", "memory", f"{callee.name} gets a struct behind another one ({t.name}), or a field that holds a position. A call with that is not supported yet")
        if m.requires:
            raise Gap(i, "bl", "memory", f"the description of {callee.name} has a condition (`requires`). A call with that is not supported yet")
        return {t.reg for t in callee.all if t.reg is not None} | {r for *_, r in m.numbers}

    def incoming_offset(self, frame, word):
        """frame.sp counts up from the bottom of the lent area. Entry SP is at self.stack."""
        if not self.incoming:
            return None
        _, size, lanes, off, wb = self.steps[word].access
        if off is None:
            return None
        delta = frame.sp + off - self.stack
        if delta + size * (len(lanes) if isinstance(lanes, tuple) else 1) <= 0:
            return None
        tag = self.rows[word].tag
        if tag.startswith("st"):
            raise Gap(word, tag, "memory", "the function writes a caller's slot at or above entry sp")
        if delta < 0 or wb is not None:
            raise Gap(word, tag, "memory", "a load across entry sp or with SP writeback is not supported")
        return delta

    def over(self, frame, word):
        """The own stack behind one instruction."""
        step, row, N = self.steps[word], self.rows[word], self.stack

        def gap(reason):
            return Gap(word, row.tag, "memory", reason)
        if row.tag in ("paciasp", "autiasp"):
            if not self.signed:
                raise gap(f"the function {'signs' if row.tag == 'paciasp' else 'checks'} its return address ({row.tag}), but the description does not say `signed`")
            if frame.sp != N:
                raise gap("paciasp after moving the stack pointer is not supported yet" if row.tag == "paciasp" else "autiasp: the stack pointer is not what it was at the call")
            if row.tag == "paciasp":
                if 30 in frame.dirty or frame.lr_signed:
                    raise gap("paciasp when x30 is not the caller's return address")
                return changed(frame, dirty=frame.dirty | {30}, lr_signed=True)
            if not frame.lr_signed:
                raise gap("autiasp: x30 does not hold the signed return address (it was not restored from the slot where signed x30 was saved)")
            return changed(frame, dirty=frame.dirty - {30}, lr_signed=False)
        if not step.access or step.access[0] != 31:
            if (by := adjusts_sp(row)) is not None:
                if not 0 <= frame.sp + by <= N:
                    raise gap(f"the function uses {N - frame.sp - by} bytes of its own stack here, and the description says stack {N}")
                return changed(frame, sp=frame.sp + by)
            if 31 in step.writes:
                raise gap("this way to move the stack pointer is not supported yet")
            return changed(frame, dirty=frame.dirty | {r for r in step.writes if r >= 18}, lr_signed=frame.lr_signed and (30 not in step.writes))
        _, size, lanes, off, wb = step.access
        lanes = lanes if isinstance(lanes, tuple) else (lanes,)
        if off is None:
            raise gap("an index register on the own stack is not supported yet")
        if self.incoming_offset(frame, word) is not None:
            return changed(frame, dirty=frame.dirty | {r for r in lanes if 18 <= r < 31},
                           lr_signed=frame.lr_signed and 30 not in lanes)
        if row.tag.startswith("ldrs") or row.tag.startswith("ldurs"):
            raise gap("a load that keeps the sign on the own stack is not supported yet")
        if size not in (1, 2, 4, 8):
            raise gap("only 8-bit, 16-bit, 32-bit and 64-bit general registers are supported on the own stack")
        if self.signed and size != 8:
            raise gap(f"a{'n' if size == 1 else ''} {size * 8}-bit value on the own stack in a `signed` function is not supported yet; only 64-bit registers are supported")
        if size in (1, 2) and row.tag not in ("ldrbU", "strbU", "ldrhU", "strhU"):
            raise gap(f"a{'n' if size == 1 else ''} {size * 8}-bit {row.tag} on the own stack is not supported yet")
        k, dirty, lr_signed = frame.sp + off, set(frame.dirty), frame.lr_signed
        length = size * len(lanes)
        if k < 0 or k + length > N:
            raise gap(f"the function uses {N - k} bytes of its own stack here, and the description says stack {N}")
        if k % size and row.tag in ("ldur", "stur"):
            raise gap(f"{row.tag} of {size} bytes at sp {'+' if off > 0 else '-'} {abs(off)}: this address is no multiple of {size}. That is not supported yet")
        if k % size:
            raise gap(f"a place of the own stack that is not a multiple of {size}. That is not supported yet")
        places = [k + size * j for j in range(len(lanes))]
        if row.tag.startswith("st"):
            fresh = ((x, SIGNED_LR if size == 8 and r == 30 and frame.lr_signed else r if size == 8 and 18 <= r <= 30 and r not in dirty else OWN + x, size) for x, r in zip(places, lanes))
            new = (*fresh, *(frame.slots[n] for n in frame.outside(k, length)))
        else:
            new = frame.slots
            for x, r in zip(places, lanes):
                if clash := next((n for a, _, n in new if a <= x < a + n and n != size), None):
                    raise gap(f"a {size * 8}-bit load on the own stack from a {clash * 8}-bit place is not supported yet")
                if not any(a == x for a, _, _ in new):
                    raise gap("a load from the own stack of something that the function did not save there")
                if r != 31:
                    saved = frame.saved(x)
                    if r == 30 and saved == SIGNED_LR:
                        lr_signed = True
                        dirty.add(30)
                    else:
                        if r == 30:
                            lr_signed = False
                        dirty = dirty - {r} if saved == r else dirty | {r}
        if not 0 <= (sp := frame.sp + (wb or 0)) <= N:
            raise gap(f"the function uses {N - sp} bytes of its own stack behind this instruction, and the description says stack {N}")
        return Frame(sp, tuple(new), frozenset(r for r in dirty if r >= 18), lr_signed)

    def _over_sregs(self, frame, sregs, word):
        """Track registers holding known stack offsets `below s N + k` across one instruction."""
        step, row = self.steps[word], self.rows[word]
        out = dict(sregs)
        tag, f = row.tag, row.fields
        if tag in ("addImm", "subImm") and f[0] == 1 and f[1] != 31:
            rd, rn, imm, sh = f[1], f[2], f[3], f[4]
            delta = (imm << (12 * sh)) * (1 if tag == "addImm" else -1)
            if rn == 31:
                out[rd] = frame.sp + delta
                return out
            if rn in out:
                out[rd] = out[rn] + delta
                return out
        elif tag == "orr" and f[0] == 1 and f[1] == 0 and f[3] == 0 and f[4] == 31 and f[5] != 31:
            rm, rd = f[2], f[5]
            if rm in out:
                out[rd] = out[rm]
                return out
        for r in step.writes:
            out.pop(r, None)
        return out

    def _local_slots_after(self, frame, sregs, c):
        """Slots after call site `c`: written local structs and fixed-length local arrays replace overlapping slots with their fields/elements."""
        callee = self.callees[self.sites[c]]
        written_ranges, added = [], []
        for t in callee.m.structs:
            if t.writes and t.reg is not None and t.reg in sregs:
                k = sregs[t.reg]
                if (0 < k and k >= frame.sp and k + t.struct.size <= self.stack
                        and k % t.struct.align == 0 and 16 % t.struct.align == 0
                        and all(sz in (1, 2, 4, 8) for _, sz, _ in t.struct.fields)
                        and not any(q[1] < OWN and not (q[0] + q[2] <= k or k + t.struct.size <= q[0]) for q in frame.slots)):
                    written_ranges.append((k, t.struct.size))
                    added += [(k + foff, OWN + k + foff, fsize) for _, fsize, foff in t.struct.fields]
        for t in callee.m.arrays:
            if t.writes and t.reg is not None and t.reg in sregs and len(t.length) == 1:
                k, n, sz = sregs[t.reg], t.length[0], t.size
                total_sz = sz * n
                if (k >= frame.sp and k + total_sz <= self.stack
                        and sz in (1, 2, 4, 8) and k % sz == 0 and 16 % sz == 0
                        and not any(q[1] < OWN and not (q[0] + q[2] <= k or k + total_sz <= q[0]) for q in frame.slots)):
                    written_ranges.append((k, total_sz))
                    added += [(k + idx * sz, OWN + k + idx * sz, sz) for idx in range(n)]
        if not written_ranges:
            return frame.slots
        surviving = tuple(
            p for p in frame.slots
            if all(p[0] + p[2] <= k or k + sz <= p[0] for k, sz in written_ranges)
        )
        return (*added, *surviving)

    def _frames(self):
        self.frame, self.sregs, todo = {0: Frame(self.stack)}, {0: {}}, [0]
        if not self.framed and not self.has_sign and not self.incoming:
            self.frame = {c: Frame(0) for c in self.cuts}
            self.sregs = {c: {} for c in self.cuts}
            return
        while todo:
            c = todo.pop()
            if c in self.sites and c not in self.jumps:
                sr = self.sregs[c]
                post_slots = self._local_slots_after(self.frame[c], sr, c)
                ends = [(c + 1, Frame(self.frame[c].sp, post_slots, self.frame[c].dirty | {30} | ({18} if self.reached else set()), lr_signed=False),
                         {r: k for r, k in sr.items() if 19 <= r < 30})]
            else:
                ends = []
            for p in self.program.paths:
                if p.words[0] != c:
                    continue
                now, sr = self.frame[c], self.sregs[c]
                for i in p.words[:p.before_ret]:
                    sr = self._over_sregs(now, sr, i)
                    now = self.over(now, i)
                if isinstance(p, Segment):
                    ends.append((p.stop, now, sr))
                elif now.sp != self.stack or now.dirty - ({18} if self.reached else set()) or now.lr_signed:
                    raise Gap(p.words[-1], "ret", "memory", f"at the return {'x' + str(min(now.dirty - ({18} if self.reached else set()))) if now.dirty - ({18} if self.reached else set()) else 'x30 (still signed)' if now.lr_signed else 'the stack pointer'} is not what it was at the call")
            for stop, now, sr in ends:
                old, old_sr = self.frame.get(stop, now), self.sregs.get(stop, sr)
                if old.sp != now.sp:
                    raise Gap(stop, self.rows[stop].tag, "memory", "two ways come here with a different stack pointer. That is not supported yet")
                # What holds on both ways.
                both = Frame(old.sp, tuple(p for p in old.slots if p in now.slots), old.dirty | now.dirty, old.lr_signed and now.lr_signed)
                both_sr = {r: k for r, k in old_sr.items() if sr.get(r) == k}
                if stop not in self.frame or both != old or both_sr != old_sr:
                    self.frame[stop] = both
                    self.sregs[stop] = both_sr
                    todo.append(stop)
        if not self.framed and any(f.lr_signed for f in self.frame.values()):
            raise Gap(0, self.rows[0].tag, "memory", "a cut between paciasp and autiasp in a stack-0 function is not supported yet")
        for i, c in self.sites.items():
            if i in self.jumps:
                frame = self.frame[i]
                if frame.sp != self.stack or frame.dirty or frame.lr_signed:
                    what = ("x30 (still signed)" if frame.lr_signed else
                            "x" + str(min(frame.dirty)) if frame.dirty else "the stack pointer")
                    raise Gap(i, "jump", "memory", f"at the jump into {c}, {what} is not what it was at the call")
            if (need := self.stack - self.frame[i].sp + self.callees[c].m.stack) > self.stack:
                raise Gap(i, self.rows[i].tag, "memory", f"{c} needs {self.callees[c].m.stack} bytes of stack below the frame here: write stack {need} in the description")

    def _check_locals(self):
        """Discover and validate local structs and fixed-length local arrays on the stack handed to callees."""
        self.locals = {}
        self.local_arrays = {}
        self.local_ro_overlap = set()
        for i in sorted(self.sites):
            callee, frame, sregs = self.callees[self.sites[i]], self.frame[i], self.sregs.get(i, {})
            cm, N = callee.m, self.stack

            def gap(reason):
                return Gap(i, self.rows[i].tag, "memory", reason)

            for nname, _, r in cm.numbers:
                if r in sregs:
                    raise gap(f"{callee.name} gets a number ({nname}) in x{r}, not the address of a local variable on the stack")
            by_off = {off: (r, sz) for off, r, sz in frame.slots}
            site_locals = {}
            for t in cm.structs:
                if t.reg is None or t.reg not in sregs:
                    continue
                if i in self.jumps:
                    raise gap(f"a jump at the end into {callee.name} with a local struct ({t.name} in x{t.reg}) is not supported yet")
                k, st = sregs[t.reg], t.struct
                if k < frame.sp:
                    raise gap(f"{callee.name} gets a local struct {t.name} in x{t.reg} at stack offset {k}, which reaches below sp ({frame.sp})")
                if k == 0:
                    raise gap(f"{callee.name} gets a local struct {t.name} in x{t.reg} at offset 0 of the declared stack, which could be address 0; increase `stack` by 16")
                if k + st.size > N:
                    raise gap(f"{callee.name} gets a local struct {t.name} in x{t.reg} (stack bytes {k}..{k + st.size}), which reaches beyond the declared stack ({N})")
                if k % st.align != 0 or 16 % st.align != 0:
                    raise gap(f"{callee.name} gets a local struct {t.name} in x{t.reg} at stack offset {k}, which has wrong alignment for align {st.align}")
                if t.writes and t.null:
                    raise gap(f"{callee.name} writes its {t.name}, which may be NULL, and a local struct on the stack cannot be NULL. That is not supported yet")
                for off, r, sz in frame.slots:
                    if r < OWN and not (off + sz <= k or k + st.size <= off):
                        raise gap(f"{callee.name} gets a local struct {t.name} at sp+{k - frame.sp} that overlaps saved register {'signed x30' if r == SIGNED_LR else f'x{r}'}")
                for fname, fsize, foff in st.fields:
                    if fsize not in (1, 2, 4, 8):
                        raise gap(f"{callee.name} gets a local struct {t.name} with a {fsize * 8}-bit field {fname}. Only 8-bit, 16-bit, 32-bit and 64-bit fields are supported on the own stack")
                    if not t.fill:
                        slot = by_off.get(k + foff)
                        if slot is None:
                            raise gap(f"{callee.name} gets a local struct {t.name} at sp+{k - frame.sp} whose field {fname} (stack bytes {k + foff}..{k + foff + fsize}) is not written before the call; "
                                      f"{callee.name}'s claim ({'rwStruct' if t.writes else 'roStruct'}) requires all bytes of {t.name} to be readable on entry, and unwritten stack bytes have no read permission or known value")
                        if slot[0] < OWN:
                            raise gap(f"{callee.name} gets a local struct {t.name} at sp+{k - frame.sp} that overlaps saved register {'signed x30' if slot[0] == SIGNED_LR else f'x{slot[0]}'}")
                        if slot[1] != fsize:
                            raise gap(f"{callee.name} gets a local struct {t.name} whose {fsize * 8}-bit field {fname} is covered by a {slot[1] * 8}-bit stack slot")
                if not t.fill:
                    missing = [j for j in range(st.size) if not any(off <= k + j < off + sz for off, _, sz in frame.slots)]
                    if missing:
                        raise gap(f"{callee.name} gets a local struct {t.name} at sp+{k - frame.sp} with unwritten bytes ({k + missing[0]}..{k + missing[-1] + 1}); "
                                  f"{callee.name}'s claim ({'rwStruct' if t.writes else 'roStruct'}) requires all {st.size} bytes to be readable on entry")
                site_locals[t.reg] = (k, t)
            local_struct_names = {t.name for _, t in site_locals.values()}
            site_local_arrays = {}
            for t in cm.arrays:
                if t.of and t.of[0] in local_struct_names:
                    raise gap(f"{callee.name} gets the array {t.name} behind a field of the local struct {t.of[0]}. That is not supported yet")
                if len(t.length) == 4 and t.length[0] != "x" and t.length[1] in local_struct_names:
                    raise gap(f"the length of {t.name}, which {callee.name} gets, stands in the local struct {t.length[1]}. That is not supported yet")
                if t.reg is None or t.reg not in sregs:
                    continue
                if i in self.jumps:
                    raise gap(f"a jump at the end into {callee.name} with a local array ({t.name} in x{t.reg}) is not supported yet")
                if len(t.length) != 1:
                    if t.length[0] in ("x", "end"):
                        raise gap(f"{callee.name} gets the local array {t.name} in x{t.reg} whose length is in a register. Only a local array of fixed length is supported yet")
                    raise gap(f"{callee.name} gets the local array {t.name} in x{t.reg} whose length stands in {t.length[1]}.{t.length[2]}. Only a local array of fixed length is supported yet")
                k, n, sz = sregs[t.reg], t.length[0], t.size
                total_sz = sz * n
                if sz not in (1, 2, 4, 8):
                    raise gap(f"{callee.name} gets a local array {t.name} with {sz * 8}-bit elements. Only 8-bit, 16-bit, 32-bit and 64-bit elements are supported on the own stack")
                if k < frame.sp:
                    raise gap(f"{callee.name} gets a local array {t.name} in x{t.reg} at stack offset {k}, which reaches below sp ({frame.sp})")
                if k + total_sz > N:
                    raise gap(f"{callee.name} gets a local array {t.name} in x{t.reg} (stack bytes {k}..{k + total_sz}), which reaches beyond the declared stack ({N})")
                if k % sz != 0 or 16 % sz != 0:
                    raise gap(f"{callee.name} gets a local array {t.name} in x{t.reg} at stack offset {k}, which has wrong alignment for {sz}-byte elements")
                for off, r, ssz in frame.slots:
                    if r < OWN and not (off + ssz <= k or k + total_sz <= off):
                        raise gap(f"{callee.name} gets a local array {t.name} at sp+{k - frame.sp} that overlaps saved register {'signed x30' if r == SIGNED_LR else f'x{r}'}")
                if not t.fill:
                    for idx in range(n):
                        elem_off = k + idx * sz
                        slot = by_off.get(elem_off)
                        if slot is None:
                            raise gap(f"{callee.name} gets a local array {t.name} at sp+{k - frame.sp} whose element {idx} (stack bytes {elem_off}..{elem_off + sz}) is not written before the call; "
                                      f"every element of a local array must be written before the call")
                        if slot[0] < OWN:
                            raise gap(f"{callee.name} gets a local array {t.name} at sp+{k - frame.sp} that overlaps saved register {'signed x30' if slot[0] == SIGNED_LR else f'x{slot[0]}'}")
                        if slot[1] != sz:
                            raise gap(f"{callee.name} gets a local array {t.name} whose {sz * 8}-bit element {idx} is covered by a {slot[1] * 8}-bit stack slot")
                site_local_arrays[t.reg] = (k, t)
            areas = [(k, t.struct.size, t.writes, "struct", t) for k, t in site_locals.values()] + \
                    [(k, t.size * t.length[0], t.writes, "array", t) for k, t in site_local_arrays.values()]
            for a_idx in range(len(areas)):
                k1, sz1, wr1, kind1, t1 = areas[a_idx]
                for b_idx in range(a_idx + 1, len(areas)):
                    k2, sz2, wr2, kind2, t2 = areas[b_idx]
                    if not (k1 + sz1 <= k2 or k2 + sz2 <= k1):
                        if wr1 or wr2:
                            if k1 == k2 and kind1 == kind2 == "struct":
                                raise gap(f"{callee.name} gets the same local struct (stack offset {k1}) twice as {t1.name} and {t2.name}")
                            if kind1 == kind2 == "struct":
                                raise gap(f"{callee.name} gets overlapping local structs {t1.name} (bytes {k1}..{k1 + sz1}) and {t2.name} (bytes {k2}..{k2 + sz2})")
                            if k1 == k2 and kind1 == kind2 == "array":
                                raise gap(f"{callee.name} gets the same local array (stack offset {k1}) twice as {t1.name} and {t2.name}, and at least one is written")
                            raise gap(f"{callee.name} gets overlapping local {kind1} {t1.name} (bytes {k1}..{k1 + sz1}) and local {kind2} {t2.name} (bytes {k2}..{k2 + sz2}), and at least one is written")
                        self.local_ro_overlap.add(i)
            if site_locals:
                self.locals[i] = site_locals
            if site_local_arrays:
                self.local_arrays[i] = site_local_arrays

    def moves(self, p):
        """What each instruction of a way writes and reads, last one first, with the places of the function's own values.
        Saving a register for the caller asks nothing of its value."""
        frame, out = self.frame[p.words[0]], []
        for i in p.words[:p.before_ret]:
            step = self.steps[i]
            writes, reads, before = set(step.writes), set(step.reads), frame
            if self.rows[i].tag in ("paciasp", "autiasp"):
                if self.stack or self.has_sign:
                    frame = self.over(frame, i)
                writes, reads = {30}, set()
            elif self.stack:
                frame = self.over(frame, i)
                places = [(before.sp + off, r) for off, r in on_stack(step) if before.sp + off < self.stack]
                if places and self.rows[i].tag.startswith("st"):
                    writes |= {OWN + k for k, _ in places}
                    reads = {r for _, r in places if not (18 <= r <= 30 and r not in before.dirty) and not (r == 30 and before.lr_signed)}
                elif places:
                    reads |= {x for k, _ in places if (x := before.saved(k)) >= OWN}
            out.append((writes, reads))
        return reversed(out)

    def reg(self, cut):
        """The registers among what is read behind a cut."""
        return [r for r in sorted(self.live[cut]) if r < OWN]

    def var(self, r):
        return f"x{r}" if r < OWN else f"own{self.owns.index(r) + 1}"

    def pick(self, name, now, then):
        """`Saves` for the places that count at the next cut."""
        order = [now.slots.index(p) for p in then.slots]
        return name if order == list(range(len(now.slots))) else f"({name}.pick {order} rfl)"

    def _live(self):
        """Registers that are read behind a cut before they are written."""
        self.live = {c: frozenset() for c in self.cuts}
        while True:
            new = {c: frozenset() for c in self.cuts}
            for i, c in self.sites.items():
                if i in self.jumps:
                    new[i] = frozenset(self.given[i])
                    continue
                m = self.callees[c].m
                site_locals = self.locals.get(i, {})
                site_local_arrays = self.local_arrays.get(i, {})
                written_own = {OWN + k + foff for k, t in site_locals.values() if t.writes for _, _, foff in t.struct.fields}
                written_own |= {OWN + k + idx * t.size for k, t in site_local_arrays.values() if t.writes for idx in range(t.length[0])}
                read_own = {OWN + k + foff for k, t in site_locals.values() if not t.fill for _, _, foff in t.struct.fields}
                read_own |= {r for off, r, _ in self.frame[i].slots if r >= OWN and any(k <= off < k + t.struct.size for k, t in site_locals.values() if not t.fill)}
                read_own |= {OWN + k + idx * t.size for k, t in site_local_arrays.values() if not t.fill for idx in range(t.length[0])}
                behind = self.live[i + 1] - ({m.returns[1]} if m.returns else set()) - written_own
                if lost := {r for r in behind if r < 19 or r == 30}:
                    raise Gap(i + 1, self.rows[i + 1].tag, "input", f"behind the call the function reads x{min(lost)}, which {c} may change" +
                              ("" if m.returns else ". The description of " + c + " says that it returns nothing"))
                new[i] = frozenset(behind | self.given[i] | read_own)
            for i in self.vectors:
                new[i] = frozenset(self.live[i + 1] | self.vector_base(i))
            for p in self.program.paths:
                live = set(self.live[p.stop]) if isinstance(p, Segment) else set(self.result)
                for writes, reads in self.moves(p):
                    live = live - writes | reads
                new[p.words[0]] |= live
            new = {c: r - {31} for c, r in new.items()}
            if new == self.live:
                break
            self.live = new
        # What nobody reads again is forgotten.
        self.frame = {c: changed(f, slots=tuple(p for p in f.slots if p[1] < OWN or p[1] in self.live[c])) if c in self.live else f for c, f in self.frame.items()}
        self.owns = sorted({r for f in self.frame.values() for _, r, _ in f.slots if r >= OWN})
        if self.owns and self.reached:
            i = next(i for i, f in sorted(self.frame.items()) if any(r >= OWN for _, r, _ in f.slots))
            raise Gap(i, self.rows[i].tag, "memory", f"the function keeps a value of its own on the stack here, and {sorted(set(self.sites.values()))[0]} is only assumed. Both together are not supported yet")

    def _addr_uses(self):
        """`addExtend` instructions whose result flows into a memory base or pointer use."""
        def step_back(cur, i):
            row, step = self.rows[i], self.steps[i]
            f, gen = row.fields, set()
            if step.access and step.access[0] != 31:
                gen.add(step.access[0])
                if self.writer.m.position and row.tag.startswith("st"):
                    lanes = step.access[2]
                    gen.update(lanes if isinstance(lanes, tuple) else (lanes,))
            if row.tag == "orr" and f[0] and f[1] == f[3] == 0 and f[4] == 31 and f[5] in cur and f[2] < 31:
                gen.add(f[2])
            elif row.tag in ("addImm", "subImm") and f[0] and f[1] in cur and f[2] < 31:
                gen.add(f[2])
            elif row.tag in ("addShift", "addExtend") and f[0] and f[5] in cur and f[4] < 31:
                gen.add(f[4])
            elif row.tag in ("csel", "csinc") and f[0] and f[4] in cur:
                gen.update(r for r in (f[1], f[3]) if r < 31)
            return (cur - step.writes) | gen

        need = {c: set() for c in self.cuts}
        while True:
            new = {c: set() for c in self.cuts}
            for i, c in self.sites.items():
                ptrs = {t.reg for t in self.callees[c].all if t.reg is not None}
                new[i] |= ptrs if i in self.jumps else ptrs | {r for r in need[i + 1] if 19 <= r < 30}
            for i in self.vectors:
                new[i] |= need[i + 1] | self.vector_base(i)
            for p in self.program.paths:
                cur = set(need[p.stop]) if isinstance(p, Segment) else set()
                for i in reversed(p.words[:p.before_ret]):
                    cur = step_back(cur, i)
                new[p.words[0]] |= cur
            if new == need:
                break
            need = new
        self.addr_words = set()
        for p in self.program.paths:
            cur = set(need[p.stop]) if isinstance(p, Segment) else set()
            for i in reversed(p.words[:p.before_ret]):
                row = self.rows[i]
                if row.tag == "addExtend" and row.fields[0] and row.fields[5] in cur:
                    self.addr_words.add(i)
                cur = step_back(cur, i)

    def _kinds(self):
        """What the registers hold at each cut: the address of a struct, a position in an array, or a number."""
        m, first = self.writer.m, {}
        for t in self.writer.all:
            if t.reg is not None:
                first[t.reg] = ("base", t.name, 0) if t.struct else ("start", t.name)
                if not t.struct and t.length[0] == "end":
                    first[t.length[1]] = ("end", t.name)
        for _, _, r in m.numbers:
            first.setdefault(r, RAW)
        if unknown := self.live[0] - first.keys():
            raise Gap(0, self.rows[0].tag, "input", f"the function reads x{min(unknown)}, but the memory line has no argument there")
        self.kinds = {0: {r: first[r] for r in self.live[0]}}
        while True:
            before = {c: dict(k) for c, k in self.kinds.items()}
            before_filled = {c: dict(f) for c, f in self.filled.items()}
            for i, c in self.sites.items():
                if i not in self.jumps and i in self.kinds:
                    written_own = {OWN + k + foff for k, t in self.locals.get(i, {}).values() if t.writes for _, _, foff in t.struct.fields}
                    written_own |= {OWN + k + idx * t.size for k, t in self.local_arrays.get(i, {}).values() if t.writes for idx in range(t.length[0])}
                    self.kinds[i + 1] = {r: (RAW if r in written_own else self.kinds[i][r]) if r >= 19 else RAW for r in self.live[i + 1]}
                    if self.fills and i in self.filled:
                        post_f = dict(self.filled[i])
                        callee = self.callees[c]
                        struct_owner = {}
                        for t in callee.m.structs:
                            if t.reg is not None and t.reg in self.kinds[i]:
                                knd = self.kinds[i][t.reg]
                                if knd[0] == "base" and not knd[2]:
                                    mine = self.writer.thing(knd[1])
                                    struct_owner[t.name] = mine
                                    if mine.fill:
                                        if not t.fill:
                                            raise Gap(i, "bl", "memory", f"{callee.name} reads its {t.name}, which is the outStruct {mine.name} here. An outStruct has no read permission")
                                        post_f[mine.name] = tuple((foff, fsize, fname) for fname, fsize, foff in mine.struct.fields)
                        for t in callee.m.arrays:
                            mine = None
                            if t.reg is not None and t.reg in self.kinds[i]:
                                knd = self.kinds[i][t.reg]
                                if knd[0] == "start":
                                    mine = self.writer.thing(knd[1])
                            elif t.of and t.of[0] in struct_owner:
                                own_s = struct_owner[t.of[0]]
                                j = callee.index(*t.of)
                                mf = own_s.struct.fields[j][0]
                                mine = next((x for x in self.writer.all if x.of == (own_s.name, mf) and not x.struct), None)
                            if mine is not None and mine.fill:
                                if not t.fill:
                                    raise Gap(i, "bl", "memory", f"{callee.name} reads its {t.name}, which is the outArray {mine.name} here. An outArray has no read permission")
                                if self.writer.is_fill_array(mine):
                                    post_f[mine.name] = tuple(range(mine.length[0]))
                        tracked = [ft for ft in self.fills if not self.writer.is_prefix(ft)]
                        if i + 1 not in self.filled:
                            self.filled[i + 1] = post_f
                        else:
                            self.filled[i + 1] = {ft.name: tuple(x for x in self.filled[i + 1][ft.name] if x in post_f[ft.name]) for ft in tracked}
            for i in self.vectors.keys() & self.kinds.keys():
                self.kinds[i + 1] = {r: self.kinds[i][r] for r in self.live[i + 1]}
                self.filled[i + 1] = {}
            for i, p in enumerate(self.program.paths):
                if p.words[0] in self.kinds and isinstance(p, Segment):
                    done, way, _ = self._reduce(i)
                    values = done.values | way.spilled
                    here = self.kinds.setdefault(p.stop, {})
                    for r in self.live[p.stop]:
                        at = pointer(values.get(r, ""))
                        if at is None:
                            kind = RAW
                        elif at[0] in ("base", "stack"):
                            kind = at
                        elif at[0] == "pos":
                            kind = ("start", at[1]) if at[2] == "0" else ("end", at[1]) if at[2] == f"m0.{at[1]}.length" else ("pos", at[1])
                        else:
                            kind = ("back_start", at[1], at[3]) if at[2] == "0" else ("back_pos", at[1], at[3])
                        old = here.get(r, kind)
                        if old != kind:
                            if {old[0], kind[0]} <= {"start", "pos", "end"} and old[1] == kind[1]:
                                kind = ("pos", old[1])
                            elif {old[0], kind[0]} <= {"start", "pos", "end", "back_start", "back_pos"} and old[1] == kind[1]:
                                bs = {x[2] for x in (old, kind) if x[0] in ("back_start", "back_pos")}
                                kind = ("back_pos", old[1], next(iter(bs))) if len(bs) == 1 else RAW
                            else:
                                kind = RAW
                        here[r] = kind
                    tracked = [t for t in self.fills if not self.writer.is_prefix(t)]
                    if tracked:
                        end_f = {t.name: (tuple((o, sz, fn) for o, sz, fn, _ in way.ws[t.name]) if t.struct
                                          else tuple(eidx for eidx, _ in way.ws[t.name])) for t in tracked}
                        if p.stop not in self.filled:
                            self.filled[p.stop] = end_f
                        else:
                            self.filled[p.stop] = {t.name: tuple(x for x in self.filled[p.stop][t.name] if x in end_f[t.name]) for t in tracked}
            if self.kinds == before and self.filled == before_filled:
                return

    def _check_prefix_loops(self):
        """Ensure every loop writing a prefixObj outArray writes one element after the other from 0."""
        prefixes = [t for t in self.fills if self.writer.is_prefix(t)]
        if not prefixes or not self.cycle_cuts:
            return
        reduced = []
        for idx, p in enumerate(self.program.paths):
            if p.words[0] in self.kinds:
                done, way, _ = self._reduce(idx)
                texts = {}
                for nm, _, shown in done.model:
                    expr = replace(shown, texts)
                    if len(expr) <= LONGEST:
                        texts[nm] = expr
                after = {r: replace(x, texts, True) for r, x in (done.values | way.spilled).items()}
                reduced.append((idx, p, way, after))
        for t in prefixes:
            for c in sorted(self.cycle_cuts):
                from_c = [(idx, p, way, after) for idx, p, way, after in reduced if p.words[0] == c]
                if not any(way.prefix_stores[t.name] for _, _, way, _ in from_c):
                    continue
                loop_ind = None  # ("pos", reg) or ("idx64", reg) or ("idx32", reg)
                for idx, p, way, after in from_c:
                    stores = way.prefix_stores[t.name]
                    is_back = isinstance(p, Segment) and p.stop == c
                    if not stores:
                        if is_back and loop_ind is not None:
                            kind_l, reg = loop_ind
                            cur_v = self.text(c, reg)
                            if after.get(reg) != cur_v:
                                raise Gap(p.words[0], self.rows[p.words[0]].tag, "memory",
                                          f"loop over outArray {t.name} advances the index without writing an element; only a loop writing one element after the other from 0 is supported")
                        continue
                    if len(stores) != 1:
                        raise Gap(stores[1][0], self.rows[stores[1][0]].tag, "memory",
                                  f"loop writes multiple elements of outArray {t.name} in one round; only a loop writing one element after the other from 0 is supported")
                    sword, idx_expr = stores[0]
                    found = None
                    if m := re.fullmatch(r"x(\d+)", idx_expr):
                        r = int(m[1])
                        if self.kinds[c].get(r) == ("pos", t.name):
                            found = ("pos", r)
                    elif m := re.fullmatch(r"x(\d+)\.toNat", idx_expr):
                        r = int(m[1])
                        if self.kinds[c].get(r) == RAW:
                            found = ("idx64", r)
                    elif m := re.fullmatch(r"\(BitVec\.setWidth 32 x(\d+)\)\.toNat", idx_expr):
                        r = int(m[1])
                        if self.kinds[c].get(r) == RAW:
                            found = ("idx32", r)
                    if found is None:
                        raise Gap(sword, self.rows[sword].tag, "memory",
                                  f"loop writes outArray {t.name} at index {idx_expr}; only a loop writing one element after the other from 0 is supported")
                    if loop_ind is None:
                        loop_ind = found
                    elif loop_ind != found:
                        raise Gap(sword, self.rows[sword].tag, "memory",
                                  f"loop writes outArray {t.name} with inconsistent index registers; only a loop writing one element after the other from 0 is supported")
                    if is_back:
                        kind_l, reg = found
                        nxt = after.get(reg, "")
                        if kind_l == "pos":
                            expected = position(t.name, plus(f"x{reg}", 1))
                            ok_step = (nxt == expected)
                        elif kind_l == "idx64":
                            ok_step = nxt in (f"x{reg} + 1#64", f"(x{reg} + 1#64)", f"1#64 + x{reg}", f"(1#64 + x{reg})")
                        else:
                            ok_step = (nxt == f"BitVec.setWidth 64 ((BitVec.setWidth 32 x{reg}) + 1#32)" or
                                       nxt == f"(BitVec.setWidth 64 ((BitVec.setWidth 32 x{reg}) + 1#32))")
                        if not ok_step:
                            raise Gap(sword, self.rows[sword].tag, "memory",
                                      f"loop over outArray {t.name} advances index to {nxt} instead of +1; only a loop writing one element after the other from 0 is supported")
                if loop_ind is None:
                    continue
                # Re-check any 0-store back-edges that appeared before loop_ind was found.
                kind_l, reg = loop_ind
                for idx, p, way, after in from_c:
                    if not way.prefix_stores[t.name] and isinstance(p, Segment) and p.stop == c:
                        if after.get(reg) != self.text(c, reg):
                            raise Gap(p.words[0], self.rows[p.words[0]].tag, "memory",
                                      f"loop over outArray {t.name} advances the index without writing an element; only a loop writing one element after the other from 0 is supported")
                # Check all entry edges into cycle cut c from outside c.
                entries = [(idx, p, way, after) for idx, p, way, after in reduced
                           if isinstance(p, Segment) and p.stop == c and p.words[0] != c]
                for idx, p, way, after in entries:
                    k_pre = len(way.prefix_stores[t.name]) if p.words[0] == 0 else None
                    if k_pre is None:
                        continue
                    ent = after.get(reg, "")
                    if kind_l == "pos":
                        ok_start = (ent == position(t.name, str(k_pre)))
                    else:
                        ok_start = (ent == f"{k_pre}#64")
                    if not ok_start:
                        raise Gap(c, self.rows[c].tag, "memory",
                                  f"loop over outArray {t.name} starts at {ent} instead of element {k_pre}; only a loop writing one element after the other from 0 is supported")

    def text(self, cut, r):
        kind = self.kinds[cut][r]
        is_v = len(kind) > 1 and isinstance(kind[1], str) and kind[1][-1] != "'" and self.writer.thing(kind[1]).var
        return {"base": lambda: block_address(kind[1], kind[2]), "start": lambda: position(kind[1], "0", var=is_v),
                "end": lambda: position(kind[1], f"m0.{kind[1]}.length", var=is_v),
                "pos": lambda: position(kind[1], self.var(r), var=is_v), "back_start": lambda: position(kind[1], "0", kind[2], var=is_v),
                "back_pos": lambda: position(kind[1], self.var(r), kind[2], var=is_v), "stack": lambda: f"(below s {self.stack} + BitVec.ofNat 64 {kind[1]})",
                "raw": lambda: self.var(r)}[kind[0]]()

    def variables(self, cut):
        slot_bits = {r: 8 * size for _, r, size in self.frame[cut].slots if size in (1, 2, 4)}
        return [(r, f"BitVec {slot_bits[r]}" if r in slot_bits else "Nat" if self.kinds[cut][r][0] in ("pos", "back_pos") else "BitVec 64") for r in sorted(self.live[cut]) if self.kinds[cut][r][0] in ("pos", "back_pos", "raw")]

    def fill_var(self, tname, key):
        return f"f_{tname}_{key}"

    def fill_vars(self, cut):
        out = []
        for t in self.fills:
            if t.struct:
                for o, sz, fn in self.filled[cut][t.name]:
                    out.append((t.name, fn, f"BitVec {8 * sz}", self.fill_var(t.name, fn)))
            elif self.writer.is_prefix(t):
                if cut != 0:
                    out.append((t.name, None, f"List (BitVec {8 * t.size})", f"ys_{t.name}"))
            else:
                for eidx in self.filled[cut][t.name]:
                    out.append((t.name, eidx, f"BitVec {8 * t.size}", self.fill_var(t.name, eidx)))
        return out

    def at(self, cut, result, memory, values, fill_vals=None):
        parts = []
        for r, kind in self.variables(cut):
            text = values[r]
            if kind == "Nat":
                at = pointer(text)
                k = self.kinds[cut][r]
                idx = plus(at[2], k[2]) if k[0] == "back_pos" and at[0] == "pos" else at[2]
                parts.append(atom(idx))
            else:
                parts.append(atom(text))
        for tn, key, _, v in self.fill_vars(cut):
            if fill_vals is not None:
                val = fill_vals[tn, key]
                parts.append(val if val == "[]" or val.startswith("[") else atom(val))
            else:
                parts.append(v)
        if self.vectors:
            parts += self.vector_args(cut, values)
        return " ".join([f"From{cut} {'base ' if self.anywhere else ''}plan E s m0 {result} {atom(memory) if memory[0] != '{' else memory}", *parts])

    def definition(self, cut):
        names = "".join(f" ({self.var(r)} : {kind})" for r, kind in self.variables(cut))
        names += "".join(f" ({v} : {ty})" for _, _, ty, v in self.fill_vars(cut))
        known = "".join(f" → t.g[{r}] = {self.text(cut, r)}" for r in self.reg(cut))
        if self.vectors:
            names, known = names + self.vector_names(cut), known + self.vector_facts(cut)
        frame, f = "", self.frame[cut]
        if self.framed:
            frame = f"(∃ k, Run E k s u) → "
            place = f"t.sp = below s {self.stack} + BitVec.ofNat 64 {f.sp} → KeptBut {sorted(f.dirty)} s t.g → Saves s {self.stack} {f.show(lambda r: self.text(cut, r))} t.V"
        else:
            place = "t.sp = s.regs.SP_EL0 → Kept 18 s t.g"
        if self.reached:
            frame = ""
        if self.fills:
            ws_parts = []
            for t in self.fills:
                if t.struct:
                    ws_parts.append("[" + ", ".join(f"⟨{o}, {sz}, {self.fill_var(t.name, fn)}⟩" for o, sz, fn in self.filled[cut][t.name]) + "]")
                elif self.writer.is_prefix(t):
                    ws_parts.append("[]" if cut == 0 else f"ys_{t.name}")
                else:
                    ws_parts.append("[" + ", ".join(f"({eidx}, {self.fill_var(t.name, eidx)})" for eidx in self.filled[cut][t.name]) + "]")
            state_pred = f"FillHere s m0 m {' '.join(ws_parts)} t.V"
        else:
            state_pred = "Here s m0 m t.V"
        key_h = "Pac.SameKey s u → " if self.signed else ""
        hlr_h = f" → t.g[30] = {SIGN_EXPR}" if f.lr_signed else ""
        site_img, bp, ba = ("(image base)", "(base : BitVec 64) ", "base ") if self.anywhere else ("image", "", "")
        said = [f"x{r} is the address of element x{r} of `{self.kinds[cut][r][1]}`" for r, _ in self.variables(cut) if self.kinds[cut][r][0] == "pos" and r < OWN]
        said += [f"x{r} is the address of `{self.kinds[cut][r][1]}`{f' plus {self.kinds[cut][r][2]} bytes' if self.kinds[cut][r][0] == 'base' and self.kinds[cut][r][2] else ''}" for r in self.reg(cut) if self.kinds[cut][r][0] in ("base", "start")]
        said += [f"x{r} is the address behind the last element of `{self.kinds[cut][r][1]}`" for r in self.reg(cut) if self.kinds[cut][r][0] == "end" and r < OWN]
        said += [f"x{r} is the stack address at offset {self.kinds[cut][r][1]}" for r in self.reg(cut) if self.kinds[cut][r][0] == "stack"]
        said += [f"x{r} is {self.kinds[cut][r][2]} {'element' if self.kinds[cut][r][2] == 1 else 'elements'} before element x{r} of `{self.kinds[cut][r][1]}`" for r, _ in self.variables(cut) if r < OWN and self.kinds[cut][r][0] == "back_pos"]
        said += [f"x{r} is {self.kinds[cut][r][2]} {'element' if self.kinds[cut][r][2] == 1 else 'elements'} before `{self.kinds[cut][r][1]}`" for r in self.reg(cut) if self.kinds[cut][r][0] == "back_start"]
        said = [x.replace("'`", "`") for x in said]
        return f"""/-- A call that stands at instruction {cut} with the memory `m` and these registers ends as `r` says.{' Register ' + '; '.join(said) + '.' if said else ''}{self.kept_values(cut)} -/
def From{cut} {bp}(plan : AccessPlan) (E : Env) (s : State) (m0 : Mem) (r : {self.writer.answer_type}) (m : Mem){names} : Prop :=
  ∀ {'(t : StateSnap), Library.Reached plan E (InAreas (touched s m0)) library s (site ' + site_img + ' ' + str(cut) + ') t → ' if self.reached else
     '(u : State) (t : StateSnap), ' + frame + 'At E (site ' + site_img + ' ' + str(cut) + ') u → atSnap s t u → ' + key_h}{place} → {state_pred}{hlr_h}{known} →
    Ended {ba}plan E s m0 r{'' if self.reached else ' u'}
"""

    def kept_values(self, cut):
        """A sentence about the values that the function keeps on its stack."""
        own = [(self.var(r), kind) for r, kind in self.variables(cut) if r >= OWN]
        return " On its stack the function keeps " + ", ".join(f"{x}, a place in `{self.kinds[cut][self.owns[int(x[3:]) - 1]][1]}`" if kind == "Nat" else x for x, kind in own) + "." if own else ""

    def _reduce(self, index):
        path = self.program.paths[index]
        words = path.words[:path.before_ret]
        cut = path.words[0]
        regs = self.reg(cut)
        edges, way = dict(path.edges), Way(self, index, path)

        def decision(i, word, row, values, nzcv, held, snap, g, read):
            taken = edges[word] == row.targets[0]

            def choose(prop):
                """The condition as the author sees it, and `decide prop = taken` from it."""
                short, same = way.settle(word, prop) or (prop, None)
                shown = short if taken else opposite(short)
                if m := re.fullmatch(r"m\.(\w+) ≠ none", shown):
                    way.exists(self.writer.thing(m[1]))
                    when = [f"have when{word} : {shown} := fun h => nomatch there_{m[1]}.symm.trans h"]
                else:
                    way.bind(f"when{word}", shown)
                    when = []
                if taken:
                    proof = f"(decide_eq_true when{word})"
                else:
                    undo = "=" in shown and "≠" in short and "¬" not in shown
                    proof = f"(decide_eq_false {f'(not_not_intro when{word})' if undo else f'when{word}'})"
                return when, f"(decide_eq_decide.mpr ({same})).trans {proof}" if same else proof

            if row.tag == "condBranch":
                if nzcv is None:
                    raise Gap(word, row.tag, "model", "a branch uses a condition that was set in front of the cut. That is not supported yet: choose another cut")
                cond, p = row.fields[-1], nzcv.word
                prop, proof = nzcv.compared.condition(cond)
                when, chosen = choose(prop)
                have = [*when, f"have guard{word} : ∃ fl, {snap}.fl = some fl ∧ condHolds {cond} fl = {str(taken).lower()} := by",
                        f"  have ready : condHolds {cond}#4 f{p} = decide ({prop}) := {proof}"]
                body = ([f"  exact ⟨f{p}, {held}, ready.trans ({chosen})⟩"] if held else
                        [f"  refine ⟨({snap}.fl.getD 0#4), rfl, ?_⟩", f"  have incoming : ({snap}.fl.getD 0#4) = f{p} := flags{p}",
                         "  rw [incoming]", f"  exact ready.trans ({chosen})"])
                return [*have, *body]
            reg = row.fields[-1]
            if reg not in values:
                raise Gap(word, row.tag, "model", f"undeclared operands [{reg}]")
            if row.tag in ("cbz", "cbnz"):
                sf = row.fields[0]
                prop = f"{scalar_value._read(values, reg, sf)} {'=' if row.tag == 'cbz' else '≠'} 0#{64 if sf else 32}"
                test = f"cbzIsZero {sf}#1 {reg} {g}"
                proof = f"CompareValue.{row.tag}{'X' if sf else 'W'} _ {reg} (by decide) operand"
            else:
                b5, b40 = row.fields[:2]
                prop, name = _bit(row, values, False)
                test = f"tbzIsZero {b5}#1 {b40}#5 {reg} {g}"
                proof = f"BranchValue.{name} _ {reg} (by decide) operand {b40} (by decide)"
            if row.tag in ("cbnz", "tbnz"):
                test = f"(!{test})"
            when, chosen = choose(prop)
            got = read(reg)
            if i > 0 and reg in way.inner.get(i - 1, ()) and "Vector.getElem_setIfInBounds_ne" not in got:
                got = got.replace("Vector.getElem_setIfInBounds_self", "Vector.getElem_setIfInBounds_ne, Vector.getElem_setIfInBounds_self")
            return [*when, f"have guard{word} : {test} = {str(taken).lower()} := by",
                    f"  have operand : {g}[{reg}] = {values[reg]} := {got}",
                    f"  exact ({proof}).trans ({chosen})"]

        entry = Entry({r: self.text(cut, r) for r in regs}, {r: f"h{r}" for r in regs} | ({31: "sp"} if self.framed else {}), "t", "t.g", None, True)
        done = reduce(self.program, index, words, entry, way, decisions=decision, plain=way.plain, bti=True)
        done.proof[:] = with_bounds(done.proof)
        return done, way, entry

    def matrix_read(self, way, full):
        """Specialize a straight-line word lookup to the entry registers and the natural index."""
        w, m = self.writer, self.writer.m
        if (len(self.program.paths) != 1 or w.kind != "none" or m.returns != (64, 0)
                or self.framed or self.signed or self.anywhere or m.calls):
            return ""
        for key, prop in way.known.items():
            hit = re.fullmatch(r"\(x(\d+) \+ x(\d+) \* x(\d+)\)\.toNat < m\.(\w+)\.length", full(prop))
            if hit and key.startswith("in"):
                break
        else:
            return ""
        a = w.thing(hit[4])
        if a.size != 8 or a.length[0] != "x" or a.length[3:] != (1, 64, False):
            return ""
        names = {r: n for n, b, r in m.numbers if b == 64}
        regs = list(map(int, hit.groups()[:3]))
        if not all(r in names for r in regs):
            return ""
        col, row, width = (names[r] for r in regs)
        length = a.length[2]
        want = f"{row}.toNat * {width}.toNat + {col}.toNat < {length}.toNat"
        # No projection through a disjunction, implication, binder or nested expression.
        parts = (m.requires or "").split(" ∧ ")
        if parts[-1] != want or re.search(r"[∨→↔∀∃()]", m.requires or ""):
            return ""                                       # Only a help: way0 asks for the bound itself.
        if len(way.binders) != 3 or full(way.binders[-1]) != f"(result : r = (m.{a.name}[{full(prop).split(' < ')[0]}]))":
            return ""
        col, row, width = (f"(s.regs.gpr[{r}])" for r in regs)
        args = ", ".join(f"arg_64 s {r} (by decide)" for r in sorted(set(regs + [a.length[1]])))
        return f"""
/-- At entry the required bound rules out wrap in both the multiply and the add. -/
theorem read0 (c : Ctx plan E s m0) {{r : BitVec 64}}
    (result : r = m0.{a.name}[{row}.toNat * {width}.toNat + {col}.toNat]?.getD 0) :
    {self.at(0, "r", "m0", {j: self.text(0, j) if j not in names else f"s.regs.gpr[{j}]" for j in self.live[0]})} := by
  have bound := c.call.required{'.2' * (len(parts) - 1)}
  simp only [{args}] at bound
  have lim := (s.regs.gpr[{a.length[1]}]).isLt
  have idx : ({col} + {row} * {width}).toNat = {row}.toNat * {width}.toNat + {col}.toNat := by
    rw [BitVec.toNat_add, BitVec.toNat_mul,
      Nat.mod_eq_of_lt (show {row}.toNat * {width}.toNat < 2^64 by omega),
      Nat.mod_eq_of_lt (by omega), Nat.add_comm]
  refine way0 c (by rw [idx, c.call.{a.name}_count, arg_64 s {a.length[1]} (by decide)]; exact bound) ?_ rfl
  simp only [← idx] at result
  rw [List.getElem?_eq_getElem (by rw [idx, c.call.{a.name}_count, arg_64 s {a.length[1]} (by decide)]; exact bound)] at result
  exact result
"""

    def way(self, index):
        path = self.program.paths[index]
        words, cut = path.words[:path.before_ret], path.words[0]
        done, way, entry = self._reduce(index)
        regs, n, w = self.reg(cut), len(words), self.writer

        args = way.loaded(n)
        out = f"(path{index}.out img t{args})"
        given = " ".join("rfl" if x.startswith("flags") else way.data.get(x, x) for x in self.program.arguments(path))
        memory = way.memory()
        done.proof.extend(way.bring(n, lambda k: f"(path{index}.after{words[k - 1]} img t{way.loaded(k)})" if k else "t"))
        open_ = f"dsimp only [{', '.join([f'path{index}.out', *(f'path{index}.after{x}' for x in reversed(words))])}]"
        lines, sp = way.pointer_to_stack(n, lambda k: f"(path{index}.after{words[k - 1]} img t{way.loaded(k)})" if k else "t") if self.framed else ([], None)
        done.proof.extend(lines)
        then = self.frame[path.stop] if isinstance(path, Segment) else way.frame
        way_signs = any(self.rows[w_].tag in ("paciasp", "autiasp") for w_ in words)
        if self.framed:
            kept_lines = self.kept(way, done, entry, out, n, then)
        elif way_signs:
            kept_lines = [
                f"have kept' : Kept 18 s {out}.g := fun j hj hi => by",
                "  by_cases ne30 : j = 30",
                f"  · subst ne30; exact (show {done.g}[30] = s.regs.gpr[30] from {done.read(30, entry.rules, n)})",
                f"  · exact (by simp (disch := omega) only [{rewrites(n)}] : {done.g}[j] = t.g[j]).trans (kept j hj hi)",
            ]
        else:
            kept_lines = [f"have kept' : Kept 18 s {out}.g := fun j hj hi =>",
                          f"  (by simp (disch := omega) only [{rewrites(n)}] : {done.g}[j] = t.g[j]).trans (kept j hj hi)"]
        body_line = (self.vector_body(index, given, out, path) if self.vectors else
                     f"have here' := here.own (path{index}.body (img := img) c.l c.good c.det s (InAreas (touched s m0)) t {given})" if self.reached else
                     f"obtain ⟨u', run1, here', ⟨snap', key'⟩, log⟩ := path{index}.body (img := img) c.l c.good c.det s (InAreas (touched s m0)) c.canSign.1 t {given} u here ⟨snap, key⟩" if self.has_sign else
                     f"obtain ⟨u', run1, here', snap', key', log⟩ := CertiFFI.Card.Entry.CallSafety.SignedCall.stepOwnKeepKey c.l (by decide +kernel) c.canSign.1 here snap key (fun _ l' => path{index}.body (img := img) l' c.good c.det s (InAreas (touched s m0)) t {given})" if self.signed else
                     f"obtain ⟨u', run1, here', snap', log⟩ := path{index}.body (img := img) c.l c.good c.det s (InAreas (touched s m0)) t {given} u here snap")
        proof = [*(['let img : Image := image base'] if self.anywhere else []), *done.proof, *kept_lines, body_line,
                 (f"have sp' : {out}.sp = below s {self.stack} + BitVec.ofNat 64 {way.frame.sp} := {sp}" if self.framed else
                  f"have sp' : {out}.sp = s.regs.SP_EL0 := by {open_}; exact sp"),
                 *([f"have slots' : Saves s {self.stack} {way.slot_list(then)} {out}.V := {self.pick(way.slots, way.frame, then) if self.stack else 'Saves.none _ _ _'}",
                    *([] if self.reached else ["have reach' : ∃ k, Run E k s u' := reach.elim fun _ r => ⟨_, r.append run1⟩"])] if self.framed else [])]
        if self.fills and isinstance(path, Segment):
            for t in self.fills:
                if w.is_prefix(t):
                    continue
                then_f = self.filled[path.stop][t.name]
                if t.struct:
                    order = [next(idx for idx, (o, _, _, _) in enumerate(way.ws[t.name]) if o == fo) for fo, _, _ in then_f]
                    if order != list(range(len(way.ws[t.name]))):
                        way.ws[t.name] = [way.ws[t.name][idx] for idx in order]
                        proof.append(f"have pick_f_{t.name} : {way.here_type(out, memory)} := {way.now}.pickFill (i := {w.at[t.name]}) rfl {order} rfl")
                        way.now = f"pick_f_{t.name}"
                else:
                    order = [next(idx for idx, (eidx, _) in enumerate(way.ws[t.name]) if eidx == fi) for fi in then_f]
                    if order != list(range(len(way.ws[t.name]))):
                        way.ws[t.name] = [way.ws[t.name][idx] for idx in order]
                        proof.append(f"have pick_f_{t.name} : {way.here_type(out, memory)} := {way.now}.pickFillArray (k := {w.at[t.name]}) rfl {order} rfl")
                        way.now = f"pick_f_{t.name}"
            proof.append(f"have now' : {way.here_type(out, memory)} := {way.now}")
        elif self.fills:
            finish_args = []
            need_call = any(w.is_fill_array(t) for t in self.fills)
            for t in self.fills:
                if t.struct:
                    fparts, fidxs = [], []
                    for fname, _, foff in t.struct.fields:
                        found = next(((idx, val) for idx, (o, _, _, val) in enumerate(way.ws[t.name]) if o == foff), None)
                        if found is None:
                            raise Gap(path.words[-1], "ret", "memory",
                                      f"at the return, field `{fname}` of outStruct `{t.name}` has not been written on this path")
                        idx, val = found
                        fparts.append(f"{self.name(fname)} := {val}")
                        fidxs.append(f"{idx} rfl")
                        way.cur[t.name, fname] = val
                        way.changed.add((t.name, fname))
                    rec = "{ " + ", ".join(fparts) + " }"
                    finish_args += [f"(y_{t.name} := {rec})", *fidxs]
                elif w.is_prefix(t):
                    cur_ys = way.prefix[t.name]
                    if cut == 0 and len(t.length) == 1:
                        k_written = len(way.prefix_stores[t.name])
                        if k_written != t.length[0]:
                            raise Gap(path.words[-1], "ret", "memory",
                                      f"at the return, element {k_written} of outArray `{t.name}` has not been written on this path")
                        finish_args.append(f"c.call.{t.name}_count.symm")
                    else:
                        lhs = f"([] : List (BitVec {8 * t.size})).length" if cur_ys == "[]" else f"{cur_ys}.length"
                        full_b = way.bind(f"full_{t.name}", f"{lhs} = m0.{t.name}.length")
                        finish_args.append(full_b)
                    way.cur[t.name] = cur_ys
                    way.changed.add(t.name)
                else:
                    nf = t.length[0]
                    evals, eidxs = [], []
                    for eidx in range(nf):
                        found = next(((idx, val) for idx, (fi, val) in enumerate(way.ws[t.name]) if fi == eidx), None)
                        if found is None:
                            raise Gap(path.words[-1], "ret", "memory",
                                      f"at the return, element {eidx} of outArray `{t.name}` has not been written on this path")
                        idx, val = found
                        evals.append(val)
                        eidxs.append(f"{idx} rfl")
                    finish_args += [*(f"(y_{t.name}_{eidx} := {val})" for eidx, val in enumerate(evals)), *eidxs]
                    way.cur[t.name] = "[" + ", ".join(evals) + "]"
                    way.changed.add(t.name)
            memory = way.memory(include_fills=True)
            call_arg = "c.call " if need_call else ""
            proof.append(f"have now' : Here s m0 {memory} {out}.V := finish_fill {call_arg}{way.now} {' '.join(finish_args)}")
        else:
            proof.append(f"have now' : Here s m0 {memory} {out}.V := {way.now}")
        pass_hlr = isinstance(path, Segment) and self.frame[path.stop].lr_signed
        if pass_hlr:
            proof.append(f"have hlr' : {out}.g[30] = {SIGN_EXPR} := (show {done.g}[30] = {SIGN_EXPR} from {done.read(30, entry.rules, n)})")
        slots, hlr = "slots' " if self.framed else "", "hlr' " if pass_hlr else ""
        hide = f"generalize {out} = last at {'here' if self.reached else 'snap'}' sp' now' kept' {slots}{hlr}"

        def answer(reg):
            return f"(show {done.g}[{reg}] = {done.values[reg]} from {done.read(reg, entry.rules, n)})"

        raw_after = done.values | way.spilled
        roots = list(way.binders)
        if isinstance(path, Segment):
            roots.append(memory)
            for r in sorted(self.live[path.stop]):
                if r not in raw_after:
                    raise Gap(words[-1], self.rows[words[-1]].tag, "model", f"the tool does not know the value of x{r} at the end of this way")
                roots.append(raw_after[r])
            if self.fills:
                for t in self.fills:
                    if t.struct:
                        roots.extend(val for _, _, _, val in way.ws[t.name])
                    elif w.is_prefix(t):
                        roots.append(way.prefix[t.name])
                    else:
                        roots.extend(val for _, val in way.ws[t.name])
            shown_ret, why_ret, gives = None, None, None
        else:
            shown_ret, why_ret = None, None
            if w.m.returns:
                bits, r = w.m.returns
                if r not in done.values:
                    raise Gap(path.words[-1], "ret", "model", f"the tool does not know the value of x{r} at the return")
                shown_ret, why_ret = way.spoken(path.words[-1], done.values[r]) if bits == 64 else way.low(done.values[r], bits)
                roots.append(shown_ret)
            gives = {"all": memory, "none": None}.get(w.kind, "{ " + ", ".join(
                f"{t.name} := " + (way.cur[t.name] if not t.struct else self.struct_now(way, t)) for t in w.all if t.writes) + " }")
            if gives:
                roots.append(gives)
        needed = set()
        for s in roots:
            needed.update(_VAR_RE.findall(s))
        for name, _, sh in reversed(done.model):
            if name in needed:
                needed.update(_VAR_RE.findall(sh))
        uses = {}
        for s in [*roots, *(sh for nm, _, sh in done.model if nm in needed)]:
            for nm in _VAR_RE.findall(s):
                uses[nm] = uses.get(nm, 0) + 1
        texts, named, escapes = {}, {}, set()
        for name, _, sh in done.model:
            expr = replace(sh, texts)
            if len(expr) > LONGEST:
                raise Gap(cut, self.rows[cut].tag, "model", "one of the values that the code computes here is too long to write out")
            at = pointer(expr)
            if (at and at[0] == "stack") or "below s " in expr or any(u in escapes for u in _VAR_RE.findall(expr)):
                escapes.add(name)
            if name in needed and uses.get(name, 0) >= 2 and len(expr) >= LONG:
                named[name] = expr
            else:
                texts[name] = expr

        def full(text):
            return replace(text, texts)

        def check_escape(word, text):
            way.no_stack_escape(word, text)
            if any(u in escapes for u in _VAR_RE.findall(text)):
                way.no_stack_escape(word, "below s ")

        def used_named(text):
            if not named:
                return []
            got = set(_VAR_RE.findall(text)) & named.keys()
            if not got:
                return []
            for nm in reversed(list(named)):
                if nm in got:
                    got.update(_VAR_RE.findall(named[nm]))
            return [nm for nm in named if nm in got]

        after = {r: replace(x, texts, True) for r, x in raw_after.items()}
        check_escape(words[-1] if words else cut, full(memory))
        for r, val in after.items():
            if r >= OWN:
                check_escape(words[-1] if words else cut, val)
        if isinstance(path, Segment):
            left, values = self.reg(path.stop), {}
            for r in sorted(self.live[path.stop]):
                if self.kinds[path.stop][r] == RAW:
                    check_escape(words[-1], after[r])
                values[r] = after[r]
            if self.fills:
                fill_vals, raw_fill_vals = {}, {}
                for t in self.fills:
                    if t.struct:
                        for _, _, fn, val in way.ws[t.name]:
                            fill_vals[t.name, fn] = full(val)
                            raw_fill_vals[t.name, fn] = val
                    elif w.is_prefix(t):
                        fill_vals[t.name, None] = full(way.prefix[t.name])
                        raw_fill_vals[t.name, None] = way.prefix[t.name]
                    else:
                        for eidx, val in way.ws[t.name]:
                            fill_vals[t.name, eidx] = full(val)
                            raw_fill_vals[t.name, eidx] = val
            else:
                fill_vals, raw_fill_vals = None, None
            if fill_vals:
                for val in fill_vals.values():
                    check_escape(words[-1] if words else cut, val)
            next_expr = self.at(path.stop, 'r', full(memory), values, fill_vals)
            way.binders.append(f"(next : {next_expr})")
            for r in left:
                k = self.kinds[path.stop][r]
                at = pointer(done.values[r])
                if k[0] == "back_pos" and at and at[0] == "pos":
                    self.writer.uses_items = True
                    is_v = k[1][-1] != "'" and self.writer.thing(k[1]).var
                    arr = f"({k[1]}Array s)" if is_v else f"{k[1]}Array"
                    proof.append(f"have left{r} : {out}.g[{r}] = {position(k[1], plus(at[2], k[2]), k[2], var=is_v)} := ({answer(r)}).trans (itemAt_eq_back s {arr} {atom(at[2])} {k[2]})")
                else:
                    proof.append(f"have left{r} : {out}.g[{r}] = {done.values[r]} := {answer(r)}")
            proof.append(hide + " ".join(f"left{r}" for r in left))
            if used_named(next_expr):
                local_vals = {r: replace(raw_after[r], {}, True) for r in sorted(self.live[path.stop])}
                proof.append(f"have next : {self.at(path.stop, 'r', memory, local_vals, raw_fill_vals)} := next")
            hlr_arg = "hlr' " if pass_hlr else ""
            if self.reached:
                proof.append(f"exact next last {self.pass_on(True)} {hlr_arg}" + " ".join(f"left{r}" for r in left))
            else:
                next_ = f"next u' last {self.pass_on(True)} {hlr_arg}" + " ".join(f"left{r}" for r in left) + (self.vector_pass(path.stop) if self.vectors else "")
                proof += self.continue_at(next_, "w", "log", "rest")
            tells = f"on to instruction {path.stop}"
        else:
            shown = shown_ret
            if w.m.returns:
                bits, r = w.m.returns
                text = done.values[r]
                check_escape(path.words[-1], full(text))
                why = why_ret
                proof.append(f"have value : reg {bits} {out}.g {r} = {shown} := " + ((f"({answer(r)}).trans ({why})" if why else answer(r)) if bits == 64 else
                             f"(reg_low _ {r} (by decide) (by decide)).trans ((congrArg (BitVec.extractLsb' 0 {bits}) {answer(r)}).trans ({why}))"))
            same = []
            if w.kind == "some":
                same = [way.bind(f"same_{t.name}", f"m.{t.name} = m0.{t.name}", " := by rfl") for t in w.all if not t.writes]
            if w.kind == "none":
                same = [way.bind("same", "m = m0", " := by rfl")]
            whole = f"({full(shown)}, {full(gives)})" if shown and gives else full(shown or gives)
            way.binders.append(f"(result : r = {whole})")
            proof.append(hide + ("value" if shown else ""))
            if used_named(whole):
                whole_local = f"({shown}, {gives})" if shown and gives else (shown or gives)
                proof.append(f"have result : r = {whole_local} := result")
            proof.append("subst result")
            fix = {"all": "now'", "none": "(same ▸ now')", "some": f"(by simp only [After.on, {', '.join('← ' + x for x in same)}]; exact now')"}[w.kind]
            if self.reached:
                proof.append(f"exact ⟨{path.words[-1]}, last, here', by decide +kernel, sp'.trans (FrameSlots.top _ _).symm, fun j hj lo ne => kept' j hj lo (by simpa using ne), {'value, ' if shown else ''}{fix}⟩")
            else:
                end = (f"_, u', last, run1, .inl ⟨{path.words[-1]}, here', by decide +kernel⟩" if self.jumps else
                       f"{path.words[-1]}, _, u', last, run1, here', by decide +kernel")
                kept = "sp'.trans (FrameSlots.top _ _).symm, fun j hj lo => kept' j hj lo (fun h => nomatch h)" if self.framed else "sp', kept'"
                proof.append(f"exact ⟨{end}, snap', log, {kept}, {'value, ' if shown else ''}{fix}⟩")
            tells = "to the return"
        names = "".join(f" {{{self.var(r)} : {kind}}}" for r, kind in self.variables(cut))
        names += "".join(f" {{{v} : {ty}}}" for _, _, ty, v in self.fill_vars(cut))
        if self.vectors:
            names += self.vector_names(cut).replace("(", "{").replace(")", "}")
        # What Lean finds itself stands last, so that an author gives the others in order.
        def format_binder(b):
            fb = full(b)
            ordered = used_named(fb)
            if not ordered:
                return f"\n    {fb}"
            prefix, rest = fb.split(" : ", 1)
            lets = "".join(f"\n      let {nm} : BitVec 64 := {named[nm]}" for nm in ordered)
            return f"\n    {prefix} :{lets}\n      {rest}"

        body = "".join(format_binder(b) for b in sorted(way.binders, key=lambda b: b.endswith(":= by rfl)")))
        head = (f"theorem way{index} (c : Ctx {'base ' if self.anywhere else ''}plan E s m0) {{r : {w.answer_type}}} {{m : Mem}}{names}{body} :\n    "
                + self.at(cut, "r", "m", {r: self.text(cut, r) for r in self.live[cut]}))
        k = " key" if self.signed else ""
        intro_base = ("t here sp kept slots now" if self.reached else
                      f"u t reach here snap{k} sp kept slots now" if self.framed else
                      f"u t here snap{k} sp kept now") + (" hlr" if self.frame[cut].lr_signed else "")
        return f"""/-- From instruction {cut} {tells}, through {n} instructions. -/
{head} := by
  intro {intro_base} {' '.join(f'h{r}' for r in regs)}{self.vector_intro(cut) if self.vectors else ''}
{indent(chr(10).join(proof), '  ')}
""" + self.matrix_read(way, full)

    def continue_at(self, next_, state, log, rest):
        """Prepend a segment or BL to the run ending at either kind of exit."""
        index, end = ("", "stop") if self.jumps else ("i, ", "at2, ret")
        return [f"obtain ⟨{index}k, {state}, o, run2, {end}, snap2, log2, {rest}⟩ := {next_}",
                f"exact ⟨{index}_, {state}, o, run1.append run2, {end}, snap2, {log}.append log2, {rest}⟩"]

    def pass_on(self, primed):
        k = ["key"] if self.signed else []
        names = ["here", "sp", "kept", "slots", "now"] if self.reached else ["reach", "here", "snap", *k, "sp", "kept", "slots", "now"] if self.framed else ["here", "snap", *k, "sp", "kept", "now"]
        return " ".join(n + "'" * primed for n in names)

    def kept(self, way, done, entry, out, n, then):
        """The registers from 18 on behind this way: those that it has loaded again are as at the call."""
        before, after = self.frame[way.path.words[0]].dirty, then.dirty
        touched = {r for i in way.path.words[:n] for r in self.steps[i].writes if 18 <= r < 31}
        if any(self.rows[i].tag in ("paciasp", "autiasp") for i in way.path.words[:n]):
            touched.add(30)
        lines = [f"have kept' : KeptBut {sorted(after)} s {out}.g := fun j hj lo no => by"]
        lines += [f"  have ne{r} : j ≠ {r} := fun h => no (by simp [h])" for r in sorted(after)]
        for r in sorted((before | touched) - after):
            lines += [f"  by_cases ne{r} : j = {r}", f"  · subst ne{r}; exact (show {done.g}[{r}] = s.regs.gpr[{r}] from {done.read(r, entry.rules, n)})"]
        rules = f"[{rewrites(n)}]"
        lines += [f"  refine Eq.trans (b := t.g[j]) ?_ (kept j hj lo (by simp only [List.mem_cons, List.not_mem_nil, or_false]{' at no ⊢' if self.reached and after else ''}; omega))" if before else
                  "  refine Eq.trans (b := t.g[j]) ?_ (kept j hj lo (fun h => nomatch h))",
                  f"  show {done.g}[j] = t.g[j]", f"  simp (disch := omega) only {rules}"]
        return lines

    # --- a call
    def moved_call(self, i, callee):
        """For `anywhere`: the proof that the `bl` at instruction i goes to the called function, and the address of that function in the file."""
        C, co = f"OpenDoor.{callee}", self.callee_pcs[callee]
        return (f"(by change Layout.callOK (base + {self.pc:#x}#64) listing {i} (base + {co:#x}#64 + {C}.listing.entry) = true; rw [show base + {co:#x}#64 + {C}.listing.entry = base + {co:#x}#64 from by simp [{C}.listing], CertiFFI.Card.Entry.CallSafety.SignedCall.callOK_shift]; decide +kernel)", co)

    def call(self, i):
        jump = i in self.jumps
        w, frame = self.writer, self.frame[i]
        callee = self.callees[self.sites[i]]
        C, cm, N = f"OpenDoor.{callee.name}", callee.m, self.stack
        assumed, model = callee.name in w.m.assumes, f"{f'OpenDoor.{callee.name}'}.model" if callee.name in w.m.assumes else "f"
        regs, kinds = self.reg(i), self.kinds[i]

        def gap(reason):
            return Gap(i, self.rows[i].tag, "memory", reason)
        for nname, _, r in cm.numbers:
            if kinds[r][0] == "stack":
                raise gap(f"{callee.name} gets a number ({nname}) in x{r}, not the address of a local variable on the stack")
        has_local_structs = bool(self.locals.get(i))
        has_local_arrays = bool(self.local_arrays.get(i))
        has_local = has_local_structs or has_local_arrays
        use_local_rows = (has_local and bool(cm.arrays)) or (i in self.local_ro_overlap)
        binders, owners, cells, struct_entries, inner, local_structs = [], [], [], [], [], []
        pairs = {}
        for j_idx, t in enumerate(cm.structs):
            kind = kinds[t.reg]
            if kind[0] == "stack":
                k_loc = kind[1]
                st = t.struct
                if t.fill:
                    fvals = [f"{name(fname)} := 0#{8 * fsize}" for fname, fsize, _ in st.fields]
                    read_pf = "(fun h => by rcases h with h | h <;> cases h)"
                else:
                    slot_idx = {off: idx for idx, (off, _, _) in enumerate(frame.slots)}
                    fvals, fparts = [], []
                    for fname, fsize, foff in st.fields:
                        own_r = OWN + k_loc + foff
                        if kinds[own_r] != RAW:
                            raise gap(f"{callee.name} gets a local struct {t.name} whose field {fname} holds a pointer; that is not supported yet")
                        fvals.append(f"{name(fname)} := {self.var(own_r)}")
                        fsuf = {8: "X", 4: "W", 2: "H", 1: "B"}[fsize]
                        fparts.append(f"slots.part{fsuf} rfl {slot_idx[k_loc + foff]} rfl")
                    read_pf = f"(fun _ => ⟨present_of_saves slots rfl, ⟨{', '.join([*fparts, 'trivial'])}⟩⟩)"
                rec = "{ " + ", ".join(fvals) + " }"
                inner.append(f"{t.name} := " + (f"some {rec}" if t.null else rec))
                here = f"{C}.{t.name}Cells {rec}"
                cells.append(f"some ({here})" if t.null else f"({here})")
                owners.append(f"Owner.stack {k_loc}")
                struct_entries.append(("local", t,
                    f"handed_at enter (by decide) (by decide) h{t.reg}",
                    f"Hand.onStack{'Some' if t.null else ''} {C}.{t.name}Block enter c.call.room (by decide) (by decide) h{t.reg} "
                    f"(by decide) (by decide) (by decide) (by decide) (by decide) (by decide) {read_pf}"))
                local_structs.append((j_idx, k_loc, t))
                continue
            if kind[0] != "base" or kind[2]:
                raise gap(f"{callee.name} gets the struct {t.name} in x{t.reg}. The memory line names no struct that begins at the address there")
            mine = w.thing(kind[1])
            if mine.name in pairs:
                raise gap(f"{callee.name} gets {mine.name} twice. That is not supported yet")
            if (mine.struct.size, mine.struct.align, [f[1:] for f in mine.struct.fields]) != (t.struct.size, t.struct.align, [f[1:] for f in t.struct.fields]):
                raise gap(f"{callee.name} gets {mine.name} as its {t.name}. Write the same struct line, with the same fields, in both descriptions")
            if t.writes and not mine.writes:
                raise gap(f"{callee.name} writes its {t.name}, which is {mine.name} here. Then this function writes it, too: rwStruct")
            if t.writes and t.null and not mine.null:
                raise gap(f"{callee.name} writes its {t.name}, which may be NULL, and {mine.name} here may not. That is not supported yet")
            if mine.fill and not t.fill:
                raise gap(f"{callee.name} reads its {t.name}, which is the outStruct {mine.name} here. An outStruct has no read permission")
            pairs[mine.name] = t
            if mine.fill:
                rec = "{ " + ", ".join(f"{name(g)} := 0#{8 * fsize}" for g, fsize, _ in t.struct.fields) + " }"
                inner.append(f"{t.name} := {rec}")
                cells.append(f"({C}.{t.name}Cells {rec})")
                k = w.at[mine.name]
                owners.append(f"Owner.obj {k - 1}" if has_local else k - 1)
                ws_mine = "[" + ", ".join(f"⟨{foff}, {fsize}, {self.fill_var(mine.name, fname)}⟩" for foff, fsize, fname in self.filled[i][mine.name]) + "]"
                struct_entries.append(("obj", t, "rfl", f"Hand.fill (y := {C}.{t.name}Cells {rec}) (ws := {ws_mine}) enter c.call.{mine.name}_given rfl (by decide) (by decide) h{t.reg}"))
                continue
            there = mine.null and not t.null
            old = f"y_{mine.name}" if there else f"m.{mine.name}"
            if there:
                binders += [f"{{y_{mine.name} : {mine.struct.name}}}", f"(there_{mine.name} : m.{mine.name} = some y_{mine.name})"]

            def fields(x, a=mine, b=t):
                return "{ " + ", ".join(f"{name(g)} := {x}.{name(f)}" for (f, *_), (g, *_) in zip(a.struct.fields, b.struct.fields)) + " }"
            both = mine.null and t.null
            inner.append(f"{t.name} := " + (f"{old}.map fun y => {fields('y')}" if both else f"some {fields(old)}" if t.null else fields(old)))
            here = f"{old}.map {mine.name}Cells" if both else f"{mine.name}Cells {old}"
            cells.append(f"some ({here})" if t.null and not both else f"({here})")
            k = w.at[mine.name]
            owners.append(f"Owner.obj {k - 1}" if has_local else k - 1)
            use = ".inr rfl" if mine.writes else ".inl rfl"
            may = "(fun _ => by decide)" if mine.writes else "(fun h => absurd rfl h)"
            tail = f"({use}) rfl {may} (by decide) (by decide) (by decide) h{t.reg}"
            if both:
                struct_entries.append(("obj", t, "rfl",
                    f"Hand.maybe enter (fun z e => (Option.map_eq_some_iff.mp e).elim fun _ q => "
                    f"({mine.name}_there now q.1).elim fun y0 h => ⟨_, c.call.{mine.name}_given y0 h⟩) "
                    f"(fun e => ({mine.name}_is c.call now).mpr (Option.map_eq_none_iff.mp e)) (now.holds _ (List.mem_of_getElem? (i := {k}) rfl)) {tail}"))
            else:
                slot = f"{mine.name}_slot (m0 := m0) (s := s) there_{mine.name}" if there else "rfl"
                given = f"(c.call.{mine.name}_given _ ({mine.name}_there now there_{mine.name}).choose_spec)" if mine.null else f"c.call.{mine.name}_given"
                struct_entries.append(("obj", t, slot,
                    f"Hand.{'some' if t.null else 'block'} enter {given} (now.holds _ (List.mem_of_getElem? (i := {k}) {f'({slot})' if there else 'rfl'})) {tail}"))
        rows = self.rows_given(i, callee, pairs, gap)
        local_arrays = []
        for a_idx, row_entry in enumerate(rows):
            rkind, info, ys_expr, _, _, premises, _ = row_entry
            binders += premises
            inner.append(f"{info[1].name} := {ys_expr}")
            if rkind == "local":
                local_arrays.append((a_idx, info[0], info[1]))
        numbers = [self.text(i, r) if b == 64 else f"(BitVec.setWidth {b} {self.text(i, r)})" for _, b, r in cm.numbers]
        given = f"({{ {', '.join(inner)} }} : {C}.Mem)"
        gives = f"({model} {given}{''.join(' ' + atom(x) for x in numbers)})"
        written = f"{gives}.2" if cm.returns and callee.kind != "none" else gives
        # The memory and the registers behind the call.
        new, proofs, areas, pre_have, fill_vals, shapes = [], [], [], [], {}, {}
        for mine in w.all:
            k, t = w.at[mine.name], pairs.get(mine.name)
            row = next((x for x in rows if x[0] == "obj" and x[1][0] is mine and x[1][1].writes), None)
            if mine.fill and not mine.struct:
                if row is None:
                    base_p = f"rest.same {k - 1} _ rfl rfl{' rfl' if (rows or jump or use_local_rows) else ''}"
                    if w.is_prefix(mine):
                        proofs.append(base_p)
                        fill_vals[mine.name, None] = "[]" if i == 0 else f"ys_{mine.name}"
                    else:
                        if self.filled[i + 1][mine.name] != self.filled[i][mine.name]:
                            order = [self.filled[i][mine.name].index(x) for x in self.filled[i + 1][mine.name]]
                            proofs.append(f"({base_p}).pick {order} rfl")
                        else:
                            proofs.append(base_p)
                        for eidx in self.filled[i + 1][mine.name]:
                            fill_vals[mine.name, eidx] = self.fill_var(mine.name, eidx)
                else:
                    ct = row[1][1]
                    pre_have.append(f"have fill_{mine.name} := written_fill_array c.call.{mine.name}_given start_{mine.name} eq rows{'.2' * rows.index(row)}.1")
                    if w.is_prefix(mine):
                        proofs.append(f"⟨Nat.le_of_eq fill_{mine.name}.1, fill_{mine.name}.2⟩")
                        fill_vals[mine.name, None] = f"{written}.{ct.name}"
                    else:
                        nf = mine.length[0]
                        expr = f"FillArrayHolds.nil s {mine.name}Array m0.{mine.name}.length w.V"
                        for eidx in reversed(self.filled[i + 1][mine.name]):
                            hi_pf = f"(c.call.{mine.name}_count.symm ▸ (by decide : {eidx} < {nf}))"
                            expr = f"({expr}).cons {hi_pf} (FillArrayHolds.ofWords fill_{mine.name}.1 fill_{mine.name}.2 {hi_pf})"
                            fill_vals[mine.name, eidx] = f"({written}.{ct.name}.getD {eidx} 0#{8 * mine.size})"
                        proofs.append(expr)
                continue
            if row is not None:
                new.append(f"{mine.name} := {written}.{row[1][1].name}")
                proofs.append(f"written_rows c.call.{mine.name}_given (now.holds _ (List.mem_of_getElem? (i := {k}) rfl)) start_{mine.name} eq rows{'.2' * rows.index(row)}.1")
                continue
            if mine.fill:
                if t is None or not t.writes:
                    base_p = f"rest.same {k - 1} _ rfl rfl{' rfl' if (rows or jump or use_local_rows) else ''}"
                    if self.filled[i + 1][mine.name] != self.filled[i][mine.name]:
                        order = [self.filled[i][mine.name].index(x) for x in self.filled[i + 1][mine.name]]
                        proofs.append(f"({base_p}).pick {order} rfl")
                    else:
                        proofs.append(base_p)
                    for _, _, fname in self.filled[i + 1][mine.name]:
                        fill_vals[mine.name, fname] = self.fill_var(mine.name, fname)
                else:
                    j = cm.structs.index(t)
                    pre_have.append(f"have fill_{mine.name} := written_fill enter (now.holds _ (List.mem_of_getElem? (i := {k}) rfl)) after{'.2' * j}.1 eq c.call.{mine.name}_given.low (by decide) (by decide) (by decide) h{t.reg}")
                    fmap = {mf: (fidx, cf) for fidx, ((mf, _, _), (cf, _, _)) in enumerate(zip(mine.struct.fields, t.struct.fields))}
                    expr = f"fill_{mine.name}.2"
                    for _, _, fname in reversed(self.filled[i + 1][mine.name]):
                        fidx, cf = fmap[fname]
                        expr = f"({expr}).cons (by decide) (fill_{mine.name}.1{'.2' * fidx}.1 0 (by decide))"
                        fill_vals[mine.name, fname] = f"{written}.{t.name}.{name(cf)}"
                    proofs.append(expr)
                continue
            if t is None or not t.writes:
                proofs.append(f"rest.same {k - 1} _ rfl rfl{' rfl' if (rows or jump or use_local_rows) else ''}")
                continue
            j = cm.structs.index(t)

            def back(x, a=mine, b=t):
                return "{ " + ", ".join(f"{name(f)} := {x}.{name(g)}" for (f, *_), (g, *_) in zip(a.struct.fields, b.struct.fields)) + " }"
            what = f"{written}.{t.name}"
            low = f"c.call.{mine.name}_given"
            if mine.null and t.null:
                new.append(f"{mine.name} := {what}.map fun y => {back('y')}")
                areas.append((mine, j, t))
                # `written_maybe` speaks of one `map`, the statement of two: Lean needs `Option.map_map` to see that they agree.
                after_ = f"(maybeObj s {mine.name}Block (by decide) (({what}.map fun y => {back('y')}).map {mine.name}Cells))"
                shapes[mine.name] = (f" : {after_}.holds w.V ∧ {after_}.area = (maybeObj s {mine.name}Block (by decide) (m.{mine.name}.map {mine.name}Cells)).area",
                                     "by rw [Option.map_map]; exact ")
            else:
                new.append(f"{mine.name} := " + (f"some {back(what)}" if mine.null else back(what)))
                lowp = f"({low} _ ({mine.name}_there now there_{mine.name}).choose_spec).low" if mine.null else f"{low}.low"
                slot = f"({mine.name}_slot (m0 := m0) (s := s) there_{mine.name})" if mine.null else "rfl"
                proofs.append(f"written_block (inside := by decide) enter (now.holds _ (List.mem_of_getElem? (i := {k}) {slot})) after{'.2' * j}.1 eq {lowp} (by decide) (by decide) h{t.reg}")
                continue
            proofs.append(f"(written_maybe (inside := by decide) enter (now.holds _ (List.mem_of_getElem? (i := {k}) rfl)) after{'.2' * j}.1 eq (fun _ e => by cases q : m.{mine.name} with "
                          f"| none => simp [q] at e | some y => exact ({low} _ ({mine.name}_there now q).choose_spec).low) (by decide) (by decide) h{t.reg})")
        memory = f"{{ m with {', '.join(new)} }}" if new else "m"
        nulls = [a[0].name for a in areas]
        have = pre_have + [f"have holds_{x.name}{shapes.get(x.name, ('', ''))[0]} := {shapes.get(x.name, ('', ''))[1]}{p}" for x, p in zip(w.all, proofs)]
        have += [f"have holds_{t.name}_ := rest.same {len(w.all) + j} _ rfl rfl{' rfl' if (rows or jump or use_local_rows) else ''}" for j, t in enumerate(w.m.constants)]
        # The result.
        if jump:
            finish = self.jump_result(callee, gives, memory, new, binders, gap)
        else:
            written_local_vals = {}
            for _, k_loc, t in local_structs:
                if t.writes:
                    for fname, _, foff in t.struct.fields:
                        written_local_vals[OWN + k_loc + foff] = f"{written}.{t.name}.{name(fname)}"
            for _, k_loc, t in local_arrays:
                if t.writes:
                    for idx in range(t.length[0]):
                        written_local_vals[OWN + k_loc + idx * t.size] = f"({written}.{t.name}.getD {idx} 0#{8 * t.size})"
            values, extra, result = {r: written_local_vals[r] if r in written_local_vals else (self.text(i, r) if self.kinds[i][r] != RAW else self.var(r)) for r in self.live[i + 1] if r >= 19}, "", None
            for r in values:
                if r not in written_local_vals and self.kinds[i][r][0] == "pos":
                    values[r] = position(self.kinds[i][r][1], self.var(r))
            if cm.returns and cm.returns[1] in self.live[i + 1]:
                bits, result = cm.returns
                whole = f"{gives}.1" if callee.kind != "none" else gives
                values[result] = whole if bits == 64 else f"a{result}"
                extra = "" if bits == 64 else f"∀ a{result} : BitVec 64, BitVec.setWidth {bits} a{result} = {whole} → "
            binders.append(f"(next : {extra}{self.at(i + 1, 'r', memory, values, fill_vals if self.fills else None)})")
        names = "".join(f" {{{self.var(r)} : {kind}}}" for r, kind in self.variables(i))
        names += "".join(f" {{{v} : {ty}}}" for _, _, ty, v in self.fill_vars(i))
        gave = f"({', '.join([*cells, '()'])})"
        def with_env(t, proof, env):
            return re.sub(r"Hand\.fill ", rf"Hand.fill {env} ",
                          re.sub(r"Hand\.(block|some|maybe) enter", rf"Hand.\1 (inside := by decide) (use := .{'fill' if t.fill else 'update' if t.writes else 'read'}) {env} enter", proof))
        bpc, fcode, callee_val, live_p = (("(code base).pc", f"({C}.code base)", "(callee base c.page c.lowBase)", f"(by simp only [{C}.code]; decide)")
                                          if self.anywhere else ("code.pc", f"{C}.code", "callee", "(by decide)"))
        known = []
        fs = ", ".join([fcode, *(f"OpenDoor.{c}.code" for c in cm.calls)])
        const_callee = bool(cm.constants)
        if const_callee and (has_local or use_local_rows):
            raise gap(f"{callee.name} reads a table ({cm.constants[0].name}) and gets a struct or an array on the caller's own stack. That is not supported together yet")
        if use_local_rows:
            rule = "Now.callLocalRows"
            more, unit = (" ys", "ys") if rows else (" ()", "()")
            env = f"(fs := [{fs}]) (next := Layout.pc {bpc} listing {i} + 4#64)"
            struct_parts = []
            for entry in struct_entries:
                if entry[0] == "obj":
                    _, t, slot, proof = entry
                    known.append(f"have to_{t.name} := {with_env(t, proof, env)}")
                    struct_parts.append(f"⟨_, {slot}, to_{t.name}⟩")
                else:
                    _, _, at_pf, stack_pf = entry
                    struct_parts += [at_pf, stack_pf]
            arr_owners, arr_parts, hand_only = [], [], []
            for rkind, info, _, rknown, rhand_only, _, rhand in rows:
                known += rknown
                hand_only += rhand_only
                if rkind == "obj":
                    arr_owners.append(f"Owner.obj {w.at[info[0].name] - 1}")
                    arr_parts.append(rhand)
                else:
                    arr_owners.append(f"Owner.stack {info[0]}")
                    arr_parts += [rhand[0], rhand[1]]
            in_hand = known + hand_only
            struct_term = f"⟨{', '.join([*struct_parts, 'rfl'])}⟩" if struct_parts else "rfl"
            arr_term = f"⟨{', '.join([*arr_parts, 'rfl'])}⟩" if arr_parts else "rfl"
            hand = ("fun v enter => by\n" + "\n".join(indent(x, "      ") for x in in_hand) +
                    f"\n      exact ⟨{struct_term}, {arr_term}⟩") if in_hand else f"fun v enter => ⟨{struct_term}, {arr_term}⟩"
            owners_arg = f"[{', '.join(map(str, owners))}] [{', '.join(map(str, arr_owners))}]"
        elif rows:
            rule, more, unit = ("Now.callRowsWith" if const_callee else "Now.callRows"), " ys", "ys"
            target = "E.ret" if jump else f"Layout.pc {bpc} listing {i} + 4#64"
            env = f"(fs := [{fs}]) (next := {target})"
            structs = []
            for _, t, slot, proof in struct_entries:
                known.append(f"have to_{t.name} := {with_env(t, proof, env)}")
                structs.append(f"⟨_, {slot}, to_{t.name}⟩")
            known += [x for _, _, _, rknown, _, _, _ in rows for x in rknown]
            in_hand = known + [x for _, _, _, _, rhand_only, _, _ in rows for x in rhand_only]
            owners_, rhand = [w.at[info[0].name] - 1 for _, info, *_ in rows], [x[-1] for x in rows]
            hand = "fun v enter => by\n" + "\n".join(indent(x, "      ") for x in in_hand) + \
                   f"\n      exact ⟨{'⟨' + ', '.join([*structs, 'rfl']) + '⟩' if structs else 'rfl'}, ⟨{', '.join([*rhand, 'rfl'])}⟩⟩"
            owners_arg = f"[{', '.join(map(str, owners))}] {owners_}"
        else:
            rule, more, unit = ("Now.callLocal" if has_local else "Now.callWith" if const_callee else "Now.call"), "", "()"
            flat_hands = []
            for entry in struct_entries:
                if entry[0] == "local":
                    flat_hands += [entry[2], entry[3]]
                else:
                    flat_hands.append(f"⟨_, {entry[2]}, {entry[3]}⟩")
            hand = f"fun v enter => ⟨{', '.join([*flat_hands, 'rfl'])}⟩" if flat_hands else "fun v enter => rfl"
            owners_arg = f"[{', '.join(map(str, owners))}]"
        const_args = ""
        if const_callee:
            idxs = [next(j for j, u in enumerate(w.m.constants) if w.bytes[u.name] == callee.bytes[t.name]) for t in cm.constants]
            def mem_proof(positions):
                if len(positions) == 1:
                    return f"(fun c hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact List.mem_of_getElem? (i := {positions[0]}) rfl)"
                cases = " | ".join(["rfl"] * len(positions))
                dots = "\n      ".join(f"· exact List.mem_of_getElem? (i := {p}) rfl" for p in positions)
                return f"(fun c hc => by\n      simp only [List.mem_cons, List.not_mem_nil, or_false] at hc\n      rcases hc with {cases}\n      {dots})"
            const_args = f" {mem_proof(idxs)} {mem_proof([len(w.all) + j for j in idxs])}"
        if not jump and not assumed:
            if self.anywhere:
                co = self.callee_pcs[callee.name]
                ok_p = f"(by change Layout.callOK (base + {self.pc:#x}#64) listing {i} (base + {co:#x}#64 + {C}.listing.entry) = true; rw [show base + {co:#x}#64 + {C}.listing.entry = base + {co:#x}#64 from by simp [{C}.listing], CertiFFI.Card.Entry.CallSafety.SignedCall.callOK_shift]; decide +kernel)"
                rw_here = f"rw [CertiFFI.Card.Entry.CallSafety.MemorySignedCall.pc_succ (code base).pc listing {i}] at here1"
            else:
                ok_p = "(by decide +kernel)"
                rw_here = f"rw [show Layout.pc code.pc listing {i} + 4#64 = site image {i + 1} from by decide +kernel] at here1"
        if jump:
            if not rows:
                owners_ = []
                structs = "⟨" + ", ".join([*flat_hands, "rfl"]) + "⟩" if flat_hands else "rfl"
                hand = f"fun v enter => ⟨{structs}, rfl⟩"
            room = "(fun _ => c.call.room)" if N else "(fun h => absurd rfl h)"
            ok_p = (f"(by change KnownCall.tailOK (base + {self.pc:#x}#64) listing {i} (Layout.pc (base + {self.callee_pcs[callee.name]:#x}#64) {C}.listing 0) = true; rw [CertiFFI.Card.Entry.CallSafety.SignedCall.pc_shift, CertiFFI.Card.Entry.CallSafety.MemorySignedCall.tailOK_shift]; decide +kernel)"
                    if self.anywhere else "(by decide +kernel)")
            bl_key = f"(word_key {i} (by decide))" if self.has_sign else "(Pac.keyOk_of_check (by decide +kernel))"
            jcall = ([f"  CertiFFI.Card.Entry.CallSafety.MemorySignedCall.jumpSignedRows (i := {i}) (f := {fcode}) (most := {cm.stack}) (base := {bpc}) (t := listing) now {room} c.l c.good c.det {self.loaded(callee.name)} {live_p}",
                      f"    {ok_p} {bl_key} c.canSign {callee_val} (by decide) here reach snap key top link c.low c.lr (by decide) give {unit}"] if cm.signed else
                     [f"  Now.jumpRows (i := {i}) (f := {fcode}) (most := {cm.stack}) (base := {bpc}) (t := listing) now {room} c.l c.good c.det {self.loaded(callee.name)} {live_p}",
                      f"    {ok_p} {callee_val} (by decide) here reach snap top link c.low (by decide) give {unit}"])
            lines = [f"let give : Ins {C}.blocks := {gave}",
                     *([f"let ys : Rows {C}.arrays := ({', '.join([*(x[2] for x in rows), '()'])})"] if rows else []),
                     "have top : t.sp = s.regs.SP_EL0 := sp.trans (FrameSlots.top _ _).symm",
                     "have link : t.g[30] = E.ret := (kept 30 (by decide) (by decide) (fun h => nomatch h)).trans c.lr",
                     "obtain ⟨v, d, w, n, enter, run1, log1, stop, snap1, left, rest⟩ :=", *jcall,
                     "    (fun v enter => ⟨(fun _ h => nomatch h), trivial, Nat.le_refl _, rfl⟩)",
                     f"    {owners} {owners_} (by decide) ({hand})", *known]
        elif assumed:
            its, count = f"{callee.name}_", len(cm.numbers)
            fine = f"(fun w h => by have h : w ∈ {C}.inputs := h; simp only [{C}.inputs, List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with {' | '.join(['rfl'] * count)} <;> exact .inl rfl)" if count else "(fun _ h => nomatch h)"
            lines = [f"let give : Ins {C}.blocks := {gave}",
                     "obtain ⟨v, w, enter, left, there, rest⟩ :=",
                     f"  Now.assumed (a := {its}) (load := 0) (i := {i}) (K := {frame.sp}) (base := code.pc) (t := listing) now c.call.room slots c.l c.good c.det (by decide +kernel) c.{its}holds",
                     "    (List.mem_map.mpr ⟨_, by simp, rfl⟩) (by decide +kernel) (by decide +kernel) sp rfl (by decide) give ()",
                     f"    (fun v enter => ⟨{fine}, trivial, trivial, rfl⟩)",
                     f"    [{', '.join(map(str, owners))}] (by decide) ({hand}) here",
                     f"rw [show Layout.pc code.pc listing {i} + 4#64 = site image {i + 1} from by decide +kernel] at there"]
        elif self.signed:
            moved, co = self.moved_call(i, callee.name) if self.anywhere else (None, None)
            srule = "CertiFFI.Card.Entry.CallSafety.MemorySignedCall." + ("callSigned" if cm.signed else "callKeepKey") + ("LocalRows" if use_local_rows else "Local" if has_local else "Rows" if rows else "")
            bl_key = f"(word_key {i} (by decide))" if self.has_sign else "(Pac.keyOk_of_check (by decide +kernel))"
            if self.anywhere:
                ok_p = moved
                back_p = f"(by simp only [List.mem_cons, List.not_mem_nil, or_false]; rintro _ rfl; change CertiFFI.Card.Entry.CallSafety.SignedCall.returnsToSigned ⟨base + {co:#x}#64, {C}.listing, {C}.width⟩ (Layout.pc (base + {self.pc:#x}#64) listing {i} + 4#64) = true; rw [CertiFFI.Card.Entry.CallSafety.SignedCall.pc_shift, BitVec.add_assoc, CertiFFI.Card.Entry.CallSafety.SignedCall.returnsToSigned_shift]; decide +kernel)"
                fits_p = f"(CertiFFI.Card.Entry.CallSafety.MemorySignedCall.allFit_single_moved (address := {co:#x}) (by decide +kernel) c.page c.lowBase)"
                keys_p = f"(by simp only [CertiFFI.Card.Entry.CallSafety.SignedCall.allKeysOk, CertiFFI.Card.Entry.CallSafety.SignedCall.codeKeysOk, {C}.code, List.all_cons, List.all_nil, Bool.and_true]; decide +kernel)"
            else:
                fits_p, keys_p = "(by decide +kernel)", "(by decide +kernel)"
                back_p = "(by simp only [List.mem_cons, List.not_mem_nil, or_false]; rintro _ rfl; decide +kernel)"
            lines = [f"let give : Ins {C}.blocks := {gave}",
                     *([f"let ys : Rows {C}.arrays := ({', '.join([*(x[2] for x in rows), '()'])})"] if rows else []),
                     "obtain ⟨v, d, w, n, enter, run1, log1, here1, snap1, key1, left, rest⟩ :=",
                     f"  {srule} (i := {i}) (f := {fcode}) (K := {frame.sp}) (most := {cm.stack}) (base := {bpc}) (t := listing) now c.call.room slots c.l c.good c.det {self.loaded(callee.name)} {live_p}",
                     f"    {ok_p} {back_p} {fits_p} {keys_p} {bl_key} c.canSign.1 {callee_val} (by decide) here reach snap key sp rfl (by decide) give" + more,
                     "    (fun v enter => ⟨(fun _ h => nomatch h), trivial, Nat.le_refl _, rfl⟩)",
                     f"    {owners_arg if use_local_rows or has_local else f'''[{', '.join(map(str, owners))}]{f' {owners_}' if rows else ''}'''} (by decide) ({hand})",
                     rw_here, *known]
        else:
            ok_p, back_p = "(by decide +kernel)", "(by decide +kernel)"
            rw_here = f"rw [show Layout.pc code.pc listing {i} + 4#64 = site image {i + 1} from by decide +kernel] at here1"
            if self.anywhere:
                ok_p, co = self.moved_call(i, callee.name)
                back_p = (f"(by simp only [List.mem_cons, List.not_mem_nil, or_false]; rintro _ rfl; change CertiFFI.Card.Entry.CallSafety.Claim.Code.returnsTo ⟨base + {co:#x}#64, {C}.listing, {C}.width⟩ "
                          f"(Layout.pc (base + {self.pc:#x}#64) listing {i} + 4#64) = true; rw [CertiFFI.Card.Entry.CallSafety.SignedCall.pc_shift, BitVec.add_assoc, "
                          "CertiFFI.Card.Entry.CallSafety.MemorySignedCall.returnsTo_shift]; decide +kernel)")
                rw_here = f"rw [CertiFFI.Card.Entry.CallSafety.MemorySignedCall.pc_succ (code base).pc listing {i}] at here1"
            lines = [f"let give : Ins {C}.blocks := {gave}",
                     *([f"let ys : Rows {C}.arrays := ({', '.join([*(x[2] for x in rows), '()'])})"] if rows else []),
                     "obtain ⟨v, d, w, n, enter, run1, log1, here1, snap1, left, rest⟩ :=",
                     f"  {rule} (i := {i}) (f := {fcode}) (K := {frame.sp}) (most := {cm.stack}) (base := {bpc}) (t := listing) now c.call.room slots{' c.call.file' if const_callee else ''} c.l c.good c.det {'' if assumed else self.loaded(callee.name)} {live_p}",
                     f"    {ok_p} {back_p} {callee_val} (by decide){const_args} here reach snap sp rfl (by decide) give" + more,
                     "    (fun v enter => ⟨(fun _ h => nomatch h), trivial, Nat.le_refl _, rfl⟩)",
                     f"    {owners_arg} (by decide) ({hand})",
                     rw_here, *known]
        split = "".join(f"cases m.{x} <;> " for x, t in pairs.items() if t.null and w.thing(x).null)
        lines.append(f"have seen : {C}.view v give {unit} = {given} := by {f'show {C}.view v {gave} {unit} = _; {split}' if split else ''}rfl")
        args = []
        for (_, b, r), x in zip(cm.numbers, numbers):
            args.append(f"arg{r}")
            lines.append(f"have arg{r} : arg {b} v {r} = {x} := " + (f"handed_at enter (by decide) (by decide) h{r}" if b == 64 else f"handed_low enter (by decide) (by decide) (by decide) h{r}"))
        lines.append(f"have told : {f'{callee.name}_.value' if assumed else f'{C}.value f'} v give {unit} = ({f'{gives}.1' if cm.returns and callee.kind != 'none' else gives if cm.returns else '()'}, {C}.back v give {written if callee.kind != 'none' else '()'}) := by")
        lines.append(f"  {f'show {C}.value {model} v give () = _; ' if assumed else ''}simp only [{C}.value, seen{''.join(', ' + a for a in args)}]")
        if assumed:
            lines += ["have wrote := left.written", "have answer := left.result", "rw [told] at wrote answer", "obtain ⟨V', eq, after, _⟩ := wrote"]
        else:
            lines.append("rw [told] at left")
            lines.append(f"obtain ⟨V', eq, after, {'rows' if rows else '_'}⟩ := left.written")
        lines += have
        if not jump:
            if has_local:
                after_frame = self.frame[i + 1]
                written_locals = [(j_idx, k_loc, t) for j_idx, k_loc, t in local_structs if t.writes]
                written_local_arrays = [(a_idx, k_loc, t) for a_idx, k_loc, t in local_arrays if t.writes]
                written_ranges = [(k_loc, t.struct.size) for _, k_loc, t in written_locals] + \
                                 [(k_loc, t.size * t.length[0]) for _, k_loc, t in written_local_arrays]
                keep_idxs = [idx for idx, p in enumerate(frame.slots)
                             if all(p[0] + p[2] <= k_loc or k_loc + sz <= p[0] for k_loc, sz in written_ranges)
                             and p in after_frame.slots]
                lines.append(f"have slots1 := rest.keepSlots {keep_idxs} rfl rfl")
                cur_slots = [frame.slots[idx] for idx in keep_idxs]
                for j_idx, k_loc, t in written_locals:
                    lines.append(f"have local{j_idx} := written_local after{'.2' * j_idx}.1 eq (handed_at enter (by decide) (by decide) h{t.reg}) c.call.room (by decide) (by decide)")
                    for fidx, (fname, fsize, foff) in reversed(list(enumerate(t.struct.fields))):
                        slot = (k_loc + foff, OWN + k_loc + foff, fsize)
                        if slot in after_frame.slots:
                            fsuf = {8: "X", 4: "W", 2: "H", 1: "B"}[fsize]
                            lines.append(f"have slots1 := slots1.add{fsuf} (k := {k_loc}) (off := {foff}) (m := {k_loc + foff}) rfl (by decide) (local{j_idx}{'.2' * fidx}.1 0 (by decide))")
                            cur_slots.insert(0, slot)
                for a_idx, k_loc, t in written_local_arrays:
                    n, sz = t.length[0], t.size
                    asuf = {8: "X", 4: "W", 2: "H", 1: "B"}[sz]
                    live_elems = [idx for idx in range(n) if (k_loc + idx * sz, OWN + k_loc + idx * sz, sz) in after_frame.slots]
                    if live_elems:
                        len_pf = "List.length_replicate" if t.fill else "rfl"
                        lines.append(f"have localRow{a_idx} := written_local_row rows{'.2' * a_idx}.1 eq (handed_at enter (by decide) (by decide) h{t.reg}) c.call.room (n := {n}) {len_pf} (by decide)")
                        for idx in reversed(live_elems):
                            slot = (k_loc + idx * sz, OWN + k_loc + idx * sz, sz)
                            lines.append(f"have slots1 := slots1.addRow{asuf} (k := {k_loc}) (i := {idx}) (m := {k_loc + idx * sz}) (n := {n}) rfl (by decide) localRow{a_idx}.1 localRow{a_idx}.2 (by decide)")
                            cur_slots.insert(0, slot)
                order = [cur_slots.index(p) for p in after_frame.slots]
                pass_slots = "slots1" if order == list(range(len(cur_slots))) else f"(slots1.pick {order} rfl)"
            else:
                pass_slots = self.pick('rest.slots', frame, self.frame[i + 1])
        both = [x for x in w.all if x.name in nulls]
        if self.fills:
            ws_parts = []
            for ft in self.fills:
                if ft.struct:
                    ws_parts.append("[" + ", ".join(f"⟨{foff}, {fsize}, {fill_vals[ft.name, fname]}⟩" for foff, fsize, fname in self.filled[i + 1][ft.name]) + "]")
                elif w.is_prefix(ft):
                    ws_parts.append(atom(fill_vals[ft.name, None]) if fill_vals[ft.name, None] != "[]" else "[]")
                else:
                    ws_parts.append("[" + ", ".join(f"({eidx}, {fill_vals[ft.name, eidx]})" for eidx in self.filled[i + 1][ft.name]) + "]")
            ws_after = " ".join(ws_parts)
            total = f"fillObjects s m0 {atom(memory) if memory[0] != '{' else memory} {ws_after}"
            objs_name, here_after = "fillObjects", f"FillHere s m0 {memory} {ws_after} w.V"
        else:
            total = f"objects s m0 {atom(memory) if memory[0] != '{' else memory}"
            objs_name, here_after = "objects", f"Here s m0 {memory} w.V"
        some = [x for x in w.all if x.null and x.name in pairs and pairs[x.name].writes and not pairs[x.name].null]  # their old value is `some y`
        facts = [f"there_{x.name}" for x in some] + [f"holds_{x.name}.2" for x in both]
        lines.append(f"have now1 : {here_after} := rest.whole ({total}).tail (by " +
                     (f"simp only [{objs_name}, List.tail, List.map, {', '.join(facts)}] <;> rfl" if facts else "rfl") + ") fun o ho => by")
        lines.append(f"  simp only [{objs_name}, List.tail, List.mem_cons] at ho")
        lines.append(f"  rcases ho with {'rfl | ' * (len(w.all) + len(w.m.constants))}ho")
        lines += [f"  · exact holds_{x.name}{'.1' if x in both else ''}" for x in w.all] + [f"  · exact holds_{t.name}_" for t in w.m.constants] + ["  · exact nomatch ho"]
        if jump:
            lines += finish
            binders.sort(key=lambda b: " := by " in b)
        else:
            left = self.reg(i + 1)
            after = self.frame[i + 1].dirty
            lines.append(f"have kept1 : KeptBut {sorted(after)} s w.g := fun j hj lo no =>")
            if assumed:
                lines[-1] = f"have kept1 : KeptBut {sorted(after)} s w.g := fun j hj lo no => by"
                lines += ["  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at no",
                          f"  exact (left.saved j hj (by omega) (by omega)).trans (kept j hj lo ({'by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega' if frame.dirty else 'fun h => nomatch h'}))"]
            else:
              lines.append("  (left.saved j hj lo (fun h => no (by simp [h])) (fun h => nomatch h)).trans (kept j hj lo (fun h => no (by simp only [List.mem_cons, List.not_mem_nil, or_false] at h ⊢; omega)))"
                         if frame.dirty else "  (left.saved j hj lo (fun h => no (by simp [h])) (fun h => nomatch h)).trans (kept j hj lo (fun h => nomatch h))")
            ends = []
            for r in left:
                if r == result:
                    lines.append(f"have left{r} := {'back_64' if cm.returns[0] == 64 else 'back_low'} (r := {r}) (by decide) {'answer' if assumed else 'left.result'}")
                    ends.append(f"left{r}" if cm.returns[0] == 64 else "rfl")
                else:
                    ends.append(f"((left.saved {r} (by decide) (by decide) (by decide)).trans h{r})" if assumed else
                                f"((left.saved {r} (by decide) (by decide) (by decide) (fun h => nomatch h)).trans h{r})")
            first = f"(next _ left{result})" if extra else "next"
            if assumed:
                lines.append(f"exact {first} w there (left.sp.trans sp) kept1 {pass_slots} now1 {' '.join(ends)}")
            else:
              karg = " key1" if self.signed else ""
              lines += self.continue_at(f"{first} d w rest.reach here1 snap1{karg} (left.sp.trans sp) kept1 {pass_slots} now1 {' '.join(ends)}", "w2", "log1", "tail")
        body = "".join(f"\n    {b}" for b in binders)
        by = f"{{f : {self.model_of(callee)}}} (callee : {C}.Claim f)"
        return f"""/-- The {'jump into' if jump else 'call of'} `{callee.name}` at instruction {i}, by {f'WHAT IS ASSUMED of it, `{callee.name}_`' if assumed else 'its theorem `callee`'}. -/
theorem {'jump' if jump else 'call'}{i} (c : Ctx {'base ' if self.anywhere else ''}plan E s m0) {{r : {w.answer_type}}} {{m : Mem}}{names}{'' if assumed else ' ' + by}{body} :
    {self.at(i, 'r', 'm', {r: self.text(i, r) for r in self.live[i]})} := by
  intro {('t here' if assumed else 'u t reach here snap' + (' key' if self.signed else '')) + ' sp kept slots now' + (' hlr' if frame.lr_signed else '')} {' '.join(f'h{r}' for r in regs)}
{indent(chr(10).join(lines), '  ')}
"""

    def jump_result(self, callee, gives, memory, new, binders, gap):
        """Turn the callee's result and the reassembled caller objects into a terminal answer."""
        w, cm = self.writer, callee.m
        lines = ["have saved : Kept 18 s w.g := by",
                 "  intro j hj lo",
                 "  by_cases last : j = 30",
                 "  · subst last; exact left.link.trans ((PathCall.back4 _).trans c.lr.symm)",
                 "  exact (left.saved j hj lo last (fun h => nomatch h)).trans (kept j hj lo (fun h => nomatch h))"]
        answers = []
        if w.m.returns:
            bits, reg = w.m.returns
            if not cm.returns or cm.returns[1] != reg or cm.returns[0] < bits:
                raise gap(f"the jump into {callee.name} needs a result of at least {bits} bits in x{reg}")
            full = cm.returns[0]
            value = f"{gives}.1" if callee.kind != "none" else gives
            answer = value if bits == full else f"(BitVec.setWidth {bits} {value})"
            answers.append(answer)
            lines += [f"have value : reg {bits} w.g {reg} = {answer} := by",
                      f"  have returned : BitVec.setWidth {full} w.g[{reg}] = {value} := back_low (r := {reg}) (by decide) left.result",
                      f"  rw [reg_low _ {reg} (by decide) (by decide), ← BitVec.setWidth_eq_extractLsb' (by decide : {bits} ≤ 64)]"]
            if bits == full:
                lines.append("  exact returned")
            else:
                lines.append(f"  rw [← returned, BitVec.setWidth_setWidth_of_le _ (by decide : {bits} ≤ {full})]")
        if w.kind == "none":
            binders.append("(same : m = m0 := by rfl)")
            fix = "(same ▸ now1)"
        elif w.kind == "all":
            answers.append(memory)
            fix = "now1"
        else:
            fields = dict(x.split(" := ", 1) for x in new)
            writes = [f"{t.name} := {fields.get(t.name, 'm.' + t.name)}" for t in w.all if t.writes]
            answers.append("{ " + ", ".join(writes) + " }")
            quiet = [t.name for t in w.all if not t.writes]
            binders += [f"(same_{a} : m.{a} = m0.{a} := by rfl)" for a in quiet]
            fix = f"(by simp only [After.on, {', '.join('← same_' + a for a in quiet)}]; exact now1)"
        result = answers[0] if len(answers) == 1 else f"({', '.join(answers)})"
        binders.append(f"(result : r = {result})")
        return lines + ["subst result", f"exact ⟨n, d, w, run1, .inr stop, snap1, log1, left.sp.trans top, saved, {'value, ' if w.m.returns else ''}{fix}⟩"]

    def rows_given(self, i, callee, pairs, gap):
        """The arrays that the callee gets, each either a whole array of this function or a fixed-length local array on the own stack:
        (kind, info, ys_expr, what is known at its start, extra steps only inside the hand proof, premises, hand proof)."""
        w, out = self.writer, []
        C = f"OpenDoor.{callee.name}"
        owner = {t.name: w.thing(n) for n, t in pairs.items()}
        site_local_arrays = self.local_arrays.get(i, {})
        for t in callee.m.arrays:
            premises, known, hand_only = [], [], []
            if t.reg is not None and t.reg in site_local_arrays:
                k_loc, _ = site_local_arrays[t.reg]
                n, sz = t.length[0], t.size
                at_pf = f"handed_at enter (by decide) (by decide) h{t.reg}"
                if t.fill:
                    ys_expr = f"List.replicate {n} (0#{8 * sz})"
                    hand_pf = f"HandRows.onStackFill {C}.{t.name}Array enter c.call.room rfl rfl rfl (by decide) (by decide) h{t.reg} List.length_replicate (by decide) (by decide) (by decide)"
                    out.append(("local", (k_loc, t), ys_expr, [], [], [], (at_pf, hand_pf)))
                    continue
                slot_idx = {off: idx for idx, (off, _, _) in enumerate(self.frame[i].slots)}
                wsuf = {8: "X", 4: "W", 2: "H", 1: "B"}[sz]
                elems = []
                for idx in range(n):
                    own_r = OWN + k_loc + idx * sz
                    if self.kinds[i][own_r] != RAW:
                        raise gap(f"{callee.name} gets a local array {t.name} whose element {idx} holds a pointer; that is not supported yet")
                    elems.append(self.var(own_r))
                ys_expr = "[" + ", ".join(elems) + "]"
                words_pf = f"slots.words_nil {k_loc + sz * n} {sz}"
                for idx in reversed(range(n)):
                    elem_off = k_loc + idx * sz
                    words_pf = f"slots.words_cons{wsuf} rfl {slot_idx[elem_off]} rfl ({words_pf})"
                hand_pf = f"HandRows.onStack {C}.{t.name}Array enter c.call.room rfl rfl (by decide) (by decide) h{t.reg} rfl (by decide) (by decide) (by decide) ({words_pf})"
                out.append(("local", (k_loc, t), ys_expr, [], [], [], (at_pf, hand_pf)))
                continue

            def field(place, own=owner):
                """The field of my struct that is the field `place` of a struct of the callee, and what stands there at its start."""
                mine, its = own[place[0]], callee.thing(place[0])
                j = callee.index(*place)
                f, b, o = mine.struct.fields[j]
                part = f"(to_{its.name}.given.holds (.in{'r' if its.writes else 'l'} rfl)){'.2' * j}.1 0 (by decide)"
                return mine, its, j, f, b, o, f"to_{its.name}.given", part
            start_stmt = None
            if t.of:
                mine, its, j, f, b, o, start, part = field(t.of)
                a = next((x for x in w.all if x.of == (mine.name, f) and not x.struct), None)
                if a is None:
                    raise gap(f"{callee.name} gets the array {t.name} by {t.of[0]}.{t.of[1]}. The memory line names no array behind {mine.name}.{f}")
                if mine.null and its.null:
                    premises.append(f"(ptr_{a.name} : ∀ y y0, m.{mine.name} = some y → m0.{mine.name} = some y0 → y.{name(f)} = y0.{name(f)} := by first | (intro _ _ h1 h2; cases h1.symm.trans h2; rfl) | simp_all)")
                    start_stmt = "\n".join([
                        f"have start_{a.name} : {C}.{t.name}Array.place.address v = {a.name}Array.place.address s := by",
                        f"  cases h : m.{mine.name} with",
                        f"  | none =>",
                        f"    have zv : {C}.{its.name}Block.place.address v = 0 := by",
                        f"      have g := to_{its.name}.given",
                        f"      simp only [OrNull.option, h, Option.map_none] at g",
                        f"      exact g",
                        f"    have zs : {mine.name}Block.place.address s = 0 := ({mine.name}_is c.call now).mpr h",
                        f"    change (if {C}.{its.name}Block.place.address v = 0 then 0 else number (memory v) ({C}.{its.name}Block.place.address v + BitVec.ofNat 64 {o}) 8) = (if {mine.name}Block.place.address s = 0 then 0 else number (memory s) ({mine.name}Block.place.address s + BitVec.ofNat 64 {o}) 8)",
                        f"    rw [ite_eq_left zv, ite_eq_left zs]",
                        f"  | some y =>",
                        f"    have g := to_{its.name}.given",
                        f"    simp only [OrNull.option, h, Option.map_some] at g",
                        f"    have part := (g.holds (.in{'r' if its.writes else 'l'} rfl)){'.2' * j}.1 0 (by decide)",
                        f"    have was := ({mine.name}_there now h).choose_spec",
                        f"    exact ((g.pointer part).trans ((ptr_{a.name} _ _ h was).trans (c.call.{a.name}_at was))).trans (itemAt_zero s {a.name}Array).symm",
                    ])
                elif mine.null:
                    premises.append(f"(ptr_{a.name} : ∀ y0, m0.{mine.name} = some y0 → y_{mine.name}.{name(f)} = y0.{name(f)} := by simp_all)")
                    was = f"({mine.name}_there now there_{mine.name}).choose_spec"
                    start = f"(({start}.pointer ({part})).trans ((ptr_{a.name} _ {was}).trans (c.call.{a.name}_at {was}))).trans (itemAt_zero s {a.name}Array).symm"
                else:
                    old = f"{mine.name}.{name(f)}"
                    premises.append(f"(ptr_{a.name} : m.{old} = m0.{old} := by rfl)")
                    start = f"(({start}.pointer ({part})).trans (ptr_{a.name}.trans c.call.{a.name}_at)).trans (itemAt_zero s {a.name}Array).symm"
            else:
                kind = self.kinds[i][t.reg]
                if kind[0] == "stack":
                    raise gap(f"{callee.name} gets the array {t.name} in x{t.reg}, which holds a local address on the stack. Only a local array of fixed length is supported yet")
                if kind[0] != "start":
                    raise gap(f"{callee.name} gets the array {t.name} in x{t.reg}. Only an array that begins at the address there is supported, not a part of one")
                a = w.thing(kind[1])
                start = f"(handed_at enter (by decide) (by decide) h{t.reg}).trans (itemAt_zero s {a.name}Array).symm"
            if any(x[0] == "obj" and x[1][0] is a for x in out):
                raise gap(f"{callee.name} gets {a.name} twice. That is not supported yet")
            if a.size != t.size:
                raise gap(f"{callee.name} takes {t.name} as elements of {t.size} bytes, and {a.name} has elements of {a.size} here. That is not supported yet")
            if t.writes and not a.writes:
                raise gap(f"{callee.name} writes its {t.name}, which is {a.name} here. Then this function writes it, too: rwArray")
            if a.fill and not t.fill:
                raise gap(f"{callee.name} reads its {t.name}, which is the outArray {a.name} here. An outArray has no read permission")
            len_ref = f"m0.{a.name}.length" if a.fill else f"m.{a.name}.length"
            count = f"(len_{a.name} : %s = {len_ref})"
            computed = False
            if len(t.length) == 1:
                if a.fill and len(a.length) == 1:
                    if a.length[0] != t.length[0]:
                        raise gap(f"{callee.name} expects {t.length[0]} elements in {t.name}, but {a.name} has {a.length[0]}")
                    count = f"c.call.{a.name}_count"
                else:
                    premises.append(f"(len_{a.name} : {len_ref} = {t.length[0]})")
                    count = f"len_{a.name}"
            elif t.length[0] == "end":
                raise gap(f"{callee.name} takes the end of {t.name} as a pointer (`endAt`). A call of such a function is not supported yet")
            elif t.length[0] == "x":
                _, r, _, fac, bits, signed = t.length
                if bits == 64 and fac == 1 and not signed:
                    premises.append(count % f"({self.text(i, r)}).toNat")
                    count = f"(congrArg BitVec.toNat (handed_at enter (by decide) (by decide) h{r})).trans len_{a.name}"
                else:
                    if bits not in (32, 64):
                        raise gap(f"the length of {t.name}, which {callee.name} gets, has {bits} bits in x{r}. Only 32 and 64 bits are supported")
                    computed = True
                    val = self.text(i, r) if bits == 64 else f"(BitVec.setWidth {bits} {self.text(i, r)})"
                    conv = "toInt.toNat" if signed else "toNat"
                    prefix = "" if fac == 1 else f"{fac} * "
                    premises.append(count % f"{prefix}({val}).{conv}" if bits == 64 else count % f"{prefix}{val}.{conv}")
                    len_p = f"((Nat.one_mul _).trans len_{a.name})" if fac == 1 else f"len_{a.name}"
                    if bits == 64:
                        lemma = "count_computed_reg64_signed" if signed else "count_computed_reg64_unsigned"
                        count = f"{lemma} enter (by decide) (by decide) h{r} {len_p}"
                    else:
                        lemma = "count_computed_reg_signed" if signed else "count_computed_reg_unsigned"
                        count = f"{lemma} enter (by decide) (by decide) (bits := {bits}) (by decide) h{r} {len_p}"
            else:
                fac, _, _, signed = t.length
                mine, its, j, f, b, o, given, part = field(t.length[1:3])
                if fac == 1 and not signed:
                    if mine.null and its.null:
                        if not (len(a.length) == 4 and a.length[1] == mine.name):
                            raise gap(f"the length of {t.name}, which {callee.name} gets, stands in {its.name} (which may be NULL), while {a.name} does not take its length from {mine.name}")
                        if a.length == (1, mine.name, f, False):
                            premises.append(f"(len_{a.name} : ∀ y y0, m.{mine.name} = some y → m0.{mine.name} = some y0 → y.{name(f)} = y0.{name(f)} := by first | (intro _ _ h1 h2; cases h1.symm.trans h2; rfl) | simp_all)")
                            some_body = [
                                f"    have was := ({mine.name}_there now h).choose_spec",
                                f"    exact count_stored g part ((congrArg BitVec.toNat (len_{a.name} _ _ h was)).trans ((c.call.{a.name}_count was).symm.trans ({a.name}_length now).symm))",
                            ]
                        else:
                            premises.append(f"(len_{a.name} : ∀ y, m.{mine.name} = some y → y.{name(f)}.toNat = m.{a.name}.length)")
                            some_body = [f"    exact count_stored g part (len_{a.name} _ h)"]
                        hand_only.append("\n".join([
                            f"have count_{a.name} : CountIs (.stored {C}.{its.name}Block.place {o} {b}) v m.{a.name}.length := by",
                            f"  cases h : m.{mine.name} with",
                            f"  | none =>",
                            f"    have zv : {C}.{its.name}Block.place.address v = 0 := by",
                            f"      have g := to_{its.name}.given",
                            f"      simp only [OrNull.option, h, Option.map_none] at g",
                            f"      exact g",
                            f"    have h0 : m0.{mine.name} = none := ({mine.name}_none now).mp h",
                            f"    have empty : m.{a.name}.length = 0 := ({a.name}_length now).trans (congrArg List.length (c.call.{a.name}_none h0))",
                            f"    show (if {C}.{its.name}Block.place.address v = 0 then 0 else (number (memory v) ({C}.{its.name}Block.place.address v + BitVec.ofNat 64 {o}) {b}).toNat) = m.{a.name}.length",
                            f"    rw [ite_eq_left zv, empty]",
                            f"  | some y =>",
                            f"    have g := to_{its.name}.given",
                            f"    simp only [OrNull.option, h, Option.map_some] at g",
                            f"    have part := (g.holds (.in{'r' if its.writes else 'l'} rfl)){'.2' * j}.1 0 (by decide)",
                            *some_body,
                        ]))
                        count = f"count_{a.name}"
                    elif mine.null:
                        if a.length == (1, mine.name, f, False):
                            premises.append(f"(len_{a.name} : ∀ y0, m0.{mine.name} = some y0 → y_{mine.name}.{name(f)} = y0.{name(f)} := by simp_all)")
                            was = f"({mine.name}_there now there_{mine.name}).choose_spec"
                            count = f"(show y_{mine.name}.{name(f)}.toNat = m.{a.name}.length from (congrArg BitVec.toNat (len_{a.name} _ {was})).trans ((c.call.{a.name}_count {was}).symm.trans ({a.name}_length now).symm))"
                        else:
                            premises.append(count % f"y_{mine.name}.{name(f)}.toNat")
                            count = f"len_{a.name}"
                        count = f"count_stored {given} ({part}) {count}"
                    else:
                        old = f"{mine.name}.{name(f)}"
                        if a.length == (1, mine.name, f, False):
                            premises.append(f"(len_{a.name} : m.{old} = m0.{old} := by rfl)")
                            if a.fill:
                                count = f"(show m.{old}.toNat = m0.{a.name}.length from (congrArg BitVec.toNat len_{a.name}).trans c.call.{a.name}_count.symm)"
                            else:
                                count = f"(show m.{old}.toNat = m.{a.name}.length from (congrArg BitVec.toNat len_{a.name}).trans (c.call.{a.name}_count.symm.trans ({a.name}_length now).symm))"
                        else:
                            premises.append(count % f"m.{old}.toNat")
                            count = f"len_{a.name}"
                        count = f"count_stored {given} ({part}) {count}"
                else:
                    computed = True
                    amt_lemma = "amount_stored_signed" if signed else "amount_length"
                    conv = "toInt.toNat" if signed else "toNat"
                    signed_s = "true" if signed else "false"
                    prefix = "" if fac == 1 else f"{fac} * "
                    if mine.null and its.null:
                        if not (len(a.length) == 4 and a.length[1] == mine.name):
                            raise gap(f"the length of {t.name}, which {callee.name} gets, stands in {its.name} (which may be NULL), while {a.name} does not take its length from {mine.name}")
                        if a.length == (fac, mine.name, f, signed):
                            premises.append(f"(len_{a.name} : ∀ y y0, m.{mine.name} = some y → m0.{mine.name} = some y0 → y.{name(f)} = y0.{name(f)} := by first | (intro _ _ h1 h2; cases h1.symm.trans h2; rfl) | simp_all)")
                            eq_ = f"(congrArg (fun z : BitVec {8 * b} => {prefix}z.{conv}) (len_{a.name} _ _ h was)).trans ((c.call.{a.name}_count was).symm.trans ({a.name}_length now).symm)"
                            step_ = f"(Nat.one_mul _).trans ({eq_})" if fac == 1 else eq_
                            some_body = [
                                f"    have was := ({mine.name}_there now h).choose_spec",
                                f"    exact ({amt_lemma} g part).trans ({step_})",
                            ]
                        else:
                            premises.append(f"(len_{a.name} : ∀ y, m.{mine.name} = some y → {prefix}y.{name(f)}.{conv} = m.{a.name}.length)")
                            step_ = f"(Nat.one_mul _).trans (len_{a.name} _ h)" if fac == 1 else f"len_{a.name} _ h"
                            some_body = [f"    exact ({amt_lemma} g part).trans ({step_})"]
                        hand_only.append("\n".join([
                            f"have count_{a.name} : (Amount.stored {C}.{its.name}Block.place {o} {b} {signed_s}).length v 0 1 {fac} = m.{a.name}.length := by",
                            f"  cases h : m.{mine.name} with",
                            f"  | none =>",
                            f"    have zv : {C}.{its.name}Block.place.address v = 0 := by",
                            f"      have g := to_{its.name}.given",
                            f"      simp only [OrNull.option, h, Option.map_none] at g",
                            f"      exact g",
                            f"    have h0 : m0.{mine.name} = none := ({mine.name}_none now).mp h",
                            f"    have empty : m.{a.name}.length = 0 := ({a.name}_length now).trans (congrArg List.length (c.call.{a.name}_none h0))",
                            f"    exact (amount_stored_none zv).trans empty.symm",
                            f"  | some y =>",
                            f"    have g := to_{its.name}.given",
                            f"    simp only [OrNull.option, h, Option.map_some] at g",
                            f"    have part := (g.holds (.in{'r' if its.writes else 'l'} rfl)){'.2' * j}.1 0 (by decide)",
                            *some_body,
                        ]))
                        count = f"count_{a.name}"
                    elif mine.null:
                        if a.length == (fac, mine.name, f, signed):
                            premises.append(f"(len_{a.name} : ∀ y0, m0.{mine.name} = some y0 → y_{mine.name}.{name(f)} = y0.{name(f)} := by simp_all)")
                            was = f"({mine.name}_there now there_{mine.name}).choose_spec"
                            eq_ = f"(congrArg (fun z : BitVec {8 * b} => {prefix}z.{conv}) (len_{a.name} _ {was})).trans ((c.call.{a.name}_count {was}).symm.trans ({a.name}_length now).symm)"
                            step_ = f"(Nat.one_mul _).trans ({eq_})" if fac == 1 else eq_
                            count = f"({amt_lemma} {given} ({part})).trans ({step_})"
                        else:
                            premises.append(count % f"{prefix}y_{mine.name}.{name(f)}.{conv}")
                            step_ = f"(Nat.one_mul _).trans len_{a.name}" if fac == 1 else f"len_{a.name}"
                            count = f"({amt_lemma} {given} ({part})).trans ({step_})"
                    else:
                        old = f"{mine.name}.{name(f)}"
                        if a.length == (fac, mine.name, f, signed):
                            premises.append(f"(len_{a.name} : m.{old} = m0.{old} := by rfl)")
                            eq_ = f"(congrArg (fun z : BitVec {8 * b} => {prefix}z.{conv}) len_{a.name}).trans (c.call.{a.name}_count.symm.trans ({a.name}_length now).symm)"
                            step_ = f"(Nat.one_mul _).trans ({eq_})" if fac == 1 else eq_
                            count = f"({amt_lemma} {given} ({part})).trans ({step_})"
                        else:
                            premises.append(count % f"{prefix}m.{old}.{conv}")
                            step_ = f"(Nat.one_mul _).trans len_{a.name}" if fac == 1 else f"len_{a.name}"
                            count = f"({amt_lemma} {given} ({part})).trans ({step_})"
            known += [start_stmt if start_stmt is not None else f"have start_{a.name} := {start}"]
            k = w.at[a.name]
            if a.fill:
                if computed:
                    raise gap(f"the length of outArray {t.name}, which {callee.name} gets, uses a computed length (32-bit, signed, or scaled). That is not supported yet")
                hand_rule = "HandRows.prefixFill" if w.is_prefix(a) else "HandRows.fill"
                out.append(("obj", (a, t), f"m0.{a.name}", known, hand_only, premises, f"⟨_, rfl, {hand_rule} enter c.call.{a.name}_given rfl start_{a.name} ({count})⟩"))
            else:
                use, may = (".inr rfl", "(fun _ => by decide)") if a.writes else (".inl rfl", "(fun h => absurd rfl h)")
                whole = "HandRows.whole_computed" if computed else "HandRows.whole"
                out.append(("obj", (a, t), f"m.{a.name}", known, hand_only, premises, f"⟨_, rfl, {whole} enter c.call.{a.name}_given (now.holds _ (List.mem_of_getElem? (i := {k}) rfl)) ({use}) {may} start_{a.name} ({count})⟩"))
        return out

    def loaded(self, callee):
        need = [callee, *self.callees[callee].m.calls]
        n = len(self.writer.m.calls)
        def one(c):
            k = self.writer.m.calls.index(c)
            return "c.callees" if n == 1 else f"c.callees{'.2' * k}{'.1' if k < n - 1 else ''}"
        # `Loaded [f]` is the bare fact about f. Lean doesn't find the rest of the list, [], from that alone, so the type is written out.
        if len(need) == 1 and n == 1:
            return "c.callees"
        term = one(need[-1])
        for c in reversed(need[:-1]):
            term = f"⟨{one(c)}, {term}⟩"
        return (f"(show CertiFFI.Card.Entry.CallSafety.Claim.Loaded plan E [{', '.join(f'OpenDoor.{c}.code' + (' base' if self.anywhere else '') for c in need)}] "
                f"from {term})")

    def model_of(self, callee):
        """The type of its model, with full names."""
        return re.sub(r"\b(Mem|After)\b", rf"OpenDoor.{callee.name}.\1", callee.model)

    def struct_now(self, way, t):
        if t.fill:
            return "{ " + ", ".join(f"{self.name(f)} := {way.cur[t.name, f]}" for f, *_ in t.struct.fields) + " }"
        new = [f"{self.name(f)} := {way.cur[t.name, f]}" for f, *_ in t.struct.fields if (t.name, f) in way.changed]
        if not new:
            return f"m.{t.name}"
        value = f"{{ {'y_' + t.name if t.null else 'm.' + t.name} with {', '.join(new)} }}"
        return f"some {value}" if t.null else value

    def emit(self):
        w, m = self.writer, self.writer.m
        things = {t.reg: t for t in w.all if t.reg is not None}
        address = {r: f"({things[r].name}Block.base s)" if things[r].struct else position(things[r].name, "0") for *_, r in m.numbers if r in things}
        model = "model m0" + "".join(f" {address[r]}" if r in address else f" x{r}" if b == 64 else f" (BitVec.setWidth {b} x{r})" for _, b, r in m.numbers)
        value = f"reg {m.returns[0]} out.g {m.returns[1]} = {'r.1' if w.kind != 'none' else 'r'} ∧ " if m.returns else ""
        gives = "r.2" if m.returns else "r"
        on = {"all": gives, "some": f"({gives}.on m0)", "none": "m0"}[w.kind]
        start = self.at(0, f"({model})", "m0", {r: self.text(0, r) for r in self.live[0]})
        binders = "".join(f" (x{r} : BitVec 64)" for _, _, r in m.numbers if r not in address)
        args = "".join(f" (s.regs.gpr[{r}])" for _, _, r in m.numbers if r not in address)
        known = " ".join(f"({k[1]}_at s)" if (k := self.kinds[0][r])[0] == "start" else f"call.{k[1]}_end" if k[0] == "end" else "rfl" for r in sorted(self.live[0]))
        rw = "rw [" + ", ".join(f"arg_64 s {r} (by decide)" + (f", {things[r].name}_at s" if r in address else "") if b == 64 else f"arg_low s {r} (by decide) (by decide)" for _, b, r in m.numbers) + "]\n  " if m.numbers else ""
        bp, bi, ba, pc_e, wd_e = (("(base : BitVec 64) ", "{base : BitVec 64} ", "base ", "(code base).pc", "(code base).width") if self.anywhere else ("", "", "", "code.pc", "code.width"))
        extra = ("\n  page : base.toNat % 4096 = 0\n  lowBase : base.toNat < 2^54" if self.anywhere else "") + ("\n  canSign : Claim.CanSign s" if self.signed else "")
        callees = f"\n  callees : CertiFFI.Card.Entry.CallSafety.Claim.Loaded plan E [{', '.join(f'OpenDoor.{c}.code' + (' base' if self.anywhere else '') for c in m.calls)}]" if m.calls else ""
        if self.reached:
            callees = "".join(f"\n  {c}_holds : {c}_.Holds 0 E s" for c in m.assumes)
        if self.jumps:
            callees += "\n  low : E.ret.toNat < 2^55\n  lr : s.regs.gpr[30] = E.ret"
        callees = extra + callees
        if self.vectors:
            known += " ⟨enabled, Simd.Frame.refl _⟩"
        run_, recorded = (("SimdRecord.Log plan E (InAreas (touched s m0)) k u w", "(Simd.Enabled w ∧ Simd.Frame (Simd.bank s) (Simd.bank w))") if self.vectors else
                          ("Run E k u w", "Recorded plan E (InAreas (touched s m0)) k u w"))
        ready = "enabled " if self.vectors else ""
        kstart = " (Pac.SameKey.refl s)" if self.signed else ""
        begin = f"(startSnap s){kstart} (FrameSlots.top _ _) (fun _ _ _ _ => rfl) (Saves.none _ _ _)" if self.framed else f"(startSnap s){kstart} rfl (fun _ _ _ => rfl)"
        self.entry = rw, f"{'⟨0, .refl _ _⟩ ' if self.framed else ''}start {begin} call.start {known}"
        self.ctx_args = "".join(["l, good, det, call", ", page, lowBase" if self.anywhere else "", ", canSign" if self.signed else "", ", callees" if m.calls else "", ", low, lr" if self.jumps else ""])
        ended = f"""/-- From `u` on there is a run to a return with the result and the memory `r`. -/
def Ended {bp}(plan : AccessPlan) (E : Env) (s : State) (m0 : Mem) (r : {w.answer_type}) (u : State) : Prop :=
  ∃ ({'k' if self.jumps else 'i k'} : Nat) (w : State) (out : StateSnap), {run_} ∧ {w.endpoint('w')} ∧ atSnap s out w ∧
    {recorded} ∧ out.sp = s.regs.SP_EL0 ∧ Kept 18 s out.g ∧ {value}Here s m0 {on} out.V
"""
        last = (f"""  refine claim fun {{plan E s m0}} l good det start assume call => ?_
  {rw}exact h ⟨l, good, det, call{''.join(', assume _ (by simp)' for _ in m.assumes)}⟩{args} _ (Library.Reached.start start (startSnap s)) (FrameSlots.top _ _) (fun _ _ _ _ => rfl) (Saves.none _ _ _) call.start {known}
""" if self.reached else f"""  refine claim fun {{{ba}plan E s m0}} {'page lowBase ' if self.anywhere else ''}l good det start {'callees ' if m.calls else ''}{'canSign ' if self.signed else ''}{'low lr ' if self.jumps else ''}{ready}call => ?_
  show Ended {ba}plan E s m0 ({w.callm}) s
  {rw}exact h ⟨{self.ctx_args}⟩{args} s (initial s) {'⟨0, .refl _ _⟩ ' if self.framed else ''}start {begin} call.start {known}
""")
        return f"""/-! ## 6. The ways through the function, in values

Prove `From0` for the model, and use `prove`. A way goes backwards: `apply way3 c` leaves what is in front of it. For a loop prove its
`FromN` for every round, by induction. -/
/-- The call, its code and its memory. Hand it on. -/
structure Ctx {bp}(plan : AccessPlan) (E : Env) (s : State) (m0 : Mem) : Prop where
  l : Layout.Placed plan E {pc_e} listing {wd_e}
  good : E.Safe
  det : CodeDet E.code
  call : Call E s m0{callees}
{'' if self.reached else ended}open Steps.{w.name}
open CertiFFI.Card.Entry.CallSafety.Claim.Memory.WriteGen IsaWitness.Forms.Impl IsaWitness.Forms.Impl.Forms
set_option linter.unusedSimpArgs false
set_option maxRecDepth 16000
set_option maxHeartbeats {max(1000000, 250000 * max((len(p.words) for p in self.program.paths), default=0))}
{'' if self.anywhere else 'abbrev img := image' + chr(10)}variable {bi}{{plan : AccessPlan}}
{chr(10).join([*(self.vector_rules() if self.vectors else []), *(self.definition(c) for c in self.cuts)])}
{chr(10).join([named_loads(bounded(grouped(self.way(i)))) for i in range(len(self.program.paths))] + [self.call(i) for i in sorted(self.sites)] + [self.vector(i) for i in sorted(self.vectors)])}
/-- The claim follows from `From0` for the model. -/
theorem prove {{model : {w.model}}} (h : ∀ {bi}{{plan : AccessPlan}} {{E : Env}} {{s : State}} {{m0 : Mem}} (_ : Ctx {ba}plan E s m0){binders}, {start}) : Claim model := by
{last}""" + self.prove_at(start, args, address)

    def prove_at(self, start, args, address):
        """For an array whose length stands in a register, and for a `requires` on an argument: `prove` gives the registers new names, so the
        author could not use that a register holds the length, or meets the condition."""
        w = self.writer
        counted = [t for t in w.m.arrays if not self.reached and t.length[0] == "x" and t.length[1] not in address]
        asked = req_numbers(w.m) if w.m.requires and not self.reached and not w.m.indexed else []
        limited = [t for t in w.m.arrays if t.length[0] == "until" and t.length[2] is not None]
        if not counted and not asked and not limited and not w.m.indexed:
            return ""
        bi, ba = ("{base : BitVec 64} ", "base ") if self.anywhere else ("", "")
        pieces = []
        for t in counted:
            _, r, _, k, b, len_signed = t.length
            if k == 1 and b == 64 and not len_signed:
                pieces.append(f"""/-- The length of `{t.name}` stands in x{r}. -/
theorem Ctx.{t.name}_count (c : Ctx {ba}plan E s m0) : m0.{t.name}.length = s.regs.gpr[{r}].toNat :=
  c.call.{t.name}_count.trans (congrArg BitVec.toNat (arg_64 s {r} (by decide)))
""")
            else:
                conv = "toInt.toNat" if len_signed else "toNat"
                reg_expr = f"s.regs.gpr[{r}]" if b == 64 else f"(BitVec.setWidth {b} s.regs.gpr[{r}])"
                rhs = f"{'' if k == 1 else f'{k} * '}{reg_expr}.{conv}"
                reg_eq = f"arg_64 s {r} (by decide)" if b == 64 else f"arg_low s {r} (by decide) (w := {b}) (by decide)"
                proj = f"fun z : BitVec {b} => {'' if k == 1 else f'{k} * '}z.{conv}"
                pieces.append(f"""/-- The length of `{t.name}` stands in x{r}. -/
theorem Ctx.{t.name}_count (c : Ctx {ba}plan E s m0) : m0.{t.name}.length = {rhs} :=
  c.call.{t.name}_count.trans (congrArg ({proj}) ({reg_eq}))
""")
        if asked:
            lets = "".join(f"let {nm} := " + (f"s.regs.gpr[{r}]" if b == 64 else f"BitVec.setWidth {b} s.regs.gpr[{r}]") + "; " for nm, b, r in asked)
            rules = ", ".join(dict.fromkeys(f"arg_64 s {r} (by decide)" if b == 64 else f"arg_low s {r} (by decide) (w := {b}) (by decide)" for _, b, r in asked))
            pieces.append(f"""/-- Your `requires`, with the registers themselves. -/
theorem Ctx.required (c : Ctx {ba}plan E s m0) : (let m := m0; {lets}{w.m.requires}) := by
  have h := c.call.required
  rw [{rules}] at h
  exact h
""")
        lemmas = "".join(pieces)
        here = re.sub(r"\bx(\d+)\b", r"s.regs.gpr[\1]", start)
        if slot := w.m.indexed:
            return f"""
theorem prove_at {{model : {w.model}}} (h : ∀ {{plan : AccessPlan}} {{E : Env}} {{s : State}} {{m0 : Mem}}
    (_ : Ctx plan E s m0), s.regs.gpr[{slot.reg}].toNat = Selection.ix.val → {here}) : Claim model := by
  refine claim fun {{plan E s m0}} l good det start call => ?_
  have ix := call.required.2
  rw [arg_64 s {slot.reg} (by decide)] at ix
  show Ended plan E s m0 ({w.callm}) s
  {self.entry[0]}exact h ⟨{self.ctx_args}⟩ ix s (initial s) {self.entry[1]}
"""
        hints = [f"`c.{t.name}_count`" for t in counted] + ["`c.required`"] * bool(asked) + [f"`c.call.{t.name}_bound`" for t in limited]
        return f"""{lemmas}/-- As `prove`, with the registers themselves in place of names for them. Use it with {' and '.join(hints)}. -/
theorem prove_at {{model : {w.model}}} (h : ∀ {bi}{{plan : AccessPlan}} {{E : Env}} {{s : State}} {{m0 : Mem}} (_ : Ctx {ba}plan E s m0), {here}) : Claim model := by
  refine claim fun {{{ba}plan E s m0}} {'page lowBase ' if self.anywhere else ''}l good det start {'callees ' if w.m.calls else ''}{'canSign ' if self.signed else ''}{'low lr ' if self.jumps else ''}{'enabled ' if self.vectors else ''}call => ?_
  show Ended {ba}plan E s m0 ({w.callm}) s
  {self.entry[0]}exact h ⟨{self.ctx_args}⟩ s (initial s) {self.entry[1]}
"""


def assumed_calls(elf, function, out, assumes):
    """{instruction: name} and {name: (address, addresses of the calls, its Writer)} for the functions that are only assumed."""
    from tools.open_door import memory
    from walk_gen.safety import linked
    try:
        _, _, left = paths.reached(elf, function, [], list(assumes))
    except SystemExit as e:
        raise SystemExit(str(e).replace("--never ", "assumes ")) from None
    if other := next(((n, a) for n, a in left.values() if n not in assumes), None):
        raise SystemExit(f"ERROR: {function} calls {other[0]} at {other[1]:#x}: name it in the description, behind `calls` if it has a proof, else behind `assumes`")
    sites = {i: n for (_, i), (n, _) in left.items()}
    from tools.open_door import ranges
    fn = ranges.load_image(linked, elf, [function], frozenset(a for _, a in left.values()), by_hand=False, loader_read=constants.with_loader(pathlib.Path(elf).read_bytes()))[function]
    if (tail := next((i for i in sites if fn.rows[i].tag != "bl"), None)) is not None:
        raise SystemExit(f"ERROR: {function}, instruction {tail}: a jump into {sites[tail]} at the end. Not supported yet for an assumed function")
    whole = {}
    for c in assumes:
        file, begin = out / "OpenDoor" / c / "Memory.lean", memory.ASSUMED.split("{source}")[0]
        text = file.read_text(encoding="utf-8") if file.is_file() else ""
        if not text.startswith(begin):
            raise SystemExit(f"ERROR: assumes {c}: write its Memory.lean first, with the same command and --assumed: {file}")
        source = text[len(begin):].split(memory.END)[0]
        writer = memory.Writer(c, memory.read(source), source, memory.RULES, assumed=True)
        writer.text()
        memory.assumable(c, writer.m)
        whole[c] = next(a for n, a in left.values() if n == c), [fn.pc + 4 * i for i, n in sorted(sites.items()) if n == c], writer
    return fn, sites, whole


def _load_fns(elf, names, other=None, never=frozenset(), tables=()):
    """`other`: reads the instructions that the usual reader does not know (vectors.decode). `never`: the addresses of functions whose calls are left out."""
    from tools.open_door import listing, ranges, shifted
    from walk_gen.safety import linked
    if not shifted.movable(elf.read_bytes()):
        return ranges.load_image(linked, elf, list(names), never, by_hand=True, other=other, loader_read=constants.with_loader(pathlib.Path(elf).read_bytes()))
    loaded = {f: listing.read(elf, f, tables, selected=names) for f in names}
    found = {f: (pc, 4 * len(ws), None) for f, (_, pc, ws, _) in loaded.items()}
    words = {f: tuple(ws) for f, (_, _, ws, _) in loaded.items()}
    entries = {}
    for _, _, _, ns in loaded.values():
        for pc, syms in ns.items():
            entries.setdefault(pc, set()).update(syms)
    graph = linked._calls(found, words, entries, lambda _: None, frozenset(), other)
    return {f: linked._function(f, found[f][0], words[f], graph[f], True, other) for f in names}


BY_HAND = "Leave out --elf: then `memory` writes the statement without the ways, and you prove the ways by hand with the files of `paths --never`"


def never_alone(never, assumes, movable):
    """`memory` asks this before anything else: another refusal could advise --never."""
    if never and (assumes or movable):
        raise SystemExit(f"ERROR: --never together with {'`assumes`' if assumes else 'a file that is loaded at any address'} is not supported yet"
                         + ("" if assumes else f". {BY_HAND}"))


def maker(elf, function, cuts, out=None, calls=(), assumes=(), signed=False, anywhere=False, never=(), tables=()):
    """For memory.py: section 6 of the file, from its writer. `calls`: the functions that the description names. Their own descriptions stand in
    the heads of their Memory.lean in the folder `out`. `never`: as for paths, the ways to a call of such a function are left out."""
    from tools.open_door import memory, shifted
    movable = shifted.movable(elf.read_bytes())
    if movable and not anywhere:
        raise SystemExit(f"ERROR: {elf} can be loaded at any address (PIE/shared): add `anywhere` to the description")
    if not movable and anywhere:
        raise SystemExit(f"ERROR: {elf} has fixed load addresses: remove `anywhere` from the description")
    if calls and assumes:
        raise SystemExit("ERROR: `calls` and `assumes` in one function are not supported together yet")
    never_alone(never, assumes, movable)
    gone = paths.reached(elf, function, list(calls), never)[2] if never else {}
    shut, away = frozenset(i for f, i in gone if f == function), frozenset(a for _, a in gone.values())
    if other := sorted({n for n, _ in gone.values()} - set(never)):
        raise SystemExit(f"ERROR: {function} calls {other[0]}, too: name it behind `calls` if it has a proof, or give --never {other[0]} to leave out the ways to it")
    if assumes:
        fn, sites, whole = assumed_calls(elf, function, out, assumes)
        program = paths.program(fn.rows, sorted({0, *cuts, *sites, *(i + 1 for i in sites)}), frozenset(sites))
        def assumed(writer):
            return Ways(writer, program, sites, {c: x[2] for c, x in whole.items()}).emit()
        assumed.assumes = whole
        return assumed
    if not calls:
        try:
            fn = _load_fns(elf, [function], never=away, tables=tables)[function]
        except Gap as e:
            raise SystemExit(f"ERROR: {e}\nIf {function} calls a function of this program that has a proof of its own: write `stack N calls NAME` behind `returns`")
        has_sign = any(r.tag in ("paciasp", "autiasp") for r in fn.rows)
        if has_sign and not signed:
            raise SystemExit(f"ERROR: {function} signs its return address (paciasp/autiasp), but the description does not say `signed`. Add `signed` to the description (WorksSigned)")
        if signed and not has_sign:
            raise SystemExit(f"ERROR: the description of {function} says `signed`, but {function} does not sign its return address (paciasp/autiasp)")
        program = paths.program(fn.rows, sorted({0, *cuts}), never=shut)
        def leaf(writer):
            return Ways(writer, program, pc=fn.pc).emit()
        leaf.prepare = lambda writer: prepare_writer(writer, program)
        return leaf
    order, sites, _ = paths.reached(elf, function, list(calls), never)
    callees = {}
    for c in calls:
        file = out / "OpenDoor" / c / "Memory.lean"
        if not file.is_file():
            raise SystemExit(f"ERROR: calls {c}: write its Memory.lean first, with the same command: {file}")
        text = file.read_text(encoding="utf-8")
        source = text[len(memory.BEGIN):].split(memory.END)[0]
        callees[c] = memory.Writer(c, memory.read(source), source, memory.RULES)
        if memory.memory_until.present(callees[c].m.arrays):
            memory.stop(f"a call of {c} with `until` is not supported")
        callees[c].bytes = memory.written_bytes(text)
        if callees[c].m.assumes:
            raise SystemExit(f"ERROR: calls {c}: it has `assumes`, which is not supported behind `calls` yet")
        for d in callees[c].m.calls:
            if d not in calls:
                raise SystemExit(f"ERROR: calls {c}: it calls {d}, which is missing behind `calls` here")
        if callees[c].m.anywhere != anywhere:
            raise SystemExit(f"ERROR: calls {c}: its description disagrees on `anywhere` with {function}")
        if (signed or anywhere) and (callees[c].m.calls or callees[c].m.constants):
            raise SystemExit(f"ERROR: calls {c}: it {'calls other functions itself' if callees[c].m.calls else 'reads a table (`constants`)'}. "
                             f"That is not supported yet behind a function with `{'signed' if signed else 'anywhere'}`")
        callees[c].text()
    image = _load_fns(elf, [*order, function], never=away)
    fn = image[function]
    signers = [f for f in (function, *order) if any(r.tag in ("paciasp", "autiasp") for r in image[f].rows)]
    signed_callees = [c for c in calls if callees[c].m.signed]
    if (signers or signed_callees) and not signed:
        who = ", ".join(dict.fromkeys(signers + signed_callees))
        msg = (f"{function} reaches {who}, which signs its return address (paciasp/autiasp), but the description of {function} does not say `signed`"
               if function not in signers else
               f"{function} signs its return address (paciasp/autiasp), but the description does not say `signed`")
        raise SystemExit(f"ERROR: {msg}. Add `signed` to the description (WorksSigned)")
    if signed and not signers and not signed_callees:
        raise SystemExit(f"ERROR: the description of {function} says `signed`, but neither {function} nor any reached callee signs its return address (paciasp/autiasp)")
    jumps = {i for i in sites if fn.rows[i].tag == "jump"}
    successors = {i + 1 for i in sites if i not in jumps}
    program = changed(paths.program(fn.rows, sorted({0, *cuts, *sites, *successors}), frozenset(sites), never=shut), keep_key=bool(function in signers))
    callee_pcs = {c: image[c].pc for c in calls}
    def ways(writer):
        if jumps and any(callee.m.calls for callee in callees.values()):
            raise SystemExit("ERROR: a function that jumps to another one at its end, and reaches one that calls others itself, is not supported yet")
        if jumps and (writer.m.constants or any(callee.m.constants for callee in callees.values())):
            raise SystemExit("ERROR: `constants` in a function that jumps to another one at its end, or in the one it jumps to, is not supported yet")
        for c, callee in callees.items():
            for t in callee.m.constants:
                want = callee.bytes[t.name]
                if not any(writer.bytes.get(u.name) == want for u in writer.m.constants):
                    if t.name in writer.bytes:
                        got = writer.bytes[t.name]
                        if (got[0], len(got[1])) == (want[0], len(want[1])):
                            raise SystemExit(f"ERROR: calls {c}: its table {t.name} ({len(want[1])} bytes at {want[0]:#x}) has different bytes in OpenDoor/{c}/Memory.lean than here")
                        raise SystemExit(f"ERROR: calls {c}: its table {t.name} has {len(want[1])} bytes at {want[0]:#x} in OpenDoor/{c}/Memory.lean, "
                                         f"and {t.name} here has {len(got[1])} bytes at {got[0]:#x}")
                    raise SystemExit(f"ERROR: calls {c}: it reads the table {t.name} ({len(want[1])} bytes at {want[0]:#x}), which is missing behind `constants` here")
        w = Ways(writer, program, sites, callees, pc=fn.pc, callee_pcs=callee_pcs)
        if w.local_ro_overlap:
            ways.rows = True
        ways.locals = bool(w.locals or w.local_arrays)
        return w.emit()
    ways.jumps = jumps
    ways.prepare = lambda writer: prepare_writer(writer, program, sites)
    ways.rows = any(callee.m.arrays for callee in callees.values())
    ways.amounts = any((len(a.length) == 6 and (a.length[3] != 1 or a.length[4] != 64 or a.length[5])) or (len(a.length) == 4 and (a.length[0] != 1 or a.length[3])) for callee in callees.values() for a in callee.m.arrays)
    return ways
