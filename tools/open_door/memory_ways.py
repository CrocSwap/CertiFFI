# SPDX-License-Identifier: Apache-2.0
"""The ways through one function as theorems about the values of memory.py.

`FromN r m x0 x1 …` says: a call that stands at instruction N, with this memory and these registers, ends as `r` says. Each way
from a cut to the next one, or to the return, gives a theorem `wayK` that goes backwards along it. No machine word is left in them:
a register that holds the address of element i is the number i, a load is a field or an element, a branch a condition on values.
What stays open for the author stands in front of each theorem: is the index inside, which way does the branch go, what comes next.
Nothing here is trusted: these are theorems like any other.
"""
from dataclasses import dataclass, replace as changed
import re
from textwrap import indent

from tools.open_door import paths
from tools.open_door.memory import name
from walk_gen.safety import loop_memory, scalar_value  # noqa: E402  (paths sets the search path)
from walk_gen.safety.compose import Gap  # noqa: E402
from walk_gen.safety.hand import LONGEST, opposite, replace  # noqa: E402
from walk_gen.safety.loop_paths import Segment  # noqa: E402
from walk_gen.safety.scalar import Entry, reduce, rewrites  # noqa: E402
from walk_gen.safety.scalar_flow import _bit  # noqa: E402
from walk_gen.safety.scalar_frame import bounded, grouped  # noqa: E402

RAW = ("raw",)
OWN = 32        # a value of the function's own at place k of its stack has the number OWN + k, behind the registers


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


@dataclass(frozen=True)
class Frame:
    """The function's own stack at one place of the code. `sp`: the distance from the lowest lent byte. `slots`: (distance, register), newest first:
    what this register held at the call stands there. With a number from OWN on it is a value of the function's own. `dirty`: the registers from 18 on that do not hold now what they held at the call."""
    sp: int
    slots: tuple = ()
    dirty: frozenset = frozenset()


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


def position(a, x):
    """The address of an element. A name with ' at its end is a constant of the program file."""
    if a[-1] == "'":
        return f"({a[:-1]}At {atom(x)})"
    return f"(itemAt s {a}Array {atom(x)})"


def pointer(text):
    """("base", struct, offset) or ("pos", array, index), if the text is the address of a thing."""
    if not bracketed(text):
        return None
    if m := re.fullmatch(r"\((\w+)Block\.base s(?: \+ (\d+)#64)?\)", text):
        return "base", m[1], int(m[2] or 0)
    if m := re.fullmatch(r"\(itemAt s (\w+)Array (.*)\)", text, re.S):
        x = m[2]
        return "pos", m[1], x[1:-1] if x.startswith("(") else x
    if m := re.fullmatch(r"\((\w+)At (.*)\)", text, re.S):
        x = m[2]
        return "pos", m[1] + "'", x[1:-1] if x.startswith("(") else x
    return None


def sides(prop):
    """`A op B` at the outside of a condition."""
    depth = 0
    for i, c in enumerate(prop):
        depth += (c in "([{") - (c in ")]}")
        if not depth and (m := re.match(r" (=|≠|<|≤) ", prop[i + 1:])):
            return prop[:i + 1], m[1], prop[i + 1 + len(m[0]):]
    return None


class Way:
    """The memory along one way. It takes the place of the struct loads in scalar.reduce."""

    def __init__(self, ways, index, path):
        self.w, self.m, self.index, self.path = ways, ways.writer.m, index, path
        self.texts, self.binders, self.known, self.there, self.pointers = [], [], {}, {}, set()
        self.step = 0               # `now` speaks of the memory in front of this step
        self.now, self.widths, self.long, self.data = "now", {}, {}, {}
        self.frame, self.slots, self.sps = ways.frame[path.words[0]], "slots", 0
        self.spilled = {r: ways.text(path.words[0], r) for _, r in self.frame.slots if r >= OWN}      # the function's own values on its stack
        self.said, self.apart = {}, {}      # what a name v5 stands for; the text of a distance in an array -> (array, position)
        # What each field holds now, and the arrays.
        self.cur, self.changed = {}, set()
        for t in ways.writer.all:
            if t.struct:
                for f, *_ in t.struct.fields:
                    self.cur[t.name, f] = f"{'y_' + t.name if t.null else 'm.' + t.name}.{ways.name(f)}"
            else:
                self.cur[t.name] = f"m.{t.name}"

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
        return pointer(text) is not None

    def read(self, i, reg):
        """A proof of what a register holds in front of step i."""
        first = [f"h{reg}"] if reg in self.w.live[self.path.words[0]] else []
        if not first and self.w.stack and reg >= 18 and reg not in self.w.frame[self.path.words[0]].dirty:
            first = [f"kept {reg} (by decide) (by decide) (by decide)"]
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
        lines.append(f"have at{i} : Here s m0 {self.memory()} {snap(i)}.V := by rw [{rules}]; exact {self.now}")
        if self.w.stack:
            lines.append(f"have saved{i} : Saves s {self.w.stack} {self.slot_list(frame or self.frame)} {snap(i)}.V := by rw [{rules}]; exact {self.slots}")
            self.slots = f"saved{i}"
        self.step, self.now = i, f"at{i}"
        return lines

    # --- the memory as one Lean value
    def memory(self):
        parts = []
        for t in self.w.writer.all:
            if t.struct:
                new = [f"{self.w.name(f)} := {self.cur[t.name, f]}" for f, *_ in t.struct.fields if (t.name, f) in self.changed]
                if new:
                    old = f"y_{t.name}" if t.null else f"m.{t.name}"
                    value = f"{{ {old} with {', '.join(new)} }}"
                    parts.append(f"{t.name} := " + (f"some {value}" if t.null else value))
            elif t.name in self.changed:
                parts.append(f"{t.name} := {self.cur[t.name]}")
        return f"{{ m with {', '.join(parts)} }}" if parts else "m"

    def length_of(self, a):
        """`X ≤ length now` from `X ≤ m0.length`, and back."""
        return f"({a}_length now)"

    def item(self, a):
        """How the rules for addresses begin, and what they get first."""
        return ("entryAt", f"0 {a[:-1]}_ {self.w.writer.thing(a).size}") if a[-1] == "'" else ("itemAt", f"s {a}Array")

    def number(self, text):
        """The address as a number, if it stands in the program file and depends on nothing."""
        if m := re.fullmatch(r"(\d+)#64", text):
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

    def inside(self, word, a, x, more=0):
        """A proof of x + more < length, at the values of now."""
        if a[-1] == "'":
            count, text = self.w.writer.thing(a).count, plus(x, more)
            if text.isdigit():
                if int(text) >= count:
                    raise self.gap(word, f"a load of entry {text} of {a[:-1]}, which has {count} entries")
                return "(by decide)"
            return next((n for n, t in self.known.items() if t == f"{text} < {count}"), None) or self.bind(f"in{word}", f"{text} < {count}")
        text = f"{plus(x, more)} < m.{a}.length"
        name = next((n for n, t in self.known.items() if t == text), None) or self.bind(f"in{word}", text)
        return name if a not in self.changed else f"(by simpa using {name})"

    def bound(self, word, a, x, side):
        """A proof of x ≤ m0.length."""
        if x == "0":
            return "(Nat.zero_le _)"
        for n, t in self.known.items():
            if t == f"{x} < m.{a}.length":
                return f"(le_length (Nat.le_of_lt {n}) {self.length_of(a)})"
            if m := re.fullmatch(rf"(.*) < m\.{a}\.length", t):
                if plus(m[1], 1) == x:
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

    def slot_list(self, frame):
        return "[" + ", ".join(f"({k}, {self.spilled[r] if r >= OWN else f's.regs.gpr[{r}]'})" for k, r in frame.slots) + "]"

    def moved(self, i, word, wb, proof, snap):
        """`have` for the stack pointer behind step i, which moves it by wb bytes."""
        self.sps = i + 1
        how = f"(saved_sp _ _ _).trans {proof}" if self.w.rows[word].tag == "stpPre" else f"by dsimp only [path{self.index}.after{word}]; exact {proof}"
        return f"have sp{i + 1} : {snap(i + 1)}.sp = below s {self.w.stack} + BitVec.ofNat 64 {self.frame.sp} := {how}"

    def copies_sp(self, i, word, row, values, snap, g):
        """`mov x29, sp`: nobody needs its value. `sub sp` and `add sp` change no register. None for all else that reads or writes the stack pointer."""
        if self.w.stack and (by := adjusts_sp(row)) is not None:
            lines, sp = self.pointer_to_stack(i, snap)
            self.frame, self.sps = self.w.over(self.frame, word), i + 1
            lines += [f"have sp{i + 1} : {snap(i + 1)}.sp = below s {self.w.stack} + BitVec.ofNat 64 {self.frame.sp} := "
                      f"(IsaWitness.Release.Export.KitL1.addSubImmU_val64 _ _ _ rfl).trans (FrameSlots.{'lower' if by < 0 else 'move'} {sp} (by decide +kernel))",
                      f"have write{i} : {g(i + 1)} = {g(i)} := by rw [path{self.index}.after{word}]"]
            return lines, None, None
        if self.m.constants and row.tag == "adrp":
            rd = row.fields[2]
            page = self.w.program_page(word, row)
            return [f"have write{i} : {g(i + 1)} = {g(i)}.setIfInBounds {rd} {page}#64 := congrArg (fun z => {g(i)}.setIfInBounds {rd} z)",
                    f"  (page_address _ ⟨{', '.join(map(str, row.fields))}⟩ (site image {word}) _ (by decide +kernel))"], rd, f"{page}#64"
        if self.m.constants and row.tag == "addImm" and row.fields[0] and not row.fields[4] and 31 not in row.fields[1:3] and (
                start := self.number(values.get(row.fields[2], ""))) is not None:
            # A compiler also builds the address of a table from that of another one.
            _, rd, rn, low, _ = row.fields
            found = self.in_table(start + low)
            text = position(found[0], str(found[1])) if found else f"{start + low}#64"
            return [f"have page{word} : {g(i)}[{rn}] = {values[rn]} := {self.read(i, rn)}",
                    f"have write{i} : {g(i + 1)} = {g(i)}.setIfInBounds {rd} {text} := congrArg (fun z => {g(i)}.setIfInBounds {rd} z)",
                    f"  (low_address (site image {word}) _ {rd} {rn} {low} (page := {values[rn]}) (by decide) page{word} (by decide +kernel))"], rd, text
        if not self.w.stack or row.tag != "addImm" or row.fields[2] != 31 or row.fields[1] == 31:
            return None
        rd = row.fields[1]
        lines, _ = self.pointer_to_stack(i, snap)
        return lines + [f"obtain ⟨z{word}, write{i}⟩ : ∃ z, {g(i + 1)} = {g(i)}.setIfInBounds {rd} z := ⟨_, rfl⟩"], rd, f"z{word}"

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
        places = [k + 8 * j for j in range(len(lanes))]
        if store:
            stay = [n for n, slot in enumerate(old.slots) if slot[0] not in places]
            if len(stay) < len(old.slots):          # what stood there is gone
                rest = self.slot_list(changed(old, slots=tuple(old.slots[n] for n in stay)))
                lines.append(f"have rest{word} : Saves s {N} {rest} {pre}.V := {self.slots}.pick {stay} rfl")
                self.slots = f"rest{word}"
        given = f"{self.now} c.call.room {self.slots} (p := {address}) addr{word}"
        if store:
            now = dict(self.frame.slots)
            for j, rt in enumerate(lanes):
                text = f"s.regs.gpr[{rt}]"
                if now[places[j]] >= OWN:
                    text = "0#64" if rt == 31 else values.get(rt)
                    if text is None:
                        raise self.gap(word, f"the tool does not know the value of x{rt} that is stored")
                    self.spilled[now[places[j]]] = text
                if rt != 31:
                    lines.append(f"have src{word}_{j} : {pre}.g[{rt}] = {text} := {self.read(i, rt)}")
            if two:
                whole = f"(d := IsaWitness.Release.Export.KitStp.stpLE (IsaWitness.Forms.Impl.LdstKit.storeData 64 {lanes[0]} (IsaWitness.Release.Export.KitL1.onGpr {pre}.g)) (IsaWitness.Forms.Impl.LdstKit.storeData 64 {lanes[1]} (IsaWitness.Release.Export.KitL1.onGpr {pre}.g)))"
                data = " ".join("rfl" if rt == 31 else f"((IsaWitness.Release.Export.Entry.CallSafety.Claim.Memory.stored_x _ {rt} (by decide)).trans src{word}_{j})" for j, rt in enumerate(lanes))
                lines.append(f"have acc{word} := Now.pushTwo (al := {al}) {given} rfl (by decide) (by decide) (by decide) rfl {whole} (IsaWitness.Release.Export.Entry.CallSafety.Claim.Memory.WriteGen.two_x {data})")
            else:
                whole = f"(d := Sail.BitVec.castWidth (IsaWitness.Forms.Impl.LdstKit.storeData 64 {lanes[0]} (IsaWitness.Release.Export.KitL1.onGpr {pre}.g)))"
                data = "((Sail.BitVec.castWidth_eq _).trans rfl)" if lanes[0] == 31 else f"(data_x _ {lanes[0]} (by decide) src{word}_0)"
                lines.append(f"have acc{word} := Now.push {given} (by decide) (by decide) rfl {whole} {data}")
            lines += [f"have span{word} := acc{word}.1", f"have perm{word} := acc{word}.2.1",
                      f"have now{word} : Here s m0 {self.memory()} {post}.V := acc{word}.2.2.1",
                      f"have slots{word} : Saves s {N} {self.slot_list(self.frame)} {post}.V := acc{word}.2.2.2",
                      f"have write{i} : {g(i + 1)} = {g(i)} := " + ("saved_regs _ _ _" if row.tag == "stpPre" else f"by rw [path{self.index}.after{word}]")]
            self.now, self.step, self.slots = f"now{word}", i + 1, f"slots{word}"
            result = []
        else:
            at = [next(n for n, slot in enumerate(old.slots) if slot[0] == k + 8 * j) for j in range(len(lanes))]
            values_ = [self.spilled.get(old.slots[n][1], f"s.regs.gpr[{old.slots[n][1]}]") for n in at]
            # A restored register can itself be an argument inside a snapshot read.
            # Group it here, since grouped() can match the whole outer read.
            held = [atom(x) for x in values_]
            if two:
                lines.append(f"have acc{word} := Now.popTwo (al := 8) {given} rfl (by decide) (by decide) {at[0]} {at[1]} rfl rfl")
                self.data[f"lo{word}"], self.data[f"hi{word}"] = held
            else:
                lines.append(f"have acc{word} := Now.pop {given} (by decide) {at[0]} rfl")
                self.data[f"d{word}"] = held[0]
            self.texts[i] = "".join(" " + x for x in held)
            pre, post = snap(i), snap(i + 1)
            lines += [f"have span{word} := acc{word}.1", f"have perm{word} := acc{word}.2"]
            target = g(i)
            for rt, x in zip(lanes, held):
                target = f"({target}.setIfInBounds {rt} {x})"
            proof = "rfl" if two else f"congrArg (fun z => {g(i)}.setIfInBounds {lanes[0]} z) (Transfer.loadX _)"
            lines.append(f"have write{i} : {g(i + 1)} = {target} := {proof}")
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
        return changed(self.frame, dirty=frame.dirty)

    def pointer_to_stack_at(self, i, snap, frame):
        now, self.frame = self.frame, frame
        found = self.pointer_to_stack(i, snap)
        self.frame = now
        return found

    # --- loads and stores
    def load(self, i, word, row, step, values, snap, g, base):
        rn, size, lanes, off, wb = step.access
        lanes = lanes if isinstance(lanes, tuple) else (lanes,)
        store = row.tag.startswith("st")
        self.texts += [""] * (i + 1 - len(self.texts))
        if rn == 31:
            if not self.w.stack:
                raise self.gap(word, "a load or a store on the function's own stack. Say in the description how many bytes its caller lends it: "
                                     "`stack 32` behind the result, a multiple of 16")
            return self.own(i, word, row, step, values, snap, g)
        if row.tag.startswith("ldrs"):
            raise self.gap(word, "a load that keeps the sign. That is not supported yet")
        where, far = pointer(values.get(rn, "")), None
        if self.m.constants and off is not None and wb is None and (start := self.number(values.get(rn, ""))) is not None:
            far = self.in_table(start + off)        # adrp, and the rest of the address in the load itself
            where = far and ("pos", far[0], str(far[1]))
        swapped = False         # gcc writes ldrb w0, [index, address], too: for bytes it is the same sum
        if where is None and row.tag == "ldrbReg" and row.fields[-4:-2] == (3, 0):
            where = pointer(values.get(row.fields[-5], ""))
            swapped = where is not None
        if where is None:
            raise self.gap(word, f"the address comes from x{rn} = {values.get(rn, '?')}. The memory line names nothing at this address")
        pre, post = snap(i), snap(i + 1)
        whole, moved = size * len(lanes), wb is not None
        if len(lanes) == 2:
            start = f"(baseOf {pre}.g {pre}.sp {rn})"
            address = start if row.tag.endswith("Post") else f"({start} + BitVec.ofInt 64 ({off}))"
        else:
            address = f"({loop_memory.effective(row, pre, frame=loop_memory.OPEN_FRAME)})"
        lines = self.bring(i, snap)
        lines += [f"have base{word} : {g(i)}[{rn}] = {values[rn]} := {base}"]
        after = off is not None and row.tag.endswith("Post")
        if off is None:
            rm, opt, shift = row.fields[-5:-2]
            shift = shift and size.bit_length() - 1
            if where[0] != "pos":
                raise self.gap(word, f"an index into the struct {where[1]}. That is not supported yet")
            if opt not in (2, 3, 6) or rm == 31 or row.tag not in ("ldrReg", "ldrhReg", "ldrbReg"):
                raise self.gap(word, "a load or a store with this kind of index register. Only ldr, ldrh and ldrb are supported yet, with an index of 64 bits or of 32 bits (uxtw, sxtw)")
            plain_byte = row.tag == "ldrbReg" and (opt, row.fields[-3]) == (3, 0)       # its address has the register itself, not an extended one
        thing = self.w.writer.thing(where[1])
        if where[1][-1] == "'" and (store or len(lanes) == 2):
            raise self.gap(word, f"a store into {thing.name}, a constant" if store else f"a load of two entries of {thing.name} at once. That is not supported yet")
        # Which field or element is it?
        if where[0] == "base":
            total = where[2] + (0 if after else off)
            fields, at = [], total
            for _ in lanes:
                f = next((f for f in thing.struct.fields if f[2] == at and f[1] == size), None)
                if f is None:
                    raise self.gap(word, f"bytes {at} to {at + size - 1} of {thing.name} are not one field of the struct line")
                fields.append(f[0])
                at += size
            target = f"{thing.name}Block.base s + BitVec.ofNat 64 {total}"
            how = f"congrArg (fun z => z + BitVec.ofInt 64 ({off})) base{word}"
            if where[2]:
                how = f"({how}).trans (BitVec.add_assoc _ _ _)"
            if after:
                how = f"base{word}.trans (BitVec.add_zero _).symm"
            rule = "_".join([thing.name, *fields])
            extra = self.exists(thing)
        else:
            a, x = where[1], where[2]
            if thing.size != size:
                raise self.gap(word, f"{size} bytes at a time from {a}, whose elements have {thing.size}. That is not supported yet")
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
                if found is None:
                    raise self.gap(word, f"x{rn if swapped else rm} = {values.get(rn if swapped else rm, '?')} does not count whole elements of {a}")
                zero = "" if shift else ".trans (BitVec.shiftLeft_zero _)"
                if plain_byte:
                    lines += [f"have index{word} : {pre}.g[{rm}] = {number} := {self.read(i, rm)}",
                              f"have off{word} : IsaWitness.Release.Export.KitL1.rd64G {rm} {pre}.g = {number} := (WordResult.read64 (g := {pre}.g) {rm} (by decide)).trans index{word}"]
                else:
                    lines.append(f"have off{word} : regOffsetG {rm} {opt} {shift} {pre}.g = {number}{f' <<< ({shift} : Nat)' if shift else ''} := "
                                 f"({rule} (rm := {rm}) (k := {shift}) (by decide) (by decide) rfl ({self.read(i, rm)})){short}{zero}")
                turned = f"(BitVec.add_comm _ _).trans ({found[1]})" if swapped else found[1]
                x, how = pointer(found[0])[2], f"(congr_two (fun x y => x + y) base{word} off{word}).trans ({turned})"
            elif after:
                how = f"base{word}"
            elif far:
                how = f"(congrArg (fun z => z + BitVec.ofInt 64 ({off})) base{word}).trans (by decide +kernel)"
            else:
                other = (a[-1] == "'" and (off < 0 or off >= len(self.w.writer.bytes[thing.name][1]))
                         and self.in_table(self.w.writer.bytes[thing.name][0] + off))
                if other and self.w.writer.thing(other[0]).size == size:
                    src = thing.name
                    a, thing = other[0], self.w.writer.thing(other[0])
                    if other[1] == 0:
                        how = f"(congrArg (fun z => z + BitVec.ofInt 64 ({off})) base{word}).trans (entryAt_shift_table 0 {src}_ {thing.name}_ {size} {atom(x)} (BitVec.ofInt 64 ({off})) (by decide +kernel))"
                    else:
                        how = f"(congrArg (fun z => z + BitVec.ofInt 64 ({off})) base{word}).trans (entryAt_other 0 {src}_ {thing.name}_ {size} {atom(x)} {other[1]} (BitVec.ofInt 64 ({off})) (by decide +kernel))"
                        x = plus(x, other[1])
                else:
                    if off % size:
                        raise self.gap(word, f"{off} bytes behind an element of {a} is not the start of an element")
                    if off < 0:
                        raise self.gap(word, "an address in front of the one in the register. That is not supported yet")
                    if a[-1] == "'" and off >= len(self.w.writer.bytes[thing.name][1]):
                        raise self.gap(word, f"a load {off} bytes behind the start of {thing.name}, which has {len(self.w.writer.bytes[thing.name][1])} bytes")
                    how = f"(congrArg (fun z => z + BitVec.ofInt 64 ({off})) base{word}).trans ({self.item(a)[0]}_add {self.item(a)[1]} {atom(x)} {off // size})"
                    x = plus(x, off // size)
            target, fields = position(a, x)[1:-1], None
            rule = thing.name + ("_two" if len(lanes) == 2 else "")
            extra = ""
        lines.append(f"have addr{word} : {address} = {target} := {how}")
        call = f"c.call {self.now}{extra} (p := {address}) addr{word}"
        if where[0] == "pos":
            call += " " + self.inside(word, a, x, len(lanes) - 1)
        result = []
        if store:
            lines += self.store(i, word, row, size, lanes, thing, fields, where, rule, call, values, post, pre, x if where[0] == "pos" else None, 0 if after else off)
            target = g(i)
        else:
            lines.append(f"have acc{word} := load_{rule} {call}")
            raws, nice, proofs = [], [], []
            for j, rt in enumerate(lanes):
                raw, text, proof = self.value(word, thing, fields[j] if fields else None, plus(x, j) if not fields else None, size)
                raws.append(raw)
                nice.append(text)
                proofs.append(proof)
            data = raws[0] if len(lanes) == 1 else f"({'IsaWitness.Release.Export.SvebM1b.pair16' if size == 8 else 'Pair32.pair8'} {raws[0]} {raws[1]})"
            self.texts[i] = "".join(" " + r for r in raws)
            for name, raw in zip([f"d{word}"] if len(lanes) == 1 else [f"lo{word}", f"hi{word}"], raws):
                self.data[name] = raw
            pre, post = snap(i), snap(i + 1)
            lines += [f"have span{word} := acc{word}.1", f"have perm{word} : ReadOK s {pre}.V {address} {whole} {data} := acc{word}.2"]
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
                ready = "Transfer.loadX _" if size == 8 else "IsaWitness.Release.Export.Entry.CallSafety.Transfer.loadW _ (by decide)"
                if proofs[0] != "rfl":
                    ready = f"({ready}).trans ({proofs[0]})"
                step_ = f"congrArg (fun z => {g(i)}.setIfInBounds {rt} z) ({ready})"
            steps = [step_]
        if moved:
            steps, target, result = self.move(word, where, thing, rn, wb, steps, target, result, g(i), store, lanes)
        lines.append(f"have write{i} : {snap(i + 1)}.g = {target} := {steps[0] if steps else 'rfl'}")
        return lines, result

    def move(self, word, where, thing, rn, wb, steps, target, result, g, store, lanes):
        """The address register behind a load or a store that moves it."""
        if where[0] != "pos" or wb % thing.size or wb < 0:
            raise self.gap(word, f"the address in x{rn} moves by {wb} bytes. Only whole elements of an array, forwards, are supported")
        n = wb // thing.size
        text = position(where[1], plus(where[2], n))
        proof = f"(congrArg (fun z => z + BitVec.ofInt 64 ({wb})) base{word}).trans ({self.item(where[1])[0]}_add {self.item(where[1])[1]} {atom(where[2])} {n})"
        if store:
            return [f"congrArg (fun z => {g}.setIfInBounds {rn} z) ({proof})"], f"({g}.setIfInBounds {rn} {text})", [(rn, text)]
        if len(lanes) == 2:
            raise self.gap(word, "a load of two registers that also moves the address. That is not supported yet")
        (rt, value), = result
        first = re.fullmatch(r"congrArg \(fun z => .*?\) \((.*)\)", steps[0], re.S)
        inner = steps[0].split(" z) ", 1)[1]
        assert first and inner
        both = f"congr_two (fun x y => ({g}.setIfInBounds {rt} x).setIfInBounds {rn} y) {inner} ({proof})"
        return [both], f"(({g}.setIfInBounds {rt} {value}).setIfInBounds {rn} {text})", [(rt, value), (rn, text)]

    def value(self, word, thing, f, x, size):
        """What a load gives: as the memory says it, as the register shows it, and why both are the same."""
        if f is None:
            a = thing.name
            if thing in self.m.constants:
                raw = f"{a} {atom(x)}"
            else:
                now = self.cur[a]
                name = next(n for n, t in self.known.items() if t.startswith(f"{x} < m.{a}.") or t.startswith(f"{plus(x, 1)} < m.{a}."))
                exact = self.known[name].startswith(f"{x} < ")
                raw = (f"{now}[{x}]" if a not in self.changed and exact else
                       f"{atom(now)}[{x}]'(by {'simpa using' if exact else 'have h := ' + name + '; simp;'} {name if exact else 'omega'})")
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
                    return raw, f"({to.name}Block.base s)", f"({same} _ {was}).trans (c.call.{to.name}_at {was})"
                same = self.bind(f"ptr_{to.name}", f"m.{thing.name}.{self.w.name(f)} = m0.{thing.name}.{self.w.name(f)}", " := by rfl")
                return raw, f"({to.name}Block.base s)" if to.struct else position(to.name, "0"), f"{same}.trans c.call.{to.name}_at"
        if size == 8:
            return raw, raw, "rfl"
        self.widths[raw] = 8 * size
        return raw, f"(BitVec.setWidth 64 {raw})", "rfl"

    def spoken(self, word, text):
        """An address that the function stores or gives back, as a number that a model can name, and why it is the same (None: as it stands)."""
        at = pointer(text)
        if at is None:
            return text, None
        thing = self.w.writer.thing(at[1])
        if thing in self.m.constants:
            raise self.gap(word, f"the address of {thing.name} in the program file as a value. That is not supported yet")
        if at[0] == "pos" and at[2] != "0":
            raise self.gap(word, f"the address of an element of {at[1]} as a number. If it goes into a field, write `position THING.FIELD in {at[1]}`; "
                                 "a result of this kind is not supported yet")
        off = at[2] if at[0] == "base" else 0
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
            return f"{int(m[1]) % (1 << bits)}#{bits}", "by decide"
        if bits == 32 and text in self.long:
            short, used = self.narrow(self.long[text])
            more = f"(narrow32 _).trans (by simp only [{', '.join([*used, 'narrow32'])}] <;> rfl)" if short != self.long[text] else "narrow32 _"
            return short, f"(CompareValue.lowPart 32 (by decide) _).trans ({more})"
        for inner, width in self.widths.items():
            if width == bits and text in (f"(BitVec.setWidth 64 {inner})", f"BitVec.setWidth 64 {inner}"):
                return inner, f"(CompareValue.lowPart {bits} (by decide) _).trans (narrow_wide (by decide) _)"
        return f"(BitVec.setWidth {bits} {text})", f"CompareValue.lowPart {bits} (by decide) _"

    def store(self, i, word, row, size, lanes, thing, fields, where, rule, call, values, post, pre, x, step_off=0):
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
                ready = f"read_{letter} _ {rt} (by decide) {src}" if src else f"read_{letter}_zero _"
                data.append(f"({ready}).trans ({why})" if why and src else ready)
            new.append(value)
        if len(lanes) == 1:
            whole = f"(d := Sail.BitVec.castWidth (IsaWitness.Forms.Impl.LdstKit.storeData {8 * size} {lanes[0]} (IsaWitness.Release.Export.KitL1.onGpr {pre}.g)))"
            proof = data[0]
        else:
            kit, rd = ("stpLE", "rd64G") if size == 8 else ("stpLEW", "rd32G")
            whole = f"(d := IsaWitness.Release.Export.KitStp.{kit} (IsaWitness.Release.Export.KitL1.{rd} {lanes[0]} {pre}.g) (IsaWitness.Release.Export.KitL1.{rd} {lanes[1]} {pre}.g))"
            proof = f"{MOVED if letter == 'x' else 'WriteGen.'}two_{letter} ({data[0]}) ({data[1]})"
        lines.append(f"have acc{word} := store_{rule} {call} {' '.join(given)} {whole} ({proof})")
        lines += [f"have span{word} := acc{word}.1", f"have perm{word} := acc{word}.2.1"]
        for j, value in enumerate(new):
            if fields:
                self.cur[thing.name, fields[j]] = value
                self.changed.add((thing.name, fields[j]))
            else:
                self.cur[thing.name] = f"({self.cur[thing.name]}.set {atom(plus(x, j))} {atom(value)})"
                self.changed.add(thing.name)
        lines.append(f"have now{word} : Here s m0 {self.memory()} {post}.V := acc{word}.2.2")
        if self.w.stack:
            at = self.w.writer.at[thing.name]
            there = f"({thing.name}_slot {self.exists(thing).strip()})" if thing.null else "rfl"
            off = f"{thing.size} * {atom(x)}" if x is not None else where[2] + (step_off or 0)
            n = size * len(lanes)
            fit = (f"(show {off} + {n} ≤ {thing.struct.size} from by decide)" if x is None else
                   f"(show {off} + {n} ≤ {size} * m0.{thing.name}.length from items_fit (size := {size}) (k := {len(lanes)}) (le_length {self.inside(word, thing.name, x, len(lanes) - 1)} {self.length_of(thing.name)}))")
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
        if tag == "addImm" and f[0] and not f[4] and f[2] < 31 and (at := pointer(values.get(f[2], ""))):
            if at[0] == "base":
                return f"({at[1]}Block.base s + {at[2] + f[3]}#64)", "rfl" if not at[2] else "BitVec.add_assoc _ _ _"
            size = self.w.writer.thing(at[1]).size
            if f[3] % size == 0:
                return position(at[1], plus(at[2], f[3] // size)), f"{self.item(at[1])[0]}_add {self.item(at[1])[1]} {atom(at[2])} {f[3] // size}"
        if tag == "addShift" and f[0] and f[1] == 0 and max(f[2], f[4]) < 31 and (at := pointer(values.get(f[4], ""))) and at[0] == "pos":
            return self.scaled(at, values.get(f[2], ""), f[3])
        if tag == "addExtend" and f[0] and f[2] in (2, 3) and max(f[1], f[4]) < 31 and (at := pointer(values.get(f[4], ""))) and at[0] == "pos":
            return self.scaled(at, values.get(f[1], ""), f[3], f[2] == 2, True)
        if tag == "subShift" and f[0] and f[1] == f[3] == 0 and max(f[2], f[4]) < 31:
            a, b = pointer(values.get(f[4], "")), pointer(values.get(f[2], ""))
            if a and b and a[0] == b[0] == "pos" and a[1] == b[1] and b[2] == "0" and a[1][-1] != "'":
                text = f"(BitVec.ofNat 64 ({self.w.writer.thing(a[1]).size} * {atom(a[2])}))"
                self.apart[text] = a[1:]
                return text, f"item_diff s {a[1]}Array {atom(a[2])}"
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
            return f"((BitVec.setWidth 64 (BitVec.setWidth {w} {src})) <<< ({k} : Nat))", f"field_index (x := {src}) (k := {k}) (w := {w}) (by decide) (by decide) (by decide) (by decide +kernel)"
        return None

    def seen(self, text):
        return self.said.get(text, text)

    def scaled(self, at, number, shift, low=False, always=False):
        """`element i + number <<< shift` as an element: its text and the proof, or None. With shift 0 the sum has no `<<< 0`, but for `always`.
        `low`: only the low half of the register counts."""
        a, i = at[1], at[2]
        (fn, first), size = self.item(a), self.w.writer.thing(a).size
        bare = shift == 0 and not always
        narrow = next((n for n, w in self.widths.items() if w == 32 and number == f"(BitVec.setWidth 64 {n})"), None)
        value, k, wide, before = number, shift, True, None
        if low:
            if narrow is None:
                return None
            value, wide = narrow, False
            before = f"congrArg (fun z => _ + (BitVec.setWidth 64 z) <<< ({shift} : Nat)) (narrow_wide (by decide) {atom(narrow)})"
        elif m := bare and re.fullmatch(r"\(\(BitVec\.setWidth 64 (.*)\) <<< \((\d+) : Nat\)\)", self.seen(number), re.S):
            value, k, wide, bare = m[1], int(m[2]), False, False
        elif m := bare and re.fullmatch(r"\((\S+) <<< \((\d+) : Nat\)\)", self.seen(number)):
            value, k, bare = m[1], int(m[2]), False
        elif narrow:
            value, wide = narrow, False
        if (1 << k) % size:
            return None
        if bare:                            # the rules speak of `<<< 0`
            before = "congrArg (fun z => _ + z) (BitVec.shiftLeft_zero _).symm"
        more = (1 << k) // size
        text = (f"{more} * " if more > 1 else "") + f"{atom(value)}.toNat"
        proof = f"{fn}_shift{'64' if wide else ''}{'_more' if more > 1 else ''} {first} {atom(i)} {atom(value)} {k} " + (f"{more} (by decide)" if more > 1 else "rfl")
        if before:
            proof = f"({before}).trans ({proof})"
        if i == "0":
            proof = f"({proof}).trans (congrArg {f'{a[:-1]}At' if a[-1] == "'" else f'(itemAt s {a}Array)'} (Nat.zero_add _))"
        return position(a, text if i == "0" else f"{i} + {text}"), proof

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
                return f"{pa[2]} {op} {pb[2]}", same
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
    def program_page(self, word, row):
        """The page that `adrp` at this instruction gives."""
        low, high = row.fields[:2]
        far = high << 2 | low
        return ((self.pc + 4 * word >> 12) + far - (far >> 20 << 21) << 12) % 2**64

    def __init__(self, writer, program, sites={}, callees={}, pc=None):
        self.pc = pc
        self.writer, self.program, self.rows, self.name = writer, program, program.rows, name
        self.steps = {s.word: s for b in program.blocks for s in b.steps}
        self.sites, self.callees, self.stack = sites, callees, writer.m.stack       # {instruction: name}, {name: its Writer}
        # With an assumed function nothing is known of the steps in it, so the points say `Library.Reached` in place of a run.
        self.reached = bool(writer.m.assumes)
        self.jumps = {i for i in sites if self.rows[i].tag == "jump"}
        self.framed = bool(self.stack or self.jumps)
        if not self.stack and sites.keys() - self.jumps:
            raise Gap(min(sites.keys() - self.jumps), "bl", "memory", "stack 0 calls is only for jumps at the end, not BL")
        self.cuts = sorted({p.words[0] for p in program.paths} | set(sites))
        self.result = {writer.m.returns[1]} if writer.m.returns else set()
        for p in program.paths:
            if isinstance(p, Segment) and p.stop not in self.cuts:
                raise Gap(p.stop, self.rows[p.stop].tag, "control", "a way ends here, and none begins here. A call? That is not supported yet")
        self.given = {i: self._given(i, callees[c]) for i, c in sites.items()}
        self._frames()
        self._live()
        self._kinds()

    # --- calls and the own stack
    def _given(self, i, callee):
        """The argument registers of the function that instruction i calls."""
        m = callee.m
        for t in callee.all:
            if t.struct and t.of or m.position:
                raise Gap(i, "bl", "memory", f"{callee.name} gets a struct behind another one ({t.name}), or a field that holds a position. A call with that is not supported yet")
        if m.requires:
            raise Gap(i, "bl", "memory", f"the description of {callee.name} has a condition (`requires`). A call with that is not supported yet")
        return {t.reg for t in callee.all if t.reg is not None} | {r for *_, r in m.numbers}

    def over(self, frame, word):
        """The own stack behind one instruction."""
        step, row, N = self.steps[word], self.rows[word], self.stack

        def gap(reason):
            return Gap(word, row.tag, "memory", reason)
        if not step.access or step.access[0] != 31:
            if (by := adjusts_sp(row)) is not None:
                if not 0 <= frame.sp + by <= N:
                    raise gap(f"the function uses {N - frame.sp - by} bytes of its own stack here, and the description says stack {N}")
                return changed(frame, sp=frame.sp + by)
            if 31 in step.writes:
                raise gap("this way to move the stack pointer is not supported yet")
            return changed(frame, dirty=frame.dirty | {r for r in step.writes if r >= 18})
        _, size, lanes, off, wb = step.access
        lanes = lanes if isinstance(lanes, tuple) else (lanes,)
        k, slots, dirty = frame.sp + off if off is not None else -1, dict(frame.slots), set(frame.dirty)
        if off is None or size != 8:
            raise gap("a part of a register on the function's own stack. Only whole registers are supported yet")
        if k < 0 or k + 8 * len(lanes) > N:
            raise gap(f"the function uses {N - k} bytes of its own stack here, and the description says stack {N}")
        if k % 8:
            raise gap("a place of the own stack that is not a multiple of 8. That is not supported yet")
        places = [k + 8 * j for j in range(len(lanes))]
        if row.tag.startswith("st"):
            new = (*((x, r if 18 <= r <= 30 and r not in dirty else OWN + x) for x, r in zip(places, lanes)), *(p for p in frame.slots if p[0] not in places))
        else:
            new = frame.slots
            for x, r in zip(places, lanes):
                if x not in slots:
                    raise gap("a load from the own stack of something that the function did not save there")
                dirty = dirty - {r} if slots[x] == r else dirty | {r}
        return Frame(frame.sp + (wb or 0), tuple(new), frozenset(r for r in dirty if r >= 18))

    def _frames(self):
        self.frame, todo = {0: Frame(self.stack)}, [0]
        if not self.framed:
            self.frame = {c: Frame(0) for c in self.cuts}
            return
        while todo:
            c = todo.pop()
            ends = [(c + 1, changed(self.frame[c], dirty=self.frame[c].dirty | {30} | ({18} if self.reached else set())))] if c in self.sites and c not in self.jumps else []
            for p in self.program.paths:
                if p.words[0] != c:
                    continue
                now = self.frame[c]
                for i in p.words[:p.before_ret]:
                    now = self.over(now, i)
                if isinstance(p, Segment):
                    ends.append((p.stop, now))
                elif now.sp != self.stack or now.dirty - ({18} if self.reached else set()):
                    raise Gap(p.words[-1], "ret", "memory", f"at the return {'x' + str(min(now.dirty - ({18} if self.reached else set()))) if now.dirty - ({18} if self.reached else set()) else 'the stack pointer'} is not what it was at the call")
            for stop, now in ends:
                old = self.frame.get(stop, now)
                if old.sp != now.sp:
                    raise Gap(stop, self.rows[stop].tag, "memory", "two ways come here with a different stack pointer. That is not supported yet")
                # What holds on both ways.
                both = Frame(old.sp, tuple(p for p in old.slots if p in now.slots), old.dirty | now.dirty)
                if stop not in self.frame or both != old:
                    self.frame[stop] = both
                    todo.append(stop)
        for i, c in self.sites.items():
            if i in self.jumps:
                frame = self.frame[i]
                if frame.sp != self.stack or frame.dirty:
                    what = "x" + str(min(frame.dirty)) if frame.dirty else "the stack pointer"
                    raise Gap(i, "jump", "memory", f"at the jump into {c}, {what} is not what it was at the call")
            if (need := self.stack - self.frame[i].sp + self.callees[c].m.stack) > self.stack:
                raise Gap(i, self.rows[i].tag, "memory", f"{c} needs {self.callees[c].m.stack} bytes of stack below the frame here: write stack {need} in the description")

    def moves(self, p):
        """What each instruction of a way writes and reads, last one first, with the places of the function's own values.
        Saving a register for the caller asks nothing of its value."""
        frame, out = self.frame[p.words[0]], []
        for i in p.words[:p.before_ret]:
            step = self.steps[i]
            writes, reads, before = set(step.writes), set(step.reads), frame
            if self.stack:
                frame = self.over(frame, i)
                places = [(before.sp + off, r) for off, r in on_stack(step)]
                if places and self.rows[i].tag.startswith("st"):
                    writes |= {OWN + k for k, _ in places}
                    reads = {r for k, r in places if dict(frame.slots)[k] >= OWN}
                elif places:
                    reads |= {x for k, _ in places if (x := dict(before.slots)[k]) >= OWN}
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
                behind = self.live[i + 1] - ({m.returns[1]} if m.returns else set())
                if lost := {r for r in behind if r < 19 or r == 30}:
                    raise Gap(i + 1, self.rows[i + 1].tag, "input", f"behind the call the function reads x{min(lost)}, which {c} may change" +
                              ("" if m.returns else ". The description of " + c + " says that it returns nothing"))
                new[i] = frozenset(behind | self.given[i])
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
        self.owns = sorted({r for f in self.frame.values() for _, r in f.slots if r >= OWN})
        if self.owns and self.reached:
            i = next(i for i, f in sorted(self.frame.items()) if any(r >= OWN for _, r in f.slots))
            raise Gap(i, self.rows[i].tag, "memory", f"the function keeps a value of its own on the stack here, and {sorted(set(self.sites.values()))[0]} is only assumed. Both together are not supported yet")

    def _kinds(self):
        """What the registers hold at each cut: the address of a struct, a position in an array, or a number."""
        m, first = self.writer.m, {}
        for t in self.writer.all:
            if t.reg is not None:
                first[t.reg] = ("base", t.name, 0) if t.struct else ("start", t.name)
        for _, _, r in m.numbers:
            first.setdefault(r, RAW)
        if unknown := self.live[0] - first.keys():
            raise Gap(0, self.rows[0].tag, "input", f"the function reads x{min(unknown)}, but the memory line has no argument there")
        self.kinds = {0: {r: first[r] for r in self.live[0]}}
        while True:
            before = {c: dict(k) for c, k in self.kinds.items()}
            for i, c in self.sites.items():
                if i not in self.jumps and i in self.kinds:
                    self.kinds[i + 1] = {r: self.kinds[i][r] if r >= 19 else RAW for r in self.live[i + 1]}
            for i, p in enumerate(self.program.paths):
                if p.words[0] in self.kinds and isinstance(p, Segment):
                    done, way, _ = self._reduce(i)
                    values = done.values | way.spilled
                    here = self.kinds.setdefault(p.stop, {})
                    for r in self.live[p.stop]:
                        at = pointer(values.get(r, ""))
                        kind = (RAW if at is None else at if at[0] == "base" else ("start", at[1]) if at[2] == "0" else ("pos", at[1]))
                        old = here.get(r, kind)
                        if old != kind:
                            kind = ("pos", old[1]) if {old[0], kind[0]} <= {"start", "pos"} and old[1] == kind[1] else RAW
                        here[r] = kind
            if self.kinds == before:
                return

    def text(self, cut, r):
        kind = self.kinds[cut][r]
        return {"base": lambda: f"({kind[1]}Block.base s{f' + {kind[2]}#64' if kind[2] else ''})", "start": lambda: position(kind[1], "0"),
                "pos": lambda: position(kind[1], self.var(r)), "raw": lambda: self.var(r)}[kind[0]]()

    def variables(self, cut):
        return [(r, "Nat" if self.kinds[cut][r][0] == "pos" else "BitVec 64") for r in sorted(self.live[cut]) if self.kinds[cut][r][0] in ("pos", "raw")]

    def at(self, cut, result, memory, values):
        parts = []
        for r, kind in self.variables(cut):
            text = values[r]
            parts.append(atom(pointer(text)[2]) if kind == "Nat" else atom(text))
        return " ".join([f"From{cut} plan E s m0 {result} {atom(memory) if memory[0] != '{' else memory}", *parts])

    def definition(self, cut):
        names = "".join(f" ({self.var(r)} : {kind})" for r, kind in self.variables(cut))
        known = "".join(f" → t.g[{r}] = {self.text(cut, r)}" for r in self.reg(cut))
        frame = ""
        if self.framed:
            f = self.frame[cut]
            frame = f"(∃ k, Run E k s u) → "
            place = f"t.sp = below s {self.stack} + BitVec.ofNat 64 {f.sp} → KeptBut {sorted(f.dirty)} s t.g → Saves s {self.stack} [{', '.join(f'({k}, {self.text(cut, r) if r >= OWN else f"s.regs.gpr[{r}]"})' for k, r in f.slots)}] t.V"
        else:
            place = "t.sp = s.regs.SP_EL0 → Kept 18 s t.g"
        if self.reached:
            frame = ""
        said = [f"x{r} is the address of element x{r} of `{self.kinds[cut][r][1]}`" for r, k in self.variables(cut) if k == "Nat" and r < OWN]
        said += [f"x{r} is the address of `{self.kinds[cut][r][1]}`{f' plus {self.kinds[cut][r][2]} bytes' if self.kinds[cut][r][0] == 'base' and self.kinds[cut][r][2] else ''}" for r in self.reg(cut) if self.kinds[cut][r][0] in ("base", "start")]
        said = [x.replace("'`", "`") for x in said]
        return f"""/-- A call that stands at instruction {cut} with the memory `m` and these registers ends as `r` says.{' Register ' + '; '.join(said) + '.' if said else ''}{self.kept_values(cut)} -/
def From{cut} (plan : AccessPlan) (E : Env) (s : State) (m0 : Mem) (r : {self.writer.answer_type}) (m : Mem){names} : Prop :=
  ∀ {'(t : StateSnap), Library.Reached plan E (InAreas (touched s m0)) library s (site image ' + str(cut) + ') t' if self.reached else
     '(u : State) (t : StateSnap), ' + frame + 'At E (site image ' + str(cut) + ') u → atSnap s t u'} → {place} → Here s m0 m t.V{known} →
    Ended plan E s m0 r{'' if self.reached else ' u'}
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
            return [*when, f"have guard{word} : {test} = {str(taken).lower()} := by",
                    f"  have operand : {g}[{reg}] = {values[reg]} := {read(reg)}",
                    f"  exact ({proof}).trans ({chosen})"]

        entry = Entry({r: self.text(cut, r) for r in regs}, {r: f"h{r}" for r in regs} | ({31: "sp"} if self.framed else {}), "t", "t.g", None, True)
        return reduce(self.program, index, words, entry, way, decisions=decision, plain=way.plain), way, entry

    def way(self, index):
        path = self.program.paths[index]
        words, cut = path.words[:path.before_ret], path.words[0]
        done, way, entry = self._reduce(index)
        regs, n, w = self.reg(cut), len(words), self.writer
        texts = {}
        for name, _, shown in done.model:
            texts[name] = replace(shown, texts)
            if len(texts[name]) > LONGEST:
                raise Gap(cut, self.rows[cut].tag, "model", "one of the values that the code computes here is too long to write out")

        def full(text):
            return replace(text, texts)

        args = way.loaded(n)
        out = f"(path{index}.out img t{args})"
        given = " ".join("rfl" if x.startswith("flags") else way.data.get(x, x) for x in self.program.arguments(path))
        memory = way.memory()
        done.proof.extend(way.bring(n, lambda k: f"(path{index}.after{words[k - 1]} img t{way.loaded(k)})" if k else "t"))
        open_ = f"dsimp only [{', '.join([f'path{index}.out', *(f'path{index}.after{x}' for x in reversed(words))])}]"
        lines, sp = way.pointer_to_stack(n, lambda k: f"(path{index}.after{words[k - 1]} img t{way.loaded(k)})" if k else "t") if self.framed else ([], None)
        done.proof.extend(lines)
        then = self.frame[path.stop] if isinstance(path, Segment) else way.frame
        proof = [*done.proof, *(self.kept(way, done, entry, out, n, then) if self.framed else [f"have kept' : Kept 18 s {out}.g := fun j hj hi =>",
                 f"  (by simp (disch := omega) only [{rewrites(n)}] : {done.g}[j] = t.g[j]).trans (kept j hj hi)"]),
                 (f"have here' := here.own (path{index}.body (img := img) c.l c.good c.det s (InAreas (touched s m0)) t {given})" if self.reached else
                  f"obtain ⟨u', run1, here', snap', log⟩ := path{index}.body (img := img) c.l c.good c.det s (InAreas (touched s m0)) t {given} u here snap"),
                 (f"have sp' : {out}.sp = below s {self.stack} + BitVec.ofNat 64 {way.frame.sp} := {sp}" if self.framed else
                  f"have sp' : {out}.sp = s.regs.SP_EL0 := by {open_}; exact sp"),
                 *([f"have slots' : Saves s {self.stack} {way.slot_list(then)} {out}.V := {self.pick(way.slots, way.frame, then) if self.stack else 'Saves.none _ _ _'}",
                    *([] if self.reached else ["have reach' : ∃ k, Run E k s u' := reach.elim fun _ r => ⟨_, r.append run1⟩"])] if self.framed else []),
                 f"have now' : Here s m0 {memory} {out}.V := {way.now}"]
        hide = f"generalize {out} = last at {'here' if self.reached else 'snap'}' sp' now' kept' {'slots\' ' if self.framed else ''}"

        def answer(reg):
            return f"(show {done.g}[{reg}] = {done.values[reg]} from {done.read(reg, entry.rules, n)})"

        after = {r: replace(x, texts, True) for r, x in (done.values | way.spilled).items()}
        if isinstance(path, Segment):
            left, values = self.reg(path.stop), {}
            for r in sorted(self.live[path.stop]):
                if r not in after:
                    raise Gap(words[-1], self.rows[words[-1]].tag, "model", f"the tool does not know the value of x{r} at the end of this way")
                values[r] = after[r]
            way.binders.append(f"(next : {self.at(path.stop, 'r', full(memory), values)})")
            proof += [f"have left{r} : {out}.g[{r}] = {done.values[r]} := {answer(r)}" for r in left]
            proof.append(hide + " ".join(f"left{r}" for r in left))
            if self.reached:
                proof.append(f"exact next last {self.pass_on(True)} " + " ".join(f"left{r}" for r in left))
            else:
                next_ = f"next u' last {self.pass_on(True)} " + " ".join(f"left{r}" for r in left)
                proof += self.continue_at(next_, "w", "log", "rest")
            tells = f"on to instruction {path.stop}"
        else:
            shown = None
            if w.m.returns:
                bits, r = w.m.returns
                if r not in done.values:
                    raise Gap(path.words[-1], "ret", "model", f"the tool does not know the value of x{r} at the return")
                text = done.values[r]
                shown, why = way.spoken(path.words[-1], text) if bits == 64 else way.low(text, bits)
                proof.append(f"have value : reg {bits} {out}.g {r} = {shown} := " + ((f"({answer(r)}).trans ({why})" if why else answer(r)) if bits == 64 else
                             f"(reg_low _ {r} (by decide) (by decide)).trans ((congrArg (BitVec.extractLsb' 0 {bits}) {answer(r)}).trans ({why}))"))
            gives = {"all": memory, "none": None}.get(w.kind, "{ " + ", ".join(
                f"{t.name} := " + (way.cur[t.name] if not t.struct else self.struct_now(way, t)) for t in w.all if t.writes) + " }")
            same = []
            if w.kind == "some":
                same = [way.bind(f"same_{t.name}", f"m.{t.name} = m0.{t.name}", " := by rfl") for t in w.all if not t.writes]
            if w.kind == "none":
                same = [way.bind("same", "m = m0", " := by rfl")]
            whole = f"({full(shown)}, {full(gives)})" if shown and gives else full(shown or gives)
            way.binders.append(f"(result : r = {whole})")
            proof.append(hide + ("value" if shown else ""))
            proof.append("subst result")
            fix = {"all": "now'", "none": "(same ▸ now')", "some": f"(by simp only [After.on, {', '.join('← ' + x for x in same)}]; exact now')"}[w.kind]
            if self.reached:
                proof.append(f"exact ⟨{path.words[-1]}, last, here', by decide +kernel, sp'.trans (FrameSlots.top _ _).symm, fun j hj lo ne => kept' j hj lo (by simpa using ne), {'value, ' if shown else ''}{fix}⟩")
            else:
                end = (f"_, u', last, run1, .inl ⟨{path.words[-1]}, here', by decide +kernel⟩" if self.jumps else
                       f"{path.words[-1]}, _, u', last, run1, here', by decide +kernel")
                proof.append(f"exact ⟨{end}, snap', log, {"sp'.trans (FrameSlots.top _ _).symm, fun j hj lo => kept' j hj lo (fun h => nomatch h)" if self.framed else "sp', kept'"}, {'value, ' if shown else ''}{fix}⟩")
            tells = "to the return"
        names = "".join(f" {{{self.var(r)} : {kind}}}" for r, kind in self.variables(cut))
        # What Lean finds itself stands last, so that an author gives the others in order.
        body = "".join(f"\n    {full(b)}" for b in sorted(way.binders, key=lambda b: b.endswith(":= by rfl)")))
        head = (f"theorem way{index} (c : Ctx plan E s m0) {{r : {w.answer_type}}} {{m : Mem}}{names}{body} :\n    "
                + self.at(cut, "r", "m", {r: self.text(cut, r) for r in self.live[cut]}))
        return f"""/-- From instruction {cut} {tells}, through {n} instructions. -/
{head} := by
  intro {'t here sp kept slots now' if self.reached else 'u t reach here snap sp kept slots now' if self.framed else 'u t here snap sp kept now'} {' '.join(f'h{r}' for r in regs)}
{indent(chr(10).join(proof), '  ')}
"""

    def continue_at(self, next_, state, log, rest):
        """Prepend a segment or BL to the run ending at either kind of exit."""
        index, end = ("", "stop") if self.jumps else ("i, ", "at2, ret")
        return [f"obtain ⟨{index}k, {state}, o, run2, {end}, snap2, log2, {rest}⟩ := {next_}",
                f"exact ⟨{index}_, {state}, o, run1.append run2, {end}, snap2, {log}.append log2, {rest}⟩"]

    def pass_on(self, primed):
        names = ["here", "sp", "kept", "slots", "now"] if self.reached else ["reach", "here", "snap", "sp", "kept", "slots", "now"] if self.framed else ["here", "snap", "sp", "kept", "now"]
        return " ".join(n + "'" * primed for n in names)

    def kept(self, way, done, entry, out, n, then):
        """The registers from 18 on behind this way: those that it has loaded again are as at the call."""
        before, after = self.frame[way.path.words[0]].dirty, then.dirty
        touched = {r for i in way.path.words[:n] for r in self.steps[i].writes if 18 <= r < 31}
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
    def call(self, i):
        jump = i in self.jumps
        w, frame = self.writer, self.frame[i]
        callee = self.callees[self.sites[i]]
        C, cm, N = f"OpenDoor.{callee.name}", callee.m, self.stack
        assumed, model = callee.name in w.m.assumes, f"{f'OpenDoor.{callee.name}'}.model" if callee.name in w.m.assumes else "f"
        regs, kinds = self.reg(i), self.kinds[i]

        def gap(reason):
            return Gap(i, self.rows[i].tag, "memory", reason)
        binders, owners, cells, hands, inner = [], [], [], [], []
        pairs = {}
        for t in cm.structs:
            kind = kinds[t.reg]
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
            pairs[mine.name] = t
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
            owners.append(k - 1)
            use = ".inr rfl" if mine.writes else ".inl rfl"
            may = "(fun _ => by decide)" if mine.writes else "(fun h => absurd rfl h)"
            tail = f"({use}) rfl {may} (by decide) (by decide) (by decide) h{t.reg}"
            if both:
                hands.append(f"⟨_, rfl, Hand.maybe enter (fun z e => (Option.map_eq_some_iff.mp e).elim fun _ q => "
                             f"({mine.name}_there now q.1).elim fun y0 h => ⟨_, c.call.{mine.name}_given y0 h⟩) "
                             f"(fun e => ({mine.name}_is c.call now).mpr (Option.map_eq_none_iff.mp e)) (now.holds _ (List.mem_of_getElem? (i := {k}) rfl)) {tail}⟩")
            else:
                slot = f"{mine.name}_slot (m0 := m0) (s := s) there_{mine.name}" if there else "rfl"
                given = f"(c.call.{mine.name}_given _ ({mine.name}_there now there_{mine.name}).choose_spec)" if mine.null else f"c.call.{mine.name}_given"
                hands.append(f"⟨_, {slot}, Hand.{'some' if t.null else 'block'} enter {given} (now.holds _ (List.mem_of_getElem? (i := {k}) {f'({slot})' if there else 'rfl'})) {tail}⟩")
        rows = self.rows_given(i, callee, pairs, gap)
        for a, _, premises, _ in rows:
            binders += premises
            inner.append(f"{a[1].name} := m.{a[0].name}")
        numbers = [self.text(i, r) if b == 64 else f"(BitVec.setWidth {b} {self.text(i, r)})" for _, b, r in cm.numbers]
        given = f"({{ {', '.join(inner)} }} : {C}.Mem)"
        gives = f"({model} {given}{''.join(' ' + atom(x) for x in numbers)})"
        written = f"{gives}.2" if cm.returns and callee.kind != "none" else gives
        # The memory and the registers behind the call.
        new, proofs, areas = [], [], []
        for mine in w.all:
            k, t = w.at[mine.name], pairs.get(mine.name)
            if row := next((x for x in rows if x[0][0] is mine and x[0][1].writes), None):
                new.append(f"{mine.name} := {written}.{row[0][1].name}")
                proofs.append(f"written_rows c.call.{mine.name}_given (now.holds _ (List.mem_of_getElem? (i := {k}) rfl)) start_{mine.name} eq rows{'.2' * rows.index(row)}.1")
                continue
            if t is None or not t.writes:
                proofs.append(f"rest.same {k - 1} _ rfl rfl{' rfl' if rows or jump else ''}")
                continue
            j = cm.structs.index(t)

            def back(x, a=mine, b=t):
                return "{ " + ", ".join(f"{name(f)} := {x}.{name(g)}" for (f, *_), (g, *_) in zip(a.struct.fields, b.struct.fields)) + " }"
            what = f"{written}.{t.name}"
            low = f"c.call.{mine.name}_given"
            if mine.null and t.null:
                new.append(f"{mine.name} := {what}.map fun y => {back('y')}")
                areas.append((mine, j, t))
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
        have = [f"have holds_{x.name} := {p}" for x, p in zip(w.all, proofs)]
        # The result.
        if jump:
            finish = self.jump_result(callee, gives, memory, new, binders, gap)
        else:
            values, extra, result = {r: self.text(i, r) if self.kinds[i][r] != RAW else self.var(r) for r in self.live[i + 1] if r >= 19}, "", None
            for r in values:
                if self.kinds[i][r][0] == "pos":
                    values[r] = position(self.kinds[i][r][1], self.var(r))
            if cm.returns and cm.returns[1] in self.live[i + 1]:
                bits, result = cm.returns
                whole = f"{gives}.1" if callee.kind != "none" else gives
                values[result] = whole if bits == 64 else f"a{result}"
                extra = "" if bits == 64 else f"∀ a{result} : BitVec 64, BitVec.setWidth {bits} a{result} = {whole} → "
            binders.append(f"(next : {extra}{self.at(i + 1, 'r', memory, values)})")
        names = "".join(f" {{{self.var(r)} : {kind}}}" for r, kind in self.variables(i))
        gave = f"({', '.join([*cells, '()'])})"
        rule, more, unit, known = "Now.call", "", "()", []
        hand = f"fun v enter => ⟨{', '.join([*hands, 'rfl'])}⟩"
        if rows:
            rule, more, unit = "Now.callRows", " ys", "ys"
            target = "E.ret" if jump else f"Layout.pc code.pc listing {i} + 4#64"
            env = f"(fs := [{C}.code]) (next := {target})"
            hands = [re.sub(r"Hand\.(block|some|maybe) enter", rf"Hand.\1 (inside := by decide) (use := .{'update' if t.writes else 'read'}) {env} enter", h) for t, h in zip(cm.structs, hands)]
            for t, h in zip(cm.structs, hands):
                slot, proof = h[1:-1].split(", ", 2)[1:]
                known.append(f"have to_{t.name} := {proof}")
            known += [x for _, lines, _, _ in rows for x in lines]
            owners_, hand = [w.at[a[0].name] - 1 for a, *_ in rows], [x for *_, x in rows]
            structs = [f"⟨_, {h[1:-1].split(', ', 2)[1]}, to_{t.name}⟩" for t, h in zip(cm.structs, hands)]
            hand = "fun v enter => by\n" + "\n".join(f"      {x}" for x in known) + \
                   f"\n      exact ⟨{'⟨' + ', '.join([*structs, 'rfl']) + '⟩' if structs else 'rfl'}, ⟨{', '.join([*hand, 'rfl'])}⟩⟩"
        if jump:
            if not rows:
                owners_ = []
                structs = "⟨" + ", ".join([*hands, "rfl"]) + "⟩" if hands else "rfl"
                hand = f"fun v enter => ⟨{structs}, rfl⟩"
            room = "(fun _ => c.call.room)" if N else "(fun h => absurd rfl h)"
            lines = [f"let give : Ins {C}.blocks := {gave}",
                     *([f"let ys : Rows {C}.arrays := ({', '.join([*('m.' + a[0].name for a, *_ in rows), '()'])})"] if rows else []),
                     "have top : t.sp = s.regs.SP_EL0 := sp.trans (FrameSlots.top _ _).symm",
                     "have link : t.g[30] = E.ret := (kept 30 (by decide) (by decide) (fun h => nomatch h)).trans c.lr",
                     "obtain ⟨v, d, w, n, enter, run1, log1, stop, snap1, left, rest⟩ :=",
                     f"  Now.jumpRows (i := {i}) (f := {C}.code) (most := {cm.stack}) (base := code.pc) (t := listing) now {room} c.l c.good c.det {self.loaded(callee.name)} (by decide)",
                     f"    (by decide +kernel) callee (by decide) here reach snap top link c.low (by decide) give {unit}",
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
        else:
            lines = [f"let give : Ins {C}.blocks := {gave}",
                     *([f"let ys : Rows {C}.arrays := ({', '.join([*('m.' + a[0].name for a, *_ in rows), '()'])})"] if rows else []),
                     "obtain ⟨v, d, w, n, enter, run1, log1, here1, snap1, left, rest⟩ :=",
                     f"  {rule} (i := {i}) (f := {C}.code) (K := {frame.sp}) (most := {cm.stack}) (base := code.pc) (t := listing) now c.call.room slots c.l c.good c.det {'' if assumed else self.loaded(callee.name)} (by decide)",
                     "    (by decide +kernel) (by decide +kernel) callee (by decide) here reach snap sp rfl (by decide) give" + more,
                     "    (fun v enter => ⟨(fun _ h => nomatch h), trivial, Nat.le_refl _, rfl⟩)",
                     f"    [{', '.join(map(str, owners))}]{f' {owners_}' if rows else ''} (by decide) ({hand})",
                     f"rw [show Layout.pc code.pc listing {i} + 4#64 = site image {i + 1} from by decide +kernel] at here1", *known]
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
        both = [x for x in w.all if x.name in nulls]
        total = f"objects s m0 {atom(memory) if memory[0] != '{' else memory}"
        lines.append(f"have now1 : Here s m0 {memory} w.V := rest.whole ({total}).tail (by " +
                     (f"simp only [objects, List.tail, List.map, {', '.join(f'holds_{x.name}.2' for x in both)}]" if both else "rfl") + ") fun o ho => by")
        lines.append(f"  simp only [objects, List.tail, List.mem_cons] at ho")
        lines.append(f"  rcases ho with {'rfl | ' * len(w.all)}ho")
        lines += [f"  · exact holds_{x.name}{'.1' if x in both else ''}" for x in w.all] + ["  · exact nomatch ho"]
        if jump:
            lines += finish
            binders.sort(key=lambda b: b.endswith(":= by rfl)"))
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
                lines.append(f"exact {first} w there (left.sp.trans sp) kept1 {self.pick('rest.slots', frame, self.frame[i + 1])} now1 {' '.join(ends)}")
            else:
              lines += self.continue_at(f"{first} d w rest.reach here1 snap1 (left.sp.trans sp) kept1 {self.pick('rest.slots', frame, self.frame[i + 1])} now1 {' '.join(ends)}", "w2", "log1", "tail")
        body = "".join(f"\n    {b}" for b in binders)
        by = f"{{f : {self.model_of(callee)}}} (callee : {C}.Claim f)"
        return f"""/-- The {'jump into' if jump else 'call of'} `{callee.name}` at instruction {i}, by {f'WHAT IS ASSUMED of it, `{callee.name}_`' if assumed else 'its theorem `callee`'}. -/
theorem {'jump' if jump else 'call'}{i} (c : Ctx plan E s m0) {{r : {w.answer_type}}} {{m : Mem}}{names}{'' if assumed else ' ' + by}{body} :
    {self.at(i, 'r', 'm', {r: self.text(i, r) for r in self.live[i]})} := by
  intro {'t here' if assumed else 'u t reach here snap'} sp kept slots now {' '.join(f'h{r}' for r in regs)}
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
        """The arrays that the callee gets, each one a whole array of this function: ((mine, its), what is known at its start, the premises that the
        author sees, the proof that it is handed on)."""
        w, out = self.writer, []
        owner = {t.name: w.thing(n) for n, t in pairs.items()}
        for t in callee.m.arrays:
            premises, known = [], []

            def field(place, own=owner):
                """The field of my struct that is the field `place` of a struct of the callee, and what stands there at its start."""
                mine, its = own[place[0]], callee.thing(place[0])
                if its.null:
                    raise gap(f"{callee.name} gets the array {t.name} by a struct that may be NULL. That is not supported yet")
                j = callee.index(*place)
                part = f"(to_{its.name}.given.holds (.in{'r' if its.writes else 'l'} rfl)){'.2' * j}.1 0 (by decide)"
                return mine, mine.struct.fields[j][0], f"to_{its.name}.given", part
            if t.of:
                mine, f, start, part = field(t.of)
                a = next((x for x in w.all if x.of == (mine.name, f) and not x.struct), None)
                if a is None:
                    raise gap(f"{callee.name} gets the array {t.name} by {t.of[0]}.{t.of[1]}. The memory line names no array behind {mine.name}.{f}")
                if mine.null:
                    raise gap(f"{callee.name} gets the array {t.name} by {mine.name}, which may be NULL here. That is not supported yet")
                old = f"{mine.name}.{name(f)}"
                premises.append(f"(ptr_{a.name} : m.{old} = m0.{old} := by rfl)")
                start = f"(({start}.pointer ({part})).trans (ptr_{a.name}.trans c.call.{a.name}_at)).trans (itemAt_zero s {a.name}Array).symm"
            else:
                kind = self.kinds[i][t.reg]
                if kind[0] != "start":
                    raise gap(f"{callee.name} gets the array {t.name} in x{t.reg}. Only an array that begins at the address there is supported, not a part of one")
                a = w.thing(kind[1])
                start = f"(handed_at enter (by decide) (by decide) h{t.reg}).trans (itemAt_zero s {a.name}Array).symm"
            if any(x[0][0] is a for x in out):
                raise gap(f"{callee.name} gets {a.name} twice. That is not supported yet")
            if a.size != t.size:
                raise gap(f"{callee.name} takes {t.name} as elements of {t.size} bytes, and {a.name} has elements of {a.size} here. That is not supported yet")
            if t.writes and not a.writes:
                raise gap(f"{callee.name} writes its {t.name}, which is {a.name} here. Then this function writes it, too: rwArray")
            count = f"(len_{a.name} : %s = m.{a.name}.length)"
            if len(t.length) == 1:
                premises.append(f"(len_{a.name} : m.{a.name}.length = {t.length[0]})")
                count = f"len_{a.name}"
            elif t.length[0] == "x":
                bits = next(b for _, b, r in callee.m.numbers if r == t.length[1])
                if bits != 64:
                    raise gap(f"the length of {t.name}, which {callee.name} gets, is a number of {bits} bits. Only 64 bits are supported yet")
                premises.append(count % f"({self.text(i, t.length[1])}).toNat")
                count = f"(congrArg BitVec.toNat (handed_at enter (by decide) (by decide) h{t.length[1]})).trans len_{a.name}"
            else:
                if t.length[0] != 1:
                    raise gap(f"the length of {t.name}, which {callee.name} gets, is {t.length[0]} times a field. That is not supported yet")
                mine, f, given, part = field(t.length[1:])
                if mine.null:
                    raise gap(f"the length of {t.name}, which {callee.name} gets, stands in {mine.name}, which may be NULL here. That is not supported yet")
                old = f"{mine.name}.{name(f)}"
                if a.length == (1, mine.name, f):
                    premises.append(f"(len_{a.name} : m.{old} = m0.{old} := by rfl)")
                    count = f"(show m.{old}.toNat = m.{a.name}.length from (congrArg BitVec.toNat len_{a.name}).trans (c.call.{a.name}_count.symm.trans ({a.name}_length now).symm))"
                else:
                    premises.append(count % f"m.{old}.toNat")
                    count = f"len_{a.name}"
                count = f"count_stored {given} ({part}) {count}"
            known += [f"have start_{a.name} := {start}"]
            use, may = (".inr rfl", "(fun _ => by decide)") if a.writes else (".inl rfl", "(fun h => absurd rfl h)")
            k = w.at[a.name]
            out.append(((a, t), known, premises, f"⟨_, rfl, HandRows.whole enter c.call.{a.name}_given (now.holds _ (List.mem_of_getElem? (i := {k}) rfl)) ({use}) {may} start_{a.name} ({count})⟩"))
        return out

    def loaded(self, callee):
        k, n = self.writer.m.calls.index(callee), len(self.writer.m.calls)
        # `Loaded [f]` is the bare fact about f. Lean doesn't find the rest of the list, [], from that alone, so the type is written out.
        return "c.callees" if n == 1 else (f"(show CertiFFI.Card.Entry.CallSafety.Claim.Loaded plan E [OpenDoor.{callee}.code] "
                                           f"from c.callees{'.2' * k}{'.1' if k < n - 1 else ''})")

    def model_of(self, callee):
        """The type of its model, with full names."""
        return re.sub(r"\b(Mem|After)\b", rf"OpenDoor.{callee.name}.\1", callee.model)

    def struct_now(self, way, t):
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
        known = " ".join(f"({k[1]}_at s)" if (k := self.kinds[0][r])[0] == "start" else "rfl" for r in sorted(self.live[0]))
        rw = "rw [" + ", ".join(f"arg_64 s {r} (by decide)" + (f", {things[r].name}_at s" if r in address else "") if b == 64 else f"arg_low s {r} (by decide) (by decide)" for _, b, r in m.numbers) + "]\n  " if m.numbers else ""
        callees = f"\n  callees : CertiFFI.Card.Entry.CallSafety.Claim.Loaded plan E [{', '.join(f'OpenDoor.{c}.code' for c in m.calls)}]" if m.calls else ""
        begin = "(startSnap s) (FrameSlots.top _ _) (fun _ _ _ _ => rfl) (Saves.none _ _ _)" if self.framed else "(startSnap s) rfl (fun _ _ _ => rfl)"
        if self.reached:
            callees = "".join(f"\n  {c}_holds : {c}_.Holds 0 E s" for c in m.assumes)
        if self.jumps:
            callees += "\n  low : E.ret.toNat < 2^55\n  lr : s.regs.gpr[30] = E.ret"
        self.entry = rw, f"{'⟨0, .refl _ _⟩ ' if self.framed else ''}start {begin} call.start {known}"
        ended = f"""/-- From `u` on there is a run to a return with the result and the memory `r`. -/
def Ended (plan : AccessPlan) (E : Env) (s : State) (m0 : Mem) (r : {w.answer_type}) (u : State) : Prop :=
  ∃ ({'k' if self.jumps else 'i k'} : Nat) (w : State) (out : StateSnap), Run E k u w ∧ {w.endpoint('w')} ∧ atSnap s out w ∧
    Recorded plan E (InAreas (touched s m0)) k u w ∧ out.sp = s.regs.SP_EL0 ∧ Kept 18 s out.g ∧ {value}Here s m0 {on} out.V
"""
        last = (f"""  refine claim fun {{plan E s m0}} l good det start assume call => ?_
  {rw}exact h ⟨l, good, det, call{''.join(', assume _ (by simp)' for _ in m.assumes)}⟩{args} _ (Library.Reached.start start (startSnap s)) (FrameSlots.top _ _) (fun _ _ _ _ => rfl) (Saves.none _ _ _) call.start {known}
""" if self.reached else f"""  refine claim fun {{plan E s m0}} l good det start {'callees ' if m.calls else ''}{'low lr ' if self.jumps else ''}call => ?_
  show Ended plan E s m0 ({w.callm}) s
  {rw}exact h ⟨l, good, det, call{', callees' if m.calls else ''}{', low, lr' if self.jumps else ''}⟩{args} s (initial s) {'⟨0, .refl _ _⟩ ' if self.framed else ''}start {begin} call.start {known}
""")
        return f"""/-! ## 6. The ways through the function, in values

Prove `From0` for the model, and use `prove`. A way goes backwards: `apply way3 c` leaves what is in front of it. For a loop prove its
`FromN` for every round, by induction. -/
/-- The call, its code and its memory. Hand it on. -/
structure Ctx (plan : AccessPlan) (E : Env) (s : State) (m0 : Mem) : Prop where
  l : Layout.Placed plan E code.pc listing code.width
  good : E.Safe
  det : CodeDet E.code
  call : Call E s m0{callees}
{'' if self.reached else ended}open Steps.{w.name}
open CertiFFI.Card.Entry.CallSafety.Claim.Memory.WriteGen IsaWitness.Forms.Impl IsaWitness.Forms.Impl.Forms
set_option linter.unusedSimpArgs false
set_option maxRecDepth 16000
set_option maxHeartbeats {max(1000000, 250000 * max((len(p.words) for p in self.program.paths), default=0))}
abbrev img := image
variable {{plan : AccessPlan}}
{chr(10).join(self.definition(c) for c in self.cuts)}
{chr(10).join([bounded(grouped(self.way(i))) for i in range(len(self.program.paths))] + [self.call(i) for i in sorted(self.sites)])}
/-- The claim follows from `From0` for the model. -/
theorem prove {{model : {w.model}}} (h : ∀ {{plan : AccessPlan}} {{E : Env}} {{s : State}} {{m0 : Mem}} (_ : Ctx plan E s m0){binders}, {start}) : Claim model := by
{last}""" + self.prove_at(start, args, address)

    def prove_at(self, start, args, address):
        """For an array whose length stands in a register: `prove` says nothing about the register, so the author could not use that it is the length."""
        w = self.writer
        counted = [t for t in w.m.arrays if not self.reached and t.length[0] == "x" and t.length[1] not in address and next((b for _, b, r in w.m.numbers if r == t.length[1]), 0) == 64]
        if not counted:
            return ""
        lemmas = "".join(f"""/-- The length of `{t.name}` stands in x{t.length[1]}. -/
theorem Ctx.{t.name}_count (c : Ctx plan E s m0) : m0.{t.name}.length = s.regs.gpr[{t.length[1]}].toNat :=
  c.call.{t.name}_count.trans (congrArg BitVec.toNat (arg_64 s {t.length[1]} (by decide)))
""" for t in counted)
        here = re.sub(r"\bx(\d+)\b", r"s.regs.gpr[\1]", start)
        return f"""{lemmas}/-- As `prove`, with the registers themselves in place of names for them. Use it with {' and '.join(f'`c.{t.name}_count`' for t in counted)}. -/
theorem prove_at {{model : {w.model}}} (h : ∀ {{plan : AccessPlan}} {{E : Env}} {{s : State}} {{m0 : Mem}} (_ : Ctx plan E s m0), {here}) : Claim model := by
  refine claim fun {{plan E s m0}} l good det start {'callees ' if w.m.calls else ''}{'low lr ' if self.jumps else ''}call => ?_
  show Ended plan E s m0 ({w.callm}) s
  {self.entry[0]}exact h ⟨l, good, det, call{', callees' if w.m.calls else ''}{', low, lr' if self.jumps else ''}⟩ s (initial s) {self.entry[1]}
"""


def assumed_calls(elf, function, out, assumes):
    """{instruction: name} and {name: (address, addresses of the calls, its Writer)} for the functions that are only assumed."""
    from tools.open_door import memory
    from walk_gen.safety import linked
    _, _, left = paths.reached(elf, function, [], list(assumes))
    if other := next(((n, a) for n, a in left.values() if n not in assumes), None):
        raise SystemExit(f"ERROR: {function} calls {other[0]} at {other[1]:#x}: name it in the description, behind `calls` if it has a proof, else behind `assumes`")
    sites = {i: n for (_, i), (n, _) in left.items()}
    fn = linked.load_image(elf, [function], frozenset(a for _, a in left.values()))[function]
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


def maker(elf, function, cuts, out=None, calls=(), assumes=()):
    """For memory.py: section 6 of the file, from its writer. `calls`: the functions that the description names. Their own descriptions stand in
    the heads of their Memory.lean in the folder `out`."""
    from tools.open_door import memory
    from walk_gen.safety import linked
    if calls and assumes:
        raise SystemExit("ERROR: `calls` and `assumes` in one function are not supported together yet")
    if assumes:
        fn, sites, whole = assumed_calls(elf, function, out, assumes)
        program = paths.program(fn.rows, sorted({0, *cuts, *sites, *(i + 1 for i in sites)}), frozenset(sites))
        def assumed(writer):
            return Ways(writer, program, sites, {c: x[2] for c, x in whole.items()}).emit()
        assumed.assumes = whole
        return assumed
    if not calls:
        try:
            fn = linked.load_image(elf, [function], frozenset())[function]
        except Gap as e:
            raise SystemExit(f"ERROR: {e}\nIf {function} calls a function of this program that has a proof of its own: write `stack N calls NAME` behind `returns`")
        program = paths.program(fn.rows, sorted({0, *cuts}))
        return lambda writer: Ways(writer, program, pc=fn.pc).emit()
    order, sites, _ = paths.reached(elf, function, list(calls))
    callees = {}
    for c in calls:
        file = out / "OpenDoor" / c / "Memory.lean"
        if not file.is_file():
            raise SystemExit(f"ERROR: calls {c}: write its Memory.lean first, with the same command: {file}")
        source = file.read_text(encoding="utf-8")[len(memory.BEGIN):].split(memory.END)[0]
        callees[c] = memory.Writer(c, memory.read(source), source, memory.RULES)
        callees[c].text()
        if callees[c].m.calls:
            raise SystemExit(f"ERROR: calls {c}: it calls other functions itself. That is not supported yet")
    fn = linked.load_image(elf, [*order, function], frozenset())[function]
    jumps = {i for i in sites if fn.rows[i].tag == "jump"}
    successors = {i + 1 for i in sites if i not in jumps}
    program = paths.program(fn.rows, sorted({0, *cuts, *sites, *successors}), frozenset(sites))
    def ways(writer):
        return Ways(writer, program, sites, callees).emit()
    ways.jumps = jumps
    ways.rows = any(callee.m.arrays for callee in callees.values())
    return ways
