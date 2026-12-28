# SPDX-License-Identifier: Apache-2.0
"""The ways through one function as theorems about the values of memory.py.

`FromN r m x0 x1 …` says: a call that stands at instruction N, with this memory and these registers, ends as `r` says. Each way
from a cut to the next one, or to the return, gives a theorem `wayK` that goes backwards along it. No machine word is left in them:
a register that holds the address of element i is the number i, a load is a field or an element, a branch a condition on values.
What stays open for the author stands in front of each theorem: is the index inside, which way does the branch go, what comes next.
Nothing here is trusted: these are theorems like any other.
"""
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

RAW = ("raw",)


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
        rules = [f"write{k}" for k in reversed(range(i))] + ["Vector.getElem_setIfInBounds_ne", "Vector.getElem_setIfInBounds_self"] * bool(i) + first
        return f"by simp (disch := decide +kernel) only [{', '.join(rules)}]"

    def settled(self, word, row, reading):
        return reading

    def computed(self, word, row, text, values):
        self.said[f"v{word}"] = text
        m = re.fullmatch(r"BitVec\.setWidth 64 (\(.*\))", text, re.S)
        if m:
            self.long[f"v{word}"] = m[1]

    def bring(self, i, snap):
        """`now` in front of step i. The steps between write no memory. Each equation opens one state only: with `rfl` Lean compares
        whole states, all registers too, and does not end."""
        if self.step == i:
            return []
        between = range(self.step, i)
        lines = [f"have same{k} : {snap(k + 1)}.V = {snap(k)}.V := by dsimp only [path{self.index}.after{self.path.words[k]}]" for k in between]
        rules = ", ".join(f"same{k}" for k in reversed(between))
        lines.append(f"have at{i} : Here s m0 {self.memory()} {snap(i)}.V := by rw [{rules}]; exact {self.now}")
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

    def inside(self, word, a, x, more=0):
        """A proof of x + more < length, at the values of now."""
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

    # --- loads and stores
    def load(self, i, word, row, step, values, snap, g, base):
        rn, size, lanes, off, wb = step.access
        lanes = lanes if isinstance(lanes, tuple) else (lanes,)
        store = row.tag.startswith("st")
        self.texts += [""] * (i + 1 - len(self.texts))
        if rn == 31:
            raise self.gap(word, "a load or a store on the function's own stack. That is not supported yet")
        if row.tag.startswith("ldrs"):
            raise self.gap(word, "a load that keeps the sign. That is not supported yet")
        where = pointer(values.get(rn, ""))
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
            if opt != 3 or row.tag != "ldrReg":
                raise self.gap(word, "a load or a store with this kind of index register. Only ldr with a 64-bit index is supported yet")
        thing = self.w.writer.thing(where[1])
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
                found = self.scaled(where, values.get(rm, ""), shift)
                if found is None:
                    raise self.gap(word, f"x{rm} = {values.get(rm, '?')} does not count whole elements of {a}")
                zero = "" if shift else ".trans (BitVec.shiftLeft_zero _)"
                lines.append(f"have off{word} : regOffsetG {rm} {opt} {shift} {pre}.g = {values[rm]}{f' <<< ({shift} : Nat)' if shift else ''} := "
                             f"(index_offset (rm := {rm}) (k := {shift}) (by decide) (by decide) rfl ({self.read(i, rm)})){zero}")
                x, how = pointer(found[0])[2], f"(congr_two (fun x y => x + y) base{word} off{word}).trans ({found[1]})"
            elif after:
                how = f"base{word}"
            else:
                if off % size:
                    raise self.gap(word, f"{off} bytes behind an element of {a} is not the start of an element")
                if off < 0:
                    raise self.gap(word, "an address in front of the one in the register. That is not supported yet")
                how = f"(congrArg (fun z => z + BitVec.ofInt 64 ({off})) base{word}).trans (itemAt_add s {a}Array {atom(x)} {off // size})"
                x = plus(x, off // size)
            target, fields = position(a, x)[1:-1], None
            rule = a + ("_two" if len(lanes) == 2 else "")
            extra = ""
        lines.append(f"have addr{word} : {address} = {target} := {how}")
        call = f"c.call {self.now}{extra} (p := {address}) addr{word}"
        if where[0] == "pos":
            call += " " + self.inside(word, a, x, len(lanes) - 1)
        result = []
        if store:
            lines += self.store(i, word, row, size, lanes, thing, fields, where, rule, call, values, post, pre, x if where[0] == "pos" else None)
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
        proof = f"(congrArg (fun z => z + BitVec.ofInt 64 ({wb})) base{word}).trans (itemAt_add s {where[1]}Array {atom(where[2])} {n})"
        if store:
            return [f"congrArg (fun z => {g}.setIfInBounds {rn} z) ({proof})"], f"({g}.setIfInBounds {rn} {text})", [(rn, text)]
        if len(lanes) == 2:
            raise self.gap(word, "a load of two registers that also moves the address. That is not supported yet")
        (rt, value), = result
        first = re.fullmatch(r"congrArg \(fun z => .*?\) \((.*)\)", steps[0], re.S)
        inner = steps[0].split(" z) ", 1)[1]
        assert first and inner
        both = f"congr_two (fun x y => ({g}.setIfInBounds {rn} x).setIfInBounds {rt} y) ({proof}) {inner}"
        return [both], f"(({g}.setIfInBounds {rn} {text}).setIfInBounds {rt} {value})", [(rn, text), (rt, value)]

    def value(self, word, thing, f, x, size):
        """What a load gives: as the memory says it, as the register shows it, and why both are the same."""
        if f is None:
            a = thing.name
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
        if at[0] == "pos" and at[2] != "0":
            raise self.gap(word, f"the address of an element of {at[1]} as a number. If it goes into a field, write `position THING.FIELD in {at[1]}`; "
                                 "a result of this kind is not supported yet")
        off = at[2] if at[0] == "base" else 0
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
            more = f"(narrow32 _).trans (by simp only [{', '.join([*used, 'narrow32'])}])" if short != self.long[text] else "narrow32 _"
            return short, f"(CompareValue.lowPart 32 (by decide) _).trans ({more})"
        for inner, width in self.widths.items():
            if width == bits and text in (f"(BitVec.setWidth 64 {inner})", f"BitVec.setWidth 64 {inner}"):
                return inner, f"(CompareValue.lowPart {bits} (by decide) _).trans (narrow_wide (by decide) _)"
        return f"(BitVec.setWidth {bits} {text})", f"CompareValue.lowPart {bits} (by decide) _"

    def store(self, i, word, row, size, lanes, thing, fields, where, rule, call, values, post, pre, x):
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
                return position(at[1], plus(at[2], f[3] // size)), f"itemAt_add s {at[1]}Array {atom(at[2])} {f[3] // size}"
        if tag == "addShift" and f[0] and f[1] == 0 and max(f[2], f[4]) < 31 and (at := pointer(values.get(f[4], ""))) and at[0] == "pos":
            return self.scaled(at, values.get(f[2], ""), f[3])
        if tag == "addExtend" and f[0] and f[2] in (2, 3) and max(f[1], f[4]) < 31 and (at := pointer(values.get(f[4], ""))) and at[0] == "pos":
            return self.scaled(at, values.get(f[1], ""), f[3], f[2] == 2, True)
        if tag == "subShift" and f[0] and f[1] == f[3] == 0 and max(f[2], f[4]) < 31:
            a, b = pointer(values.get(f[4], "")), pointer(values.get(f[2], ""))
            if a and b and a[0] == b[0] == "pos" and a[1] == b[1] and b[2] == "0":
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
        x, size = f"{a}Array {atom(i)}", self.w.writer.thing(a).size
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
        proof = f"itemAt_shift{'64' if wide else ''}{'_more' if more > 1 else ''} s {x} {atom(value)} {k} " + (f"{more} (by decide)" if more > 1 else "rfl")
        if before:
            proof = f"({before}).trans ({proof})"
        if i == "0":
            proof = f"({proof}).trans (congrArg (itemAt s {a}Array) (Nat.zero_add _))"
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
    def __init__(self, writer, program):
        self.writer, self.program, self.rows, self.name = writer, program, program.rows, name
        self.steps = {s.word: s for b in program.blocks for s in b.steps}
        self.cuts = sorted({p.words[0] for p in program.paths})
        self.result = {writer.m.returns[1]} if writer.m.returns else set()
        for p in program.paths:
            if isinstance(p, Segment) and p.stop not in self.cuts:
                raise Gap(p.stop, self.rows[p.stop].tag, "control", "a way ends here, and none begins here. A call? That is not supported yet")
        self._live()
        self._kinds()

    def _live(self):
        """Registers that are read behind a cut before they are written."""
        self.live = {c: frozenset() for c in self.cuts}
        while True:
            new = {c: frozenset() for c in self.cuts}
            for p in self.program.paths:
                live = set(self.live[p.stop]) if isinstance(p, Segment) else set(self.result)
                for i in reversed(p.words[:p.before_ret]):
                    live = live - self.steps[i].writes | self.steps[i].reads
                new[p.words[0]] |= live
            new = {c: r - {31} for c, r in new.items()}
            if new == self.live:
                return
            self.live = new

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
            for i, p in enumerate(self.program.paths):
                if p.words[0] in self.kinds and isinstance(p, Segment):
                    values = self._reduce(i)[0].values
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
                "pos": lambda: position(kind[1], f"x{r}"), "raw": lambda: f"x{r}"}[kind[0]]()

    def variables(self, cut):
        return [(r, "Nat" if self.kinds[cut][r][0] == "pos" else "BitVec 64") for r in sorted(self.live[cut]) if self.kinds[cut][r][0] in ("pos", "raw")]

    def at(self, cut, result, memory, values):
        parts = []
        for r, kind in self.variables(cut):
            text = values[r]
            parts.append(atom(pointer(text)[2]) if kind == "Nat" else atom(text))
        return " ".join([f"From{cut} plan E s m0 {result} {atom(memory) if memory[0] != '{' else memory}", *parts])

    def definition(self, cut):
        names = "".join(f" (x{r} : {kind})" for r, kind in self.variables(cut))
        known = "".join(f" → t.g[{r}] = {self.text(cut, r)}" for r in sorted(self.live[cut]))
        said = [f"x{r} is the address of element x{r} of `{self.kinds[cut][r][1]}`" for r, k in self.variables(cut) if k == "Nat"]
        said += [f"x{r} is the address of `{self.kinds[cut][r][1]}`" for r in sorted(self.live[cut]) if self.kinds[cut][r][0] in ("base", "start")]
        return f"""/-- A call that stands at instruction {cut} with the memory `m` and these registers ends as `r` says.{' Register ' + '; '.join(said) + '.' if said else ''} -/
def From{cut} (plan : AccessPlan) (E : Env) (s : State) (m0 : Mem) (r : {self.writer.answer_type}) (m : Mem){names} : Prop :=
  ∀ (u : State) (t : StateSnap), At E (site image {cut}) u → atSnap s t u → t.sp = s.regs.SP_EL0 → Kept 18 s t.g → Here s m0 m t.V{known} →
    Ended plan E s m0 r u
"""

    def _reduce(self, index):
        path = self.program.paths[index]
        words = path.words[:path.before_ret]
        cut = path.words[0]
        regs = sorted(self.live[cut])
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

        entry = Entry({r: self.text(cut, r) for r in regs}, {r: f"h{r}" for r in regs}, "t", "t.g", None, True)
        return reduce(self.program, index, words, entry, way, decisions=decision, plain=way.plain), way, entry

    def way(self, index):
        path = self.program.paths[index]
        words, cut = path.words[:path.before_ret], path.words[0]
        done, way, entry = self._reduce(index)
        regs, n, w = sorted(self.live[cut]), len(words), self.writer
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
        proof = [*done.proof, f"have kept' : Kept 18 s {out}.g := fun j hj hi =>",
                 f"  (by simp (disch := omega) only [{rewrites(n)}] : {done.g}[j] = t.g[j]).trans (kept j hj hi)",
                 f"obtain ⟨u', run1, here', snap', log⟩ := path{index}.body (img := img) c.l c.good c.det s (InAreas (touched s m0)) t {given} u here snap",
                 f"have sp' : {out}.sp = s.regs.SP_EL0 := by {open_}; exact sp",
                 f"have now' : Here s m0 {memory} {out}.V := {way.now}"]
        hide = f"generalize {out} = last at snap' sp' now' kept' "

        def answer(reg):
            return f"(show {done.g}[{reg}] = {done.values[reg]} from {done.read(reg, entry.rules, n)})"

        after = {r: replace(x, texts, True) for r, x in done.values.items()}
        if isinstance(path, Segment):
            left = sorted(self.live[path.stop])
            values = {}
            for r in left:
                if r not in after:
                    raise Gap(words[-1], self.rows[words[-1]].tag, "model", f"the tool does not know the value of x{r} at the end of this way")
                values[r] = after[r]
            way.binders.append(f"(next : {self.at(path.stop, 'r', full(memory), values)})")
            proof += [f"have left{r} : {out}.g[{r}] = {done.values[r]} := {answer(r)}" for r in left]
            proof.append(hide + " ".join(f"left{r}" for r in left))
            proof.append("obtain ⟨i, k, w, o, run2, at2, ret, snap2, log2, rest⟩ := next u' last here' snap' sp' kept' now' " + " ".join(f"left{r}" for r in left))
            proof.append("exact ⟨i, _, w, o, run1.append run2, at2, ret, snap2, log.append log2, rest⟩")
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
            proof.append(f"exact ⟨{path.words[-1]}, _, u', last, run1, here', by decide +kernel, snap', log, sp', kept', {'value, ' if shown else ''}{fix}⟩")
            tells = "to the return"
        names = "".join(f" {{x{r} : {kind}}}" for r, kind in self.variables(cut))
        # What Lean finds itself stands last, so that an author gives the others in order.
        body = "".join(f"\n    {full(b)}" for b in sorted(way.binders, key=lambda b: b.endswith(":= by rfl)")))
        head = (f"theorem way{index} (c : Ctx plan E s m0) {{r : {w.answer_type}}} {{m : Mem}}{names}{body} :\n    "
                + self.at(cut, "r", "m", {r: self.text(cut, r) for r in regs}))
        return f"""/-- From instruction {cut} {tells}, through {n} instructions. -/
{head} := by
  intro u t here snap sp kept now {' '.join(f'h{r}' for r in regs)}
{indent(chr(10).join(proof), '  ')}
"""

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
        return f"""/-! ## 6. The ways through the function, in values

Prove `From0` for the model, and use `prove`. A way goes backwards: `apply way3 c` leaves what is in front of it. For a loop prove its
`FromN` for every round, by induction. -/
/-- The call, its code and its memory. Hand it on. -/
structure Ctx (plan : AccessPlan) (E : Env) (s : State) (m0 : Mem) : Prop where
  l : Layout.Placed plan E code.pc listing code.width
  good : E.Safe
  det : CodeDet E.code
  call : Call E s m0
/-- From `u` on there is a run to a return with the result and the memory `r`. -/
def Ended (plan : AccessPlan) (E : Env) (s : State) (m0 : Mem) (r : {w.answer_type}) (u : State) : Prop :=
  ∃ (i k : Nat) (w : State) (out : StateSnap), Run E k u w ∧ At E (Layout.pc code.pc listing i) w ∧ Layout.retOK listing i = true ∧ atSnap s out w ∧
    Recorded plan E (InAreas (touched s m0)) k u w ∧ out.sp = s.regs.SP_EL0 ∧ Kept 18 s out.g ∧ {value}Here s m0 {on} out.V
open Steps.{w.name}
open CertiFFI.Card.Entry.CallSafety.Claim.Memory.WriteGen IsaWitness.Forms.Impl IsaWitness.Forms.Impl.Forms
set_option linter.unusedSimpArgs false
set_option maxRecDepth 16000
set_option maxHeartbeats {max(1000000, 250000 * max(len(p.words) for p in self.program.paths))}
abbrev img := image
variable {{plan : AccessPlan}}
{chr(10).join(self.definition(c) for c in self.cuts)}
{chr(10).join(self.way(i) for i in range(len(self.program.paths)))}
/-- The claim follows from `From0` for the model. -/
theorem prove {{model : {w.model}}} (h : ∀ {{plan : AccessPlan}} {{E : Env}} {{s : State}} {{m0 : Mem}} (_ : Ctx plan E s m0){binders}, {start}) : Claim model := by
  refine claim fun {{plan E s m0}} l good det start call => ?_
  show Ended plan E s m0 ({w.callm}) s
  {rw}exact h ⟨l, good, det, call⟩{args} s (initial s) start (startSnap s) rfl (fun _ _ _ => rfl) call.start {known}
"""


def maker(elf, function, cuts):
    """For memory.py: section 6 of the file, from its writer."""
    from walk_gen.safety import linked
    fn = linked.load_image(elf, [function], frozenset())[function]
    program = paths.program(fn.rows, sorted({0, *cuts}))
    return lambda writer: Ways(writer, program).emit()
