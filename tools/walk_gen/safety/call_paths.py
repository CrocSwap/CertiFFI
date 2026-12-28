# SPDX-License-Identifier: Apache-2.0
"""A caller with branches. Its calls and its stack frame may lie on some of its paths only.

`known_return` keeps every straight-line caller of scalar functions. This module takes the others:
callers with a branch, and callers that hand their own array to a callee. Each path from the entry to a
RET gets its own proof. The value and the number of steps are an `if` over the conditions of the branches.

A callee that reads an array or has a stack frame is used by its public certificate alone, through
`PathCall.callArray` and `PathCall.callFrame`. No theorem is added to such a callee. A scalar callee without
a frame is used as in `known_return`.
"""
from copy import copy
from dataclasses import dataclass, replace
from textwrap import indent

from . import known_call, known_return, scalar_path
from .compose import Gap, compose
from .frame_saved import analyze
from .known_return import RET, SMALL, _entry, _gap, _overwrite, _regs
from .scalar import _live
from .scalar_frame import Slots, bounded, frame_pointer
from .transfer import writes
from .typed_spec import BranchCost, Interface, _array_input, emit as statement, narrowed, preserve_from, project

LIBRARY = "CertiFFI.Card.Entry.CallSafety.PathCalls"
WHOLE = "(Q := callScope s xs) "    # The scope of a caller with an array, for `Recorded.widen`.
LIMIT = 16    # Paths of one function. Each has a whole proof.


def selects(fn, interface):
    """Whether the caller belongs here. A straight-line caller of scalar functions does not."""
    if not known_return.returns(fn):
        return False
    words = {site.word for site in fn.calls}
    return interface.calls or any(row.flow == "branch" for i, row in enumerate(fn.rows) if i not in words)


def by_certificate(interface):
    """Whether a caller of this module uses nothing of the callee but its certificate."""
    return interface.length is not None or interface.frame > 0


@dataclass(frozen=True)
class Way:
    """One path from the entry to a RET. A call goes on to the next instruction."""
    words: tuple
    taken: tuple    # (word of a branch, whether it is taken), in the order of the path


def ways(fn):
    calls = {site.word for site in fn.calls}
    found, stack = [], [(0, (), ())]
    while stack:
        i, words, taken = stack.pop()
        row = fn.rows[i]
        if i in words:
            raise _gap(fn, fn.calls[0], f"the function has a loop (back to word {i}). A function that calls others "
                                        "may have branches, but no loop yet")
        words += (i,)
        if i in calls or row.flow == "next":
            stack.append((i + 1, words, taken))
        elif row.tag == "ret":
            found.append(Way(words, taken))
        elif row.flow == "jump":
            stack.append((row.targets[0], words, taken))
        elif row.tag in scalar_path.BRANCHES:
            stack += [(row.targets[1], words, (*taken, (i, False))), (row.targets[0], words, (*taken, (i, True)))]
        else:
            raise Gap(i, row.tag, "control", f"in {fn.name}: a function that calls others may branch with B.cond, CBZ "
                                             "or CBNZ only, for now")
        if len(found) + len(stack) > LIMIT:
            raise _gap(fn, fn.calls[0], f"the function has more than {LIMIT} paths. That is too many for a function "
                                        "that calls others")
    return tuple(found)


def plan(fn, interface):
    """The parts of all paths: from the entry or from a call to the next call or a RET."""
    for site in fn.calls:
        if site.tail:
            raise _gap(fn, site, "a function that continues after one call cannot end in a direct branch "
                                 "to another function yet")
    ways(fn)
    words = {site.word for site in fn.calls}
    rows = tuple(RET if i in words else row for i, row in enumerate(fn.rows))
    # The registers are checked during the reduction, where the callees are known.
    anything = {r: f"x{r}" for r in range(32)}
    parts = [compose(rows, entry=start, inputs=anything) for start in (0, *(i + 1 for i in sorted(words)))]
    return replace(parts[0], blocks=tuple(b for p in parts for b in p.blocks),
                   paths=tuple(path for p in parts for path in p.paths),
                   writes=frozenset().union(*(p.writes for p in parts)),
                   returns=tuple(r for p in parts for r in p.returns))


class Words(Interface):
    """The registers of an array caller as plain words. Pointer and length come first."""
    def model_args(self, args):
        return " ".join(list(args)[1:])    # The value never depends on the pointer.


def words_of(a):
    if a.length is None:
        return replace(a, input_bits=(64,) * len(a.inputs), result_bits=64)
    return Words(a.input, a.result, frame=a.frame, extra_inputs=(a.length, *a.parameters))


def array_contract(fn, interface):
    """What a caller needs to know about a function that reads an array."""
    return known_call.Contract(fn.name, interface, False, preserve_from(fn.rows), False, None, ())


class PathSlots(Slots):
    """The stack on one path. `parts` numbers the parts of this path among all parts of the function."""
    def __init__(self, rows, size, stack, parts, widen):
        super().__init__(rows, size, stack)
        self.parts, self.widen = list(parts), widen

    def begin(self, index, words, values, read):
        super().begin(self.parts.pop(0), words, values, read)

    def segment(self, program, names):
        lines = super().segment(program, names)
        if self.widen:    # The function may also touch its array.
            log = names.split(",")[-1]
            lines.append(f"have {log} := {log}.widen {WHOLE}(fun _ h => Or.inl h)")
        return lines

    def resume(self, i, below, size):
        lines = super().resume(i, below, size)
        self.index = self.parts.pop(0)
        return lines


class Paths(known_return.Returning):
    """`words` and `steps` belong to one path. `steps` are the places of its calls on that path."""

    def __post_init__(self):
        fn, a = self.fn, self.interface
        self.array = a.length is not None
        self.raw = words_of(a)
        self.names = self.raw.scalar_inputs
        self.sites = {site.word: site for site in fn.calls}
        for site in fn.calls:
            child = self.contracts.get(site.callee)
            if child is None:
                raise _gap(fn, site, f"{site.callee} has calls on some of its paths only, or a form that no caller can "
                                     "use yet. A caller that continues after it is not supported yet")
            c = child.interface
            if child.tail:
                raise _gap(fn, site, f"{site.callee} ends in a direct branch to another function. A caller that "
                                     "continues after it is not supported yet")
            if c.length is not None:
                self._check_array(site, c)
            elif set((*c.input_bits, c.result_bits)) != {64}:
                raise _gap(fn, site, f"{site.callee} has an argument or a result narrower than 64 bits. "
                                     "Calling such a function with bl is not supported yet")
            elif child.branched:
                raise _gap(fn, site, f"the number of instructions of {site.callee} depends on its arguments. A caller "
                                     "with branches or with an array cannot use such a function yet")
        rows = tuple(_overwrite(i, 30) if i in self.sites else _overwrite(i, 29) if frame_pointer(row) else row
                     for i, row in enumerate(fn.rows))
        try:
            self.stack, _ = analyze(rows)
        except Gap as gap:
            reason = f"in {fn.name}: {gap.reason}"
            if gap.phase == "restore" and "x30" in gap.reason:
                reason += ". A call overwrites X30, so the function must save it before and restore it before RET"
            raise Gap(gap.word, gap.tag, gap.phase, reason) from gap
        # A call in code that no path reaches has no depth.
        live = [w for w in self.sites if w in self.stack.depth]
        need = max([self.stack.size, *(self.stack.depth[w] + self.child(w).interface.frame for w in live)])
        if need != a.frame:
            raise Gap(0, "entry", "frame", f"in {fn.name}: the function and its callees use {need} bytes below SP, "
                                           f"the header says {a.frame}. Write frame {need}.")
        for i, row in enumerate(fn.rows):
            if i not in self.sites and 18 in writes(row):
                raise Gap(i, row.tag, "call", f"in {fn.name}: word {i} ({row.tag}) writes X18. "
                                              "A function that keeps abi must leave X18 unchanged")
        changed = {r for i, row in enumerate(fn.rows) if i not in self.sites for r in writes(row) if r < 18}
        self.keep = max([max(changed, default=-1) + 1, *(self.child(w).keep for w in self.sites)])
        self.args, self.closed = {}, {}
        self.callees = tuple(dict.fromkeys(site.callee for site in fn.calls))
        self.model = {name: "child" if len(self.callees) == 1 else f"child{i}"
                      for i, name in enumerate(self.callees)}
        self.ways = ways(fn)

    def _check_array(self, site, c):
        a, name = self.interface, site.callee
        if not self.array:
            raise _gap(self.fn, site, f"{name} reads an array, so this function must have the same array in its header, "
                                      "for example (xs : roArray U @ x0 length x1)")
        if c.end or a.end:
            raise _gap(self.fn, site, "an array with endAt cannot be handed to a called function yet. Use length")
        if c.width != a.width:
            raise _gap(self.fn, site, f"{name} reads elements of {c.width} bytes, the header of this function says "
                                      f"{a.width}")

    @property
    def branched(self):
        return False    # No callee here has a number of steps that depends on its arguments.

    def view(self, way):
        """The same function, seen along one path."""
        t = copy(self)
        t.words = way.words
        t.steps = tuple(k for k, w in enumerate(way.words) if w in self.sites)
        return t

    def public(self, name):
        """Whether the certificate of this callee is all that the caller uses."""
        return by_certificate(self.contracts[name].interface)

    def code(self, name):
        return f"(⟨img.{name}PC, {self.path(name)}.listing, {self.path(name)}.width⟩ : Claim.Code)"

    @property
    def checks(self):
        img, out = f"img.{self.fn.name}PC", {}
        for w, site in self.sites.items():
            cn = self.path(site.callee)
            out["call", w] = (f"Layout.callOK {img} listing {w} (img.{site.callee}PC + {cn}.listing.entry) = true",
                              "by decide +kernel")
        for n in self.callees:
            if self.contracts[n].reaches and not self.public(n):
                out["code", n] = f"{self.path(n)}.Target img", f"{self.path(n)}.inImage"
        for w, site in self.sites.items():
            if self.public(site.callee):
                codes = ", ".join(self.code(n) for n in (site.callee, *self.contracts[site.callee].reaches))
                out["back", w] = (f"[{codes}].all (·.returnsTo (Layout.pc {img} listing {w} + 4#64)) = true",
                                  "by decide +kernel")
            else:
                cn = self.path(site.callee)
                out["away", w] = f"{cn}.Away img (site img {w+1})", f"by unfold {cn}.Away; decide +kernel"
        return out

    def cross(self, program, frame, i, model, values, last, read):
        """Lines that run the path up to a call and the call."""
        word = self.words[i]
        name = self.sites[word].callee
        if not self.public(name):
            lines = super().cross(program, frame, i, model, values, last, read)
            if self.array:
                old = f"have log{i} := log{i}.append trace{i}"
                lines[lines.index(old)] = f"have log{i} := log{i}.append (trace{i}.widen {WHOLE}(fun _ h => Or.inl h))"
            return lines
        site, child, c = self.sites[word], self.child(word), self.child(word).interface
        cn, f, pre = self.path(name), self.model[name], frame.snaps[i]
        g = pre + ".g" if i else "s.regs.gpr"
        size, k = c.frame, frame.size - self.stack.depth[word]
        below = k - size
        regs = c.inputs if c.length is None else (c.input, c.length, *c.parameters)
        for r in regs:
            if r not in values:
                raise _gap(self.fn, site, f"{name} reads x{r}, which {self.unknown(r, frame)}")
        values = values if c.length is None else {**values, **self._own_array(site, c, model, values)}
        frame_values = frame.values    # The caller's dictionary. It is changed below.
        lines = [*frame.segment(program, f"u{i},run{i},cur{i},snap{i},log{i}")]
        if frame.run:
            lines += [f"have run{i} := {frame.run}.append run{i}", f"have log{i} := {frame.log}.append log{i}"]
        lines += [f"have arg{i}_{r} : {g}[{r}] = {values[r]} := {read(i, r)}" for r in regs]
        cert = f"cert{list(self.callees).index(name)}"
        numbers = c.inputs if c.length is None else c.parameters
        given = " ".join(f"({values[r]})" for r in numbers)
        count = f"{cn}.steps" if c.length is None else f"({cn}.costFor xs)"
        back, call = self.checked("back", word), self.checked("call", word)
        # The callee has an instruction. Stated on its listing alone: the code literal names `img`, which `decide`
        # does not take.
        live = f"(by show 0 < {cn}.listing.count; decide)"
        common = (f"l good det {self.linked(name)} {live} {call}\n    {{back}} "
                  f"cur{i} run{i} snap{i} {cert} {SMALL}")
        if c.length is None:
            lines += [
                f"have low{i} := KnownReturn.calleeBottom (j := {below // 16}) (m := {size}) sp{i} rfl",
                f"obtain ⟨entry{i},dst{i},w{i},e{i},called{i},trace{i},at{i},snap{i},same{i},none{i},change{i},model{i},kept{i},link{i}⟩ :=",
                f"  PathCall.callFrame (out := {pre}) " + common.format(back=f"(List.all_eq_true.mp {back})"),
                f"    (by rw [low{i}]; exact grant.slice {below // 16} {size} {SMALL})",
                f"    (KnownReturn.calleeEntry grant sp{i} {SMALL} {SMALL} {SMALL})",
                f"rw [low{i}] at change{i}",
                f"have trace{i} := trace{i}.widen (KnownReturn.calleeScope low{i} {SMALL})"]
            if self.array:
                lines.append(f"have trace{i} := trace{i}.widen {WHOLE}(fun _ h => Or.inl h)")
        else:
            a = self.interface
            one = f"((List.all_eq_true.mp {back}) _ (List.mem_singleton.mpr rfl))"
            lines += [
                f"obtain ⟨entry{i},dst{i},w{i},e{i},called{i},trace{i},at{i},snap{i},same{i},none{i},bytes{i},model{i},kept{i},link{i}⟩ :=",
                # The callee and the element size are named. Lean does not find the callee from
                # `Claim.Loaded plan E [f]` by unfolding, and `?size * 8 = 64` runs out of heartbeats.
                f"  PathCall.callArray (out := {pre}) (f := {self.code(name)}) (size := {c.width}) (xs := xs) "
                f"(ends' := false) "
                + common.format(back=one),
                f"    given mem{i} apart {SMALL} {SMALL} arg{i}_{c.input}",
                f"    (PathCall.countedOf given arg{i}_{c.length})",
                f"have trace{i} := trace{i}.widen {WHOLE}(fun _ h => Or.inr h)",
                f"have change{i} : Versions.Effect {pre}.V w{i}.V (bottom s + BitVec.ofNat 64 (16*{below // 16})) 0 :=",
                f"  fun q _ => congrFun bytes{i} q"]
        # GUESS: the two lines below hold by unfolding `Claim.arg` and `Claim.reg` at closed numbers.
        lines += [f"have word{i}_{r} : Claim.arg 64 entry{i} {r} = {values[r]} := (e{i}.argAt {SMALL} 64).trans arg{i}_{r}"
                  for r in numbers]
        shown = f"{f} " + " ".join((["xs"] if c.length is not None else []) + ([given] if given else []))
        lines += [
            f"have called{i} : Run E ({count} + 1) u{i} dst{i} := called{i}",
            f"have run{i} := run{i}.append called{i}", f"have log{i} := log{i}.append trace{i}",
            f"have next{i} : Layout.pc img.{self.fn.name}PC listing {word} + 4#64 = site img {word+1} := by",
            "  simp [Layout.pc, BitVec.add_assoc]", f"rw [next{i}] at at{i}",
            f"let v{i} : BitVec 64 := {shown}",
            f"have returned{i} : w{i}.g[{c.result}] = v{i} := by",
            f"  have h := model{i}",
            *([f"  simp only [{', '.join(f'word{i}_{r}' for r in numbers)}] at h"] if numbers else []), "  exact h"]
        model.append((f"v{i}", f"let v{i} : BitVec 64 := {shown}", given))
        for r in (*range(child.keep), 30):
            if r in frame_values or r not in frame.lost:
                frame.lost[r] = word
            frame_values.pop(r, None)
            last.pop(r, None)
        frame_values[c.result] = f"v{i}"
        last[c.result] = i
        frame.lost.pop(c.result, None)
        lines += frame.resume(i, below, size)
        frame.run, frame.log = f"run{i}", f"log{i}"
        return lines

    def _own_array(self, site, c, model, values):
        """The callee must get pointer and length as the caller got them. A copy in another register is fine."""
        text = {name: shown for name, _, shown in model}

        def origin(value):
            while value in text:
                value = text[value].strip()
                while value.startswith("(") and value.endswith(")"):
                    value = value[1:-1]
            return value
        a = self.interface
        for r, own, what in ((c.input, a.input, "the start"), (c.length, a.length, "the length")):
            if origin(values[r]) != self.names[own]:
                raise _gap(self.fn, site, f"{site.callee} gets another value in x{r} than {what} of the array, which this "
                                          f"function gets in x{own}. A call with a part of the array is not supported yet")
        return {c.input: self.names[a.input], c.length: self.names[a.length]}

    def contract(self):
        return known_call.Contract(self.fn.name, self.interface, False, self.keep, True, None, self.reaches)


def _tree(paths, leaf, name, args, k=0):
    """An `if` over the branches. `paths` are the ones that agree on the first k branches."""
    if len(paths) == 1 and len(paths[0].taken) == k:
        return leaf(paths[0])
    word = paths[0].taken[k][0]
    sides = [_tree([p for p in paths if p.taken[k][1] is side], leaf, name, args, k + 1) for side in (True, False)]
    return "\n".join([f"if {name[word]} {args} then", indent(sides[0], "  "), "else", indent(sides[1], "  ")])


def _cases(paths, leaf, name, args, k=0):
    if len(paths) == 1 and len(paths[0].taken) == k:
        return leaf(paths[0])
    word = paths[0].taken[k][0]
    out = [f"cases edge{word} : {name[word]} {args} with"]
    for side in (False, True):
        some = [p for p in paths if p.taken[k][1] is side]
        out += [f"| {str(side).lower()} =>", indent(_cases(some, leaf, name, args, k + 1), "  ")]
    return "\n".join(out)


def _array_statement(t, cost):
    """`Spec` of a caller with an array: the premises of an array and of a stack frame, and that they lie apart."""
    a = t.interface
    lists = f"List (BitVec {8 * a.width})"
    abi = (f"{a.input}, {a.length}, {list(a.parameters)}, {a.result}, {a.frame}" if a.parameters else
           f"{a.input}, some {a.length}, {a.result}, {a.frame}")
    ptr, more = f"s.regs.gpr[{a.input}]", "".join(f" s.regs.gpr[{r}]" for r in a.parameters)
    return f"""def abi : {a.shape} := ⟨{abi}⟩

{cost.prelude}

abbrev steps (s : State) (xs : {lists}) : Nat := {cost.expr}

{_array_input(a)}
abbrev bottom (s : State) : BitVec 64 := s.regs.SP_EL0 - BitVec.ofNat 64 abi.frame

abbrev stackScope (s : State) : BitVec 64 → Prop := IsaWitness.Release.Export.KitMem.InFootX (bottom s) abi.frame

/-- The function and its callees touch the lent stack bytes and the array. -/
abbrev callScope (s : State) (xs : {lists}) : BitVec 64 → Prop := fun p => stackScope s p ∨ dataScope s xs p

def Same (s : State) (g : Vector (BitVec 64) 31) : Prop :=
  ∀ j (hj : j < 31), {t.keep} ≤ j → g[j] = s.regs.gpr[j]

/-- Outside the frame every byte is unchanged, so the array is, too. Inside it the contents are open. -/
def Done (s : State) (acc : BitVec 64) (u : State) : Prop :=
  ∃ (g : Vector (BitVec 64) 31) (V : Bytes), atState s g s.regs.SP_EL0 none V u ∧
    Same s g ∧ Versions.Effect (initial s).V V (bottom s) abi.frame ∧
    g[{a.result}] = acc

/-- The caller keeps the lent stack bytes and the array apart (`Versions.Apart`). -/
def Spec (img : Image) (shape : {a.shape}) (f : {a.array_type}) : Prop :=
  shape = abi ∧ ∀ (plan : AccessPlan) (E : Env) (s : State) (xs : {lists}),
    Linked img plan E → E.Safe → CodeDet E.code → At E (site img 0) s →
    Input s xs → ByteBudget E s (bottom s) abi.frame →
    (abi.frame ≤ s.regs.SP_EL0.toNat ∧ s.regs.SP_EL0.toNat ≤ 2^55 ∧ s.regs.SP_EL0.toNat % 16 = 0) →
    Versions.Apart (bottom s) abi.frame {ptr} ({a.width} * xs.length) →
    E.ret.toNat < 2^55 → s.regs.gpr[30] = E.ret →
    ∃ dst, Run E (steps s xs) s dst ∧ Recorded plan E (callScope s xs) (steps s xs) s dst ∧
      dst.regs._PC = E.ret ∧ Done s (f xs{more}) dst
"""


def _certificates(t):
    """The claims of the library for the callees that are used by their certificates alone."""
    lines = []
    for i, name in enumerate(t.callees):
        if not t.public(name):
            continue
        child, c, cn, f = t.contracts[name], t.contracts[name].interface, t.path(name), t.model[name]
        if c.length is None:
            args = " ".join(f"(Claim.arg 64 v {r})" for r in c.inputs)
            codes = ", ".join(t.code(n) for n in child.reaches)
            lines += [f"have cert{i} : Claim.Calls 64 {t.code(name)} [{codes}] {child.keep} {c.result} {c.frame}",
                      f"    (fun _ => {cn}.steps) (fun v => {f} {args}) :=",
                      # GUESS: `Spec` of a framed function is this claim after unfolding, as acceptance checks by `rfl`.
                      f"  {f}Cert.2"]
        else:
            args = "".join(f" (Claim.arg 64 v {r})" for r in c.parameters)
            lines += [f"have cert{i} : Claim.Array {c.width} {t.code(name)} {c.input} false {c.length} 64 {child.keep} {c.result}",
                      f"    (fun _ ys => {cn}.costFor ys) (fun v ys => {f} ys{args}) :=",
                      f"  fun plan E v placed safe one entry ys h => {f}Cert.2 plan E v ys placed safe one entry",
                      "    ⟨h.count,h.low,h.aligned,h.read⟩"]
    return lines


def reduction(t):
    """Return (contract, Lean source of the statement and its proof)."""
    a, raw, fn = t.interface, t.raw, t.fn
    names = list(raw.scalar_inputs.values())
    inputs = names[1:] if t.array else names    # What value and steps may depend on.
    args = " ".join(inputs)
    branches = sorted({w for way in t.ways for w, _ in way.taken})
    name = {w: "branchTaken" + (str(k) if k else "") for k, w in enumerate(branches)}
    index = {path.words: k for k, path in enumerate(t.program.paths)}
    fs = " ".join(t.model[n] for n in t.callees)
    calls = fs + (" xs" if t.array else "")

    def parts(way):
        cuts = [0, *(k + 1 for k, w in enumerate(way.words) if w in t.sites), len(way.words)]
        return [index[way.words[i:j]] for i, j in zip(cuts, cuts[1:]) if i < j]

    selectors, models, proofs, used = {}, {}, {}, set()
    for way in t.ways:
        view = t.view(way)
        frame = PathSlots(fn.rows, a.frame, t.stack, parts(way), t.array)
        taken = {w: str(side).lower() for w, side in way.taken}
        try:
            model, proof, needed, found = scalar_path._reduce(t.program, raw, 0, taken, frame, calls=view)
        except KeyError as exc:
            raise Gap(way.words[-1], "ret", "model", f"in {fn.name}: undeclared register {exc}") from exc
        if any(".sp" in line for line in model):
            raise Gap(0, "entry", "model", f"in {fn.name}: the result depends on the address of the stack")
        used |= needed
        for w, (lines, more) in found.items():
            results = {f"v{k}" for k in view.steps}
            if results & more:
                raise Gap(w, fn.rows[w].tag, "call", f"in {fn.name}: the branch at word {w} depends on the result of a "
                                                     "call. Then the number of instructions does, too. This is not "
                                                     "supported yet")
            if any(".sp" in line for line in lines):
                raise Gap(w, fn.rows[w].tag, "model", f"in {fn.name}: the branch at word {w} depends on the address of "
                                                      "the stack")
            if selectors.setdefault(w, (lines, more)) != (lines, more):
                raise ValueError(f"word {w} has two conditions")
            used |= more
        edges = ", ".join([*(f"edge{w}" for w, _ in way.taken), "Bool.false_eq_true", "if_false", "if_true"])
        lengths = [f"({t.length(way.words[k], lambda _: '')})" if t.child(way.words[k]).interface.length is None else
                   f"({t.path(t.sites[way.words[k]].callee)}.costFor xs)" for k in view.steps]
        total = " + ".join([str(len(way.words)), *lengths])
        cost = (f"by\n    have total : {total} = steps s{' xs' if t.array else ''} := by\n"
                f"      {'change _ = count ' + ('xs ' if t.array else '') + args}\n"
                f"      unfold count\n      simp only [{edges}]\n    omega")
        scalar_path._finish(fn.rows, raw, t.program, 0, proof, "shown.symm", cost, frame, before=True, calls=view)
        models[way] = "\n".join(model)
        shown = [f"have shown : f {args} = (", indent(models[way], "    "), "    ) := by",
                 f"  change scalarValue {calls} {args} = _", "  unfold scalarValue", f"  simp only [{edges}]"]
        proofs[way] = "\n".join([*shown, *proof])
        models[way, "steps"] = total
    if t.array and names[0] in used:
        raise Gap(0, "entry", "model", f"in {fn.name}: the result or a branch depends on the address of the array")
    typed = " ".join(f"({t.model[n]} : {_type(t.contracts[n].interface)})" for n in t.callees)
    lists = f"List (BitVec {8 * a.width})"
    xs = f" (xs : {lists})" if t.array else ""
    word = f"({args} : BitVec 64)"
    definitions = [scalar_path._definition(name[w], dict(enumerate(inputs)), selectors[w][1], selectors[w][0], "Bool")
                   for w in branches]
    definitions.append(f"def scalarValue {typed}{xs} {word} : BitVec 64 :=\n"
                       + indent(_tree(t.ways, lambda way: models[way], name, args), "  "))
    count = (f"/-- The number of steps on each path, with those of the callees. -/\ndef count{xs} {word} : Nat :=\n"
             + indent(_tree(t.ways, lambda way: models[way, "steps"], name, args), "  "))
    regs = " ".join(f"s.regs.gpr[{r}]" for r in (raw.inputs[1:] if t.array else raw.inputs))
    cost = BranchCost(count, f"count{' xs' if t.array else ''} {regs}")
    if t.array:
        spec = known_call.linked_definition(t) + "\n" + _array_statement(t, cost)
    else:
        spec = known_call.linked_definition(t) + "\n" + statement(fn.rows, a, steps=cost, keep=t.keep)
    target = """/-- Every call reaches the entry of its callee, and returns outside the code that ran. -/
def Target (img : Image) : Prop :=
  """ + " ∧\n  ".join(claim for claim, _ in t.checks.values()) + f"""

theorem inImage : Target image :=
  ⟨{", ".join(proof for _, proof in t.checks.values())}⟩"""
    links = ",".join(["l", *(f"l{i+1}" for i in range(len(t.reaches)))])
    room = ("(grant : ByteBudget E s (bottom s) abi.frame)\n    (room : abi.frame ≤ s.regs.SP_EL0.toNat ∧ "
            "s.regs.SP_EL0.toNat ≤ 2^55 ∧ s.regs.SP_EL0.toNat % 16 = 0)")
    scope, cycles = ("(callScope s xs)", "(steps s xs)") if t.array else ("(stackScope s)", "(steps s)")
    apart = f"Versions.Apart (bottom s) abi.frame s.regs.gpr[{a.input}] ({a.width} * xs.length)" if t.array else ""
    premises = [room, *([f"(input : Input s xs) (apart : {apart})"] if t.array else [])]
    certs, uses = [], []
    for n in t.callees:
        if t.public(n):
            certs.append(f"({t.model[n]}Cert : {t.path(n)}.Spec img {t.path(n)}.abi {t.model[n]})")
            uses.append(f"{t.model[n]}Cert")
    calls_known = [w for w in t.sites if not t.public(t.sites[w].callee)]
    certs += [t.known(w) for w in calls_known]
    given = ([f"have given : Claim.Elements {a.width} {a.input} false {a.length} s xs :=",
              "  ⟨input.len,input.low,input.aligned,input.read⟩"] if t.array else [])
    body = bounded(indent("\n".join([
        *(f"let {x} := s.regs.gpr[{r}]" for r, x in raw.scalar_inputs.items()), f"let f := scalarValue {calls}",
        *given, *_certificates(t), _cases(t.ways, lambda way: proofs[way], name, args)]), "  "))
    implicit = " ".join(f"{{{t.model[n]} : {_type(t.contracts[n].interface)}}}" for n in t.callees)
    run = f"""/-- The whole body, path by path. -/
theorem run {{img : Image}} {{plan : AccessPlan}} {{E : Env}} {{s : State}}{f' {{xs : {lists}}}' if t.array else ''}
    {implicit} (linked : Linked img plan E) (good : E.Safe) (det : CodeDet E.code)
    (start : At E (site img 0) s) {(chr(10) + '    ').join(premises)}
    {(chr(10) + '    ').join(certs)}
    (target : Target img) :
    KnownReturn.Stops plan E {scope} {cycles} s (bottom s) abi.frame
      (Kept s (scalarValue {calls} {regs})) := by
  obtain ⟨{links}⟩ := linked
{body}
"""
    return t.contract(), "\n\n".join(x.rstrip() for x in [
        *definitions, spec, known_call._plan(t), target, known_return.kept(a), run,
        _prove(t, fs, calls, args, regs, links, uses, calls_known)]) + "\n"


def _type(c):
    return c.scalar_type if c.length is None else c.array_type


def _prove(t, fs, calls, args, regs, links, uses, known):
    a = t.interface
    lists = f"List (BitVec {8 * a.width})"
    certs = "\n    ".join(f"({t.model[n]}Cert : {t.path(n)}.Spec img {t.path(n)}.abi {t.model[n]} := by "
                          f"exact {known_call.certificate(t, n)})" for n in t.callees)
    implicit = " ".join(f"{{{t.model[n]} : {_type(t.contracts[n].interface)}}}" for n in t.callees)
    side = "".join(f"\n    (by obtain ⟨{links}⟩ := linked; exact {t.certificate(w)})" for w in known)
    if t.array:
        numbers = args.split()[1:]
        more = "".join(" " + x for x in numbers)
        value = (f"∀ (xs : {lists}){f' ({more.strip()} : BitVec 64)' if numbers else ''}, {a.width} * xs.length ≤ 2^55 →\n"
                 f"      scalarValue {calls} (BitVec.ofNat 64 xs.length){more} = f xs{more}")
        domain, intro = a.array_type, "xs linked good det start input grant room apart low lr"
        given = "grant room input apart"
        own = "".join(f" s.regs.gpr[{r}]" for r in a.parameters)
        last = (f"""  have length : s.regs.gpr[{a.length}] = BitVec.ofNat 64 xs.length := by
    rw [← input.len, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  rw [length] at val
  exact ⟨dst,path,log,pc,g,V,after,same,effect,val.trans (value xs{own} (by have := input.low; omega))⟩""")
    else:
        value = (f"∀ {args}, {project(f'scalarValue {calls} {args}', a.result_bits)} = f {a.model_args(args.split())}")
        domain, intro, given = a.scalar_type, "linked good det start grant room low lr", "grant room"
        result = narrowed("val", a.result_bits)
        last = f"  exact ⟨dst,path,log,pc,g,V,after,same,effect,{result}.trans (value {regs})⟩"
    return f"""/-- The certificates of the callees are found by name. Their models replace
{', '.join(f'`{f}`' for f in fs.split())} in the value goal. -/
theorem prove (img : Image) (shape : {a.shape}) (f : {domain}) {implicit}
    (fit : shape = abi) (value : {value})
    {certs}
    (target : Target img := by exact {t.path(t.fn.name)}.inImage) : Spec img shape f := by
  refine ⟨fit, ?_⟩
  intro plan E s {intro}
  have stops := run linked good det start {given} {' '.join(uses)}{side}
    target
  obtain ⟨dst,g,V,path,log,pc,after,effect,same,val⟩ := stops.finish good det low
    (fun _ h => (h.1 30 (by decide) (by decide)).trans lr)
{last}"""
