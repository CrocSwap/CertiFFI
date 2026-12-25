# SPDX-License-Identifier: Apache-2.0
"""A scalar function that calls certified functions and continues after each call.

The code between two calls is composed like any scalar path. `before` describes a
callee up to its RET by register values alone, so it needs no certificate. `known`
uses the public certificate once, to replace the computed value by its model.
"""
from dataclasses import dataclass, field, replace
import re
from textwrap import indent

from ..encodings import decode
from . import known_call, scalar_path
from .compose import ENCODINGS, Gap, compose
from .frame_saved import analyze
from .scalar import _live
from .scalar_frame import Slots, bounded, frame_pointer
from .transfer import writes
from .typed_spec import BranchCost, emit as statement, narrowed, project

LIBRARY = "CertiFFI.Card.Entry.CallSafety.KnownReturn"
RET = known_call.RET
SMALL = "(by decide)"


def _overwrite(i, r):
    """movz xR, #0 at word i. For the stack analysis alone, where only the overwrite matters."""
    return decode("call", i, 0xD2800000 | r, ENCODINGS)


def returns(fn):
    """True if the function continues after at least one of its calls."""
    return any(not call.tail for call in fn.calls)


def _gap(fn, site, reason):
    return Gap(site.word, site.tag, "call", f"in {fn.name}: {reason}")


def plan(fn, interface):
    """One path up to each call and one from the last call to the RET.

    RET stands for the calls here. Each call has its own proof.
    """
    for site in fn.calls:
        if site.tail:
            raise _gap(fn, site, "a function that continues after one call cannot end in a direct branch "
                                 "to another function yet")
    words = {site.word for site in fn.calls}
    for i, row in enumerate(fn.rows):
        if i not in words and row.flow != "next" and not (row.tag == "ret" and i == len(fn.rows) - 1):
            raise _gap(fn, fn.calls[0], f"calls {fn.calls[0].callee}, and a function that continues after a "
                                        "call must be straight-line for now")
    rows = tuple(RET if i in words else row for i, row in enumerate(fn.rows))
    # The registers are checked during the reduction, where the callees are known.
    anything = {r: f"x{r}" for r in range(32)}
    parts = [compose(rows, entry=start, inputs=anything)
             for start in (0, *(i + 1 for i in sorted(words)))]
    return replace(parts[0], blocks=tuple(b for p in parts for b in p.blocks),
                   paths=tuple(path for p in parts for path in p.paths),
                   writes=frozenset().union(*(p.writes for p in parts)),
                   returns=tuple(r for p in parts for r in p.returns))


@dataclass
class Returning:
    fn: object
    interface: object
    contracts: dict    # Contract of every function above this one, by name.
    root: str
    layout: str
    program: object
    author: str = ""   # Namespace around the author's text.
    stack: object = field(init=False)
    words: tuple = field(init=False)
    steps: tuple = field(init=False)
    given: dict = field(init=False, default_factory=dict)    # The arguments at a call whose length depends on them.

    def __post_init__(self):
        fn, a = self.fn, self.interface
        self.words = tuple(range(len(fn.rows)))
        self.steps = tuple(site.word for site in fn.calls)
        self.sites = {site.word: site for site in fn.calls}
        for site in fn.calls:
            child = self.contracts.get(site.callee)
            if child is None:
                raise _gap(fn, site, f"{site.callee} must take and return scalars")
            if child.tail:
                raise _gap(fn, site, f"{site.callee} ends in a direct branch to another function. A caller that "
                                     "continues after it is not supported yet")
            c = child.interface
            if set((*c.input_bits, c.result_bits)) != {64}:
                raise _gap(fn, site, f"{site.callee} has an argument or a result narrower than 64 bits. "
                                     "Calling such a function with bl is not supported yet")
        rows = tuple(_overwrite(i, 30) if i in self.sites else
                     _overwrite(i, 29) if frame_pointer(row) else row
                     for i, row in enumerate(fn.rows))
        try:
            self.stack, _ = analyze(rows)
        except Gap as gap:
            reason = f"in {fn.name}: {gap.reason}"
            if gap.phase == "restore" and "x30" in gap.reason:
                reason += ". A call overwrites X30, so the function must save it before and restore it before RET"
            raise Gap(gap.word, gap.tag, gap.phase, reason) from gap
        need = max([self.stack.size, *(self.stack.depth[w] + self.child(w).interface.frame for w in self.steps)])
        if need != a.frame:
            raise Gap(0, "entry", "frame", f"in {fn.name}: the function and its callees use {need} bytes below SP, "
                                           f"the header says {a.frame}. Write frame {need}.")
        changed = frozenset().union(*(writes(row) for i, row in enumerate(fn.rows) if i not in self.sites))
        for i, row in enumerate(fn.rows):
            if i not in self.sites and 18 in writes(row):
                raise Gap(i, row.tag, "call", f"in {fn.name}: word {i} ({row.tag}) writes X18. "
                                              "A function that keeps abi must leave X18 unchanged")
        self.keep = max([*(self.child(w).keep for w in self.steps),
                         max((r for r in changed if r < 18), default=-1) + 1])
        self.args, self.closed = {}, {}    # The arguments at each call, by the names that the proof uses.
        # One variable for the model of each callee.
        self.callees = tuple(dict.fromkeys(site.callee for site in fn.calls))
        self.model = {name: "child" if len(self.callees) == 1 else f"child{i}"
                      for i, name in enumerate(self.callees)}

    def child(self, word):
        return self.contracts[self.sites[word].callee]

    def path(self, name):
        return f"_root_.{self.root}.{self.layout}.{name}"

    @property
    def reaches(self):
        found = []
        for name in self.callees:
            for below in (*self.contracts[name].reaches, name):
                if below not in found:
                    found.append(below)
        return tuple(found)

    @property
    def branched(self):
        """True if the number of steps depends on the arguments, because a callee has a branch."""
        return any(self.child(w).branched for w in self.steps)

    def length(self, word, args):
        """The number of steps of the callee at this call, as the proof of the call names it. `args` gives the arguments."""
        child = self.child(word)
        return self.path(child.name) + (f".count {args(word)}" if child.branched else ".steps")

    def total(self, length):
        """The number of steps of the function. `length` gives the steps of the callee at a call."""
        return " + ".join([str(len(self.fn.rows)), *(f"({length(w)})" for w in self.steps)])

    @property
    def cost(self):
        """The number of steps, or how to compute it from the registers at the entry. A later call may depend on the
        result of an earlier one. There the callee's own computation stands for it, since the statement of the
        caller's theorem names no model but its own."""
        if not self.branched:
            return self.total(lambda w: self.child(w).cost)
        xs = list(self.interface.scalar_inputs.values())
        models = " ".join(f"({self.model[n]} : {self.contracts[n].interface.scalar_type})" for n in self.callees)
        raw = " ".join(f"{self.path(n)}.raw" for n in self.callees)
        definitions = []
        for w, found in self.given.items():
            for r, (lines, needed, value) in found.items():
                definitions.append(f"def argument{w}_{r} {models} ({known_call._binders(xs, needed)} : BitVec 64) : BitVec 64 :=\n"
                                   + indent("\n".join([*lines, value]), "  "))

        def given(w):
            return " ".join(f"(argument{w}_{r} {raw} {' '.join(xs)})" for r in self.given[w])
        count = self.total(lambda w: self.length(w, given) if self.child(w).branched else self.child(w).cost)
        definitions.append(f"/-- The number of steps, from the arguments. -/\ndef count ({' '.join(xs)} : BitVec 64) : Nat :=\n"
                           f"  {count}")
        return BranchCost("\n\n".join(definitions), f"count {_regs(self.interface, 's')}")

    def counted(self):
        """The proof that the steps of all parts are the steps of the statement. Each result `v` of a call is replaced
        by the callee's own computation, in the order of the calls."""
        if not self.branched:
            return "by rfl"
        names = " ".join(f"v{w}" for w in self.steps)
        facts = " ".join(f"raw{w}" for w in self.steps)
        premises = " → ".join(f"v{w} = {self.path(self.child(w).name)}.raw {self.closed[w]}" for w in self.steps)
        return (f"by\n    have closed : ∀ {names} : BitVec 64, {premises} →\n"
                f"        {self.total(lambda w: self.length(w, self.closed.get))} = steps s := by\n"
                f"      intro {names} {facts}\n" +
                "".join(f"      subst raw{w}\n" for w in self.steps) +
                f"      rfl\n    have total : {self.total(lambda w: self.length(w, self.args.get))} = steps s :=\n"
                f"      closed {names} {facts}\n    omega")

    def contract(self):
        return known_call.Contract(self.fn.name, self.interface, False, self.keep, self.branched,
                                   None if self.branched else self.cost, self.reaches)

    def linked(self, name):
        """The placement of a callee, with that of everything it reaches."""
        at = {below: f"l{i+1}" for i, below in enumerate(self.reaches)}
        below = self.contracts[name].reaches
        return at[name] if not below else "⟨" + ", ".join([at[name], *(at[x] for x in below)]) + "⟩"

    def known(self, w):
        """The callee's code agrees with its model at this call. A premise of `run`."""
        c, cn = self.child(w).interface, self.path(self.sites[w].callee)
        grant = _entry(cn + ".", "v") if c.frame else ""
        return (f"(known{w} : ∀ v, At E ({cn}.site img 0) v → v.regs.gpr[30] = site img {w+1} →\n      {grant}"
                f"{cn}.raw {_regs(c, 'v')} = {self.model[self.sites[w].callee]} {_regs(c, 'v')})")

    def certificate(self, w):
        """Why the certificate of the callee gives `known`."""
        name = self.sites[w].callee
        c, cn = self.contracts[name].interface, self.path(name)
        nested = f" {self.checked('code', name)}" if self.contracts[name].reaches else ""
        extra = " grant room" if c.frame else ""
        return (f"(fun v at' link{extra} => {cn}.known {self.model[name]}Cert {self.linked(name)} good det at'\n"
                f"      ({self.checked('away', w)}) (by have := good.low (site img {w+1}) _ (l.code {w+1} (by decide)); omega) link{extra}{nested})")

    @property
    def checks(self):
        """Facts about the image, in the order of the conjunction `Target`."""
        img = f"img.{self.fn.name}PC"
        return {
            **{("call", w): (f"Layout.callOK {img} listing {w} (img.{site.callee}PC + "
                             f"{self.path(site.callee)}.listing.entry) = true", "by decide +kernel")
               for w, site in self.sites.items()},
            **{("code", n): (f"{self.path(n)}.Target img", f"{self.path(n)}.inImage")
               for n in self.callees if self.contracts[n].reaches},
            **{("away", w): (f"{self.path(site.callee)}.Away img (site img {w+1})",
                             f"by unfold {self.path(site.callee)}.Away; decide +kernel")
               for w, site in self.sites.items()}}

    def checked(self, kind, key):
        i, n = list(self.checks).index((kind, key)), len(self.checks)
        return "target" + ".2" * i + (".1" if i < n - 1 else "")

    def reads(self, step, values, frame):
        """After a call only preserved registers and the result have a known value."""
        for r in sorted(step.reads - {31}):
            if r not in values and not (step.access and r >= 18):
                raise Gap(step.word, step.tag, "call", f"in {self.fn.name}: reads x{r}, which {self.unknown(r, frame)}")

    def unknown(self, reg, frame):
        """Why a register has no known value: the call that lost it, or nobody has set it."""
        if reg in frame.lost:
            return f"{self.sites[frame.lost[reg]].callee} may have changed"
        return "is neither an argument nor computed here"

    def cross(self, program, frame, i, model, values, last, read):
        """Lines that run the path up to call i, the call, and then describe the new snapshot.

        `i` counts the instructions on this path. It is the word itself if the function is straight-line.
        """
        word = self.words[i]
        site, child = self.sites[word], self.child(word)
        c, cn, f = child.interface, self.path(child.name), self.model[child.name]
        size, k = c.frame, frame.size - self.stack.depth[word]
        below, pre = k - size, frame.snaps[i]
        for r in c.inputs:
            if r not in values:
                raise _gap(self.fn, site, f"{child.name} reads x{r}, which {self.unknown(r, frame)}")
        g = pre + ".g" if i else "s.regs.gpr"
        given = " ".join(f"(entry{i}.regs.gpr[{r}])" for r in c.inputs)  # Lean reads x[i]'h as an argument only in brackets.
        args = " ".join(f"({values[r]})" for r in c.inputs)
        self.args[i] = args
        # The same, written out from the results of the calls before.
        between = [m for m in model if m[0] not in {f"v{w}" for w in self.steps}]
        self.closed[i] = " ".join("(" + "; ".join([*_live(between, values[r])[0], values[r]]) + ")" for r in c.inputs)
        if child.branched:
            self.given[i] = {r: (*_live(model, values[r]), values[r]) for r in c.inputs}
        lines = [*frame.segment(program, f"u{i},run{i},cur{i},snap{i},log{i}")]
        if frame.run:
            lines += [f"have run{i} := {frame.run}.append run{i}", f"have log{i} := {frame.log}.append log{i}"]
        lines += [f"have arg{i}_{r} : {g}[{r}] = {values[r]} := {read(i, r)}" for r in c.inputs]
        bottom = f"(bottom s + BitVec.ofNat 64 (16*{below // 16}))"
        grant = entry = ""
        if size:
            grant = (f" (KnownReturn.calleeGrant (j := {below // 16}) (m := {size}) grant e.walks (e.sp.trans sp{i}) rfl {SMALL})")
            entry = f" (KnownReturn.calleeEntry grant (e.sp.trans sp{i}) {SMALL} {SMALL} {SMALL})"
        scope = f" (KnownReturn.calleeScope low {SMALL})" if size else ""
        reach = f" {self.checked('code', child.name)}" if child.reaches else ""
        run = (f"({cn}.before" + (" (fun " + "_ " * len(c.inputs) + "=> rfl)" if not child.reaches else "")
               + f" {self.linked(child.name)} good det e.cursor{grant}{entry if child.reaches else ''}{scope}{reach})")
        steps = self.length(word, lambda _: args)
        # The callee counts its steps from the registers at its entry, which hold these arguments.
        counts = [] if not child.branched else [
            f"      have length : {cn}.steps v = {steps} := by",
            f"        change {cn}.count {' '.join(f'(v.regs.gpr[{r}])' for r in c.inputs)} = _",
            "        rw [" + ", ".join(f"(e.regs {r} {SMALL} {SMALL}).trans arg{i}_{r}" for r in c.inputs) + "]",
            "      rw [← length]"]
        lines += [
            f"obtain ⟨entry{i},dst{i},w{i},e{i},post{i},called{i},trace{i},at{i},snap{i},same{i},change{i}⟩ :=",
            f"  KnownReturn.call (scope := stackScope s) (b := {bottom}) (size := {size}) (n := {steps})",
            f"    (R := fun v => {cn}.Kept v ({cn}.raw {' '.join(f'(v.regs.gpr[{r}])' for r in c.inputs)}))",
            f"    l {self.linked(child.name).split(',')[0].strip('⟨')} {SMALL} good det {self.checked('call', word)} run{i} cur{i} snap{i}",
            "    (fun v e => by",
            f"      have low := KnownReturn.calleeBottom (j := {below // 16}) (m := {size}) (e.sp.trans sp{i}) rfl", *counts,
            f"      exact {run}.at low)",
            f"    (fun _ _ h => h.1 30 {SMALL} {SMALL})",
            f"have run{i} := run{i}.append called{i}", f"have log{i} := log{i}.append trace{i}",
            f"have next{i} : Layout.pc img.{self.fn.name}PC listing {word} + 4#64 = site img {word+1} := by",
            "  simp [Layout.pc, BitVec.add_assoc]",
            f"rw [next{i}] at at{i}"]
        for r in c.inputs:
            lines.append(f"have given{i}_{r} : entry{i}.regs.gpr[{r}] = {values[r]} := "
                         f"(e{i}.regs {r} {SMALL} {SMALL}).trans arg{i}_{r}")
        lines.append(f"let v{i} : BitVec 64 := {f} {args}")
        facts = grant.replace("e.", f"e{i}.") + entry.replace("e.", f"e{i}.")
        rewrite = ", ".join(f"given{i}_{r}" for r in c.inputs)
        lines += [
            f"have model{i} : {f} {given} = v{i} := by",
            f"  change {f} {given} = {f} {args}", f"  rw [{rewrite}]",
            f"have returned{i} : w{i}.g[{c.result}] = v{i} :=",
            f"  post{i}.2.trans ((known{word} entry{i} e{i}.cursor (e{i}.link.trans next{i}){facts}).trans model{i})",
            f"have kept{i} : ∀ j (hj : j < 31), {child.keep} ≤ j → j ≠ 30 → w{i}.g[j] = {g}[j] :=",
            f"  fun j hj hi ne => (post{i}.1 j hj hi).trans (e{i}.regs j hj ne)"]
        if self.branched:
            lines += [f"have raw{i} : v{i} = {cn}.raw {args} := by",
                      f"  have h := (known{word} entry{i} e{i}.cursor (e{i}.link.trans next{i}){facts}).trans model{i}",
                      f"  rw [{rewrite}] at h", "  exact h.symm"]
        model.append((f"v{i}", f"let v{i} : BitVec 64 := {f} {args}", args))
        # Everything the callee need not keep is now unknown, and X30 is the return address.
        for r in (*range(child.keep), 30):
            if r in values or r not in frame.lost:
                frame.lost[r] = site.word
            values.pop(r, None)
            last.pop(r, None)
        values[c.result] = f"v{i}"
        last[c.result] = i
        frame.lost.pop(c.result, None)
        lines += frame.resume(i, below, size)
        frame.run, frame.log = f"run{i}", f"log{i}"
        return lines


def _entry(name, state):
    return (f"ByteBudget E {state} ({name}bottom {state}) {name}abi.frame →\n"
            f"      ({name}abi.frame ≤ {state}.regs.SP_EL0.toNat ∧ {state}.regs.SP_EL0.toNat ≤ 2^55 ∧ "
            f"{state}.regs.SP_EL0.toNat % 16 = 0) → ")


def _regs(interface, state):
    return " ".join(f"{state}.regs.gpr[{r}]" for r in interface.inputs)


def kept(interface):
    return f"""/-- The registers at the RET: the preserved ones and the full result register. -/
abbrev Kept (s : State) (value : BitVec 64) (g : Vector (BitVec 64) 31) : Prop :=
  Same s g ∧ g[{interface.result}] = value
"""


def _known(interface, exact, calls):
    """Read the model of a certificate at a call. The caller's next instruction is hidden."""
    r, bits = interface.result, interface.result_bits
    value = (("  obtain ⟨_,regs,_⟩ := h\n  rw [regs]\n  exact Vector.getElem_setIfInBounds_self _") if exact else
             "  obtain ⟨g,V,⟨_,regs,_⟩,_,_,eq⟩ := h\n  rw [regs]\n  exact eq" if interface.frame else
             "  obtain ⟨g,⟨_,regs,_⟩,_,eq⟩ := h\n  rw [regs]\n  exact eq")
    linked = "Linked" if calls else "Loaded"
    grants = ("    (grant : ByteBudget E s (bottom s) abi.frame)\n    (room : abi.frame ≤ s.regs.SP_EL0.toNat ∧ "
              "s.regs.SP_EL0.toNat ≤ 2^55 ∧ s.regs.SP_EL0.toNat % 16 = 0)\n" if interface.frame else "")
    use = " (KnownReturn.budget grant) room" if interface.frame else ""
    own = (" (KnownReturn.budget grant)" + (" room" if calls else "") + " (fun _ h => h)") if interface.frame else ""
    unit = "" if calls else " (fun " + "_ " * len(interface.inputs) + "=> rfl)"
    placed = ("⟨" + ", ".join(f"KnownReturn.stopped l{i} a{i}" for i in range(calls + 1)) + "⟩" if calls
              else "KnownReturn.stopped l away")
    split = "".join(f"  obtain ⟨{','.join(x + str(i) for i in range(calls + 1))}⟩ := {h}\n"
                    for x, h in (("l", "l"), ("a", "away"))) if calls else ""
    first = "a0" if calls else "away"
    args = interface.model_args([f"s.regs.gpr[{x}]" for x in interface.inputs])
    left = project(f"raw {_regs(interface, 's')}", bits)
    lifted = narrowed("stopped.2", bits)
    target = " (target : Target img)" if calls else ""
    scope = "stackScope s" if interface.frame else "fun _ => False"
    return f"""theorem Done.value {{s u : State}} {{acc : BitVec {bits}}} (h : Done s acc u) :
    {project(f"u.regs.gpr[{r}]", bits)} = acc := by
{value}

theorem known {{img : Image}} {{f : {interface.scalar_type}}} (cert : Spec img abi f)
    {{plan : AccessPlan}} {{E : Env}} {{s : State}} {{next : BitVec 64}} (l : {linked} img plan E)
    (good : E.Safe) (det : CodeDet E.code) (start : At E (site img 0) s)
    (away : Away img next) (low : next.toNat < 2^55) (lr : s.regs.gpr[30] = next)
{grants}   {target} : {left} = f {args} := by
{split}  have placed : {linked} img plan (stopAt E next) := {placed}
  have safe := stopAt_safe good next
  have one := stopAt_det det next
  have entry := stopAt_at start (Layout.outside_ne {first} 0 (by decide))
  obtain ⟨u,run,_,stop,done⟩ := cert.2 plan (stopAt E next) s placed safe one entry{use} low lr
  have stopped := (before{unit} (scope := {scope}) placed safe one entry{own}{' target' if calls else ''}).registers
    good det low (fun _ h => (h.1 30 (by decide) (by decide)).trans lr) run stop
  exact ({lifted}).symm.trans (Done.value done)
"""


def _away(fn, names):
    """The return address lies outside every function that runs before it."""
    parts = [f"Layout.outside img.{fn.name}PC listing next = true",
             *(f"Layout.outside img.{n.rsplit('.', 1)[1]}PC {n}.listing next = true" for n in names)]
    return "def Away (img : Image) (next : BitVec 64) : Prop :=\n  " + " ∧\n    ".join(parts) + "\n"


def leaf(fn, interface, program, contract):
    """Facts about a callee without calls. Render them after its scalar proof."""
    if not scalar_path.covers(tuple(fn.rows), interface):
        raise Gap(0, "entry", "call", f"{fn.name} has other control flow than one `b.cond`, `cbz` or `cbnz`. A caller "
                                      "that continues after it is not supported yet")
    cost, before = scalar_path.reduction(fn.rows, interface, program, before=True)
    n = len(interface.inputs)
    count = []
    if contract.branched:
        expr = re.sub(r"s\.regs\.gpr\[(\d+)\]", lambda m: interface.scalar_inputs[int(m[1])], cost.expr)
        count = [f"/-- The number of steps, from the arguments. -/\ndef count ({' '.join(interface.scalar_inputs.values())} : "
                 f"BitVec 64) : Nat :=\n  {expr}\n"]
    return "\n".join([*count, kept(interface),
                      f"abbrev raw : {' → '.join(['BitVec 64'] * (n + 1))} := scalarValue\n", before,
                      _away(fn, ()), _known(interface, contract.exact, 0)])


def reduction(t, called):
    """Return (contract for further callers, Lean source of the statement and its proof)."""
    a = t.interface
    xs = list(a.scalar_inputs.values())
    frame = Slots(t.fn.rows, a.frame, t.stack)
    model, proof, needed, _ = scalar_path._reduce(t.program, a, 0, None, frame, calls=t)
    if any(".sp" in line for line in model):
        raise Gap(0, "entry", "model", f"in {t.fn.name}: the result depends on the address of the stack")
    fs = [t.model[name] for name in t.callees]
    typed = " ".join(f"({t.model[name]} : {t.contracts[name].interface.scalar_type})" for name in t.callees)
    implicit = typed.replace("(", "{").replace(")", "}")
    values, regs = " ".join(xs), _regs(a, "s")
    raw = replace(a, input_bits=(64,) * len(a.inputs), result_bits=64)
    scalar_path._finish(t.fn.rows, raw, t.program, 0, proof, "rfl", t.counted(), frame, before=True, calls=t)
    spec = statement(t.fn.rows, a, steps=t.cost, keep=t.keep)
    target = """/-- Every call reaches the entry of its callee, and returns outside the code that ran. -/
def Target (img : Image) : Prop :=
  """ + " ∧\n  ".join(claim for claim, _ in t.checks.values()) + f"""

theorem inImage : Target image :=
  ⟨{", ".join(proof for _, proof in t.checks.values())}⟩"""
    names = [f"l{i+1}" for i in range(len(t.reaches))]

    hypotheses = "\n    ".join(t.known(w) for w in t.steps)
    entry = ("(grant : ByteBudget E s (bottom s) abi.frame)\n    (room : abi.frame ≤ s.regs.SP_EL0.toNat ∧ "
             "s.regs.SP_EL0.toNat ≤ 2^55 ∧ s.regs.SP_EL0.toNat % 16 = 0)")
    body = bounded(indent("\n".join([*(f"let {x} := s.regs.gpr[{r}]" for r, x in a.scalar_inputs.items()),
                                    f"let f := scalarValue {' '.join(fs)}", *proof]), "  "))
    cycles = "(steps s)" if t.branched else "steps"
    common = f"""{{img : Image}} {{plan : AccessPlan}} {{E : Env}} {{s : State}}"""
    run = f"""/-- The whole body, for any functions that agree with the callees at their calls. -/
theorem run {common}
    {implicit} (linked : Linked img plan E) (good : E.Safe) (det : CodeDet E.code)
    (start : At E (site img 0) s) {entry}
    {hypotheses}
    (target : Target img) :
    KnownReturn.Stops plan E (stackScope s) {cycles} s (bottom s) abi.frame
      (Kept s (scalarValue {' '.join(fs)} {regs})) := by
  obtain ⟨{','.join(['l', *names])}⟩ := linked
{body}
"""
    certs = "\n    ".join(f"({t.model[n]}Cert : {t.path(n)}.Spec img {t.path(n)}.abi {t.model[n]} := by "
                          f"exact {known_call.certificate(t, n)})" for n in t.callees)
    actual = project(f"scalarValue {' '.join(fs)} {values}", a.result_bits)
    result = narrowed("val", a.result_bits)
    prove = f"""/-- The certificates of the callees are found by name. Their models replace
{', '.join(f'`{f}`' for f in fs)} in the value goal. -/
theorem prove (img : Image) (shape : {a.shape}) (f : {a.scalar_type}) {implicit}
    (fit : shape = abi) (value : ∀ {values}, {actual} = f {a.model_args(xs)})
    {certs}
    (target : Target img := by exact {t.path(t.fn.name)}.inImage) : Spec img shape f := by
  refine ⟨fit, ?_⟩
  intro plan E s linked good det start grant room low lr
  have stops := run linked good det start grant room
""" + "".join(f"    (by obtain ⟨{','.join(['l', *names])}⟩ := linked; exact {t.certificate(w)})\n" for w in t.steps) + f"""    target
  obtain ⟨dst,g,V,path,log,pc,after,effect,same,val⟩ := stops.finish good det low
    (fun _ h => (h.1 30 (by decide) (by decide)).trans lr)
  exact ⟨dst,path,log,pc,g,V,after,same,effect,{result}.trans (value {regs})⟩
"""
    definition = (f"def scalarValue {typed} ({known_call._binders(xs, needed)} : BitVec 64) : BitVec 64 :=\n"
                  + indent("\n".join(model), "  "))
    pieces = [definition, known_call.linked_definition(t), spec, known_call._plan(t), target,
              kept(a), run, prove]
    if called:
        rfls = " ".join("(fun _ _ _" + (" _ _" if t.child(w).interface.frame else "") + " => rfl)" for w in t.steps)
        pieces += [f"abbrev raw : {' → '.join(['BitVec 64'] * (len(xs) + 1))} :=\n  scalarValue "
                   + " ".join(f"{t.path(n)}.raw" for n in t.callees),
                   f"""theorem before {common} {{scope : BitVec 64 → Prop}}
    (linked : Linked img plan E) (good : E.Safe) (det : CodeDet E.code)
    (start : At E (site img 0) s) {entry}
    (sub : ∀ q, stackScope s q → scope q) (target : Target img) :
    KnownReturn.Stops plan E scope {cycles} s
      (s.regs.SP_EL0 - BitVec.ofNat 64 abi.frame) abi.frame (Kept s (raw {regs})) :=
  (run linked good det start grant room {rfls} target).widen sub""",
                   _away(t.fn, [t.path(n) for n in t.reaches]), _known(a, False, len(t.reaches))]
    return t.contract(), "\n\n".join(x.rstrip() for x in pieces) + "\n"

