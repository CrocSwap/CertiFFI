# SPDX-License-Identifier: Apache-2.0
"""A scalar function that ends in a direct branch to another certified function.

The path up to the branch is composed like any scalar path. X30 still holds the
return address of the caller, so the callee's public contract applies at the
target. In the value goal the callee appears as the model of its certificate.
"""
from dataclasses import dataclass, replace
import re
from textwrap import indent

from ..encodings import decode
from . import scalar_blocks, scalar_path
from .compose import ENCODINGS, Gap, compose
from .scalar_frame import compose_inputs
from .transfer import writes
from .typed_spec import exact_scalar, preserve_from, project

RET = decode("tail", 0, 0xD65F03C0, ENCODINGS)
LIBRARY = "CertiFFI.Card.Entry.CallSafety.KnownCall"


@dataclass(frozen=True)
class Contract:
    """What a caller needs to know about one function of the image."""
    name: str
    interface: object
    exact: bool        # Its Done is a snapshot that changes the result only.
    keep: int          # First register that survives the function and all it calls.
    branched: bool     # The step count depends on the entry registers.
    cost: str          # Lean expression over s.regs.gpr[r].
    reaches: tuple     # All functions below it, callees first, without itself.
    tail: bool = False # It ends in a branch, so its last RET is in another function.


def call(fn):
    """The single supported call of a function, or None."""
    if not fn.calls:
        return None
    first = fn.calls[0]

    def gap(site, reason):
        return Gap(site.word, site.tag, "call", f"in {fn.name}: {reason}")
    for site in fn.calls:
        if not site.tail:
            raise gap(site, f"the function calls {site.callee} with bl, and the tool did not choose a proof for "
                            "this call. "
                            "This is a fault of the tool, not of your file. Report this to the tool owner")
    if len(fn.calls) > 1 or first.word != len(fn.rows) - 1 or any(r.flow != "next" for r in fn.rows[:-1]):
        raise gap(first, f"the branch to {first.callee} must be the only exit of a straight-line function")
    return first


def planned(fn):
    """The rows used to plan the path. RET stands for the branch, which has its own proof."""
    return fn.rows if call(fn) is None else (*fn.rows[:-1], RET)


def plan(fn, interface):
    rows = planned(fn)
    inputs = compose_inputs(rows, interface)
    if fn.calls or scalar_path.covers(rows, interface):
        return compose(rows, inputs=inputs)
    return scalar_blocks.program(rows, inputs)


def refuse_frames(fn, interfaces):
    """No proof yet relates the frames of a caller and its callee."""
    site = call(fn)
    for name in (fn.name, site.callee):
        frame = getattr(interfaces[name], "frame", 0)
        if frame:
            raise Gap(site.word, site.tag, "call", f"in {fn.name}: {name} declares frame {frame}. "
                      "A final branch to or from a function with a stack frame is not supported yet. "
                      "Some calls with bl can be certified. With GCC or Clang, -fno-optimize-sibling-calls can help")


def _qualify(prefix, expr):
    return re.sub(r"(?<![\w.])(branchTaken|arg\d+|steps\d+)\b", rf"{prefix}.\1", expr)


def _at(expr, state):
    return re.sub(r"\bs\.regs\.gpr\b", f"{state}.regs.gpr", expr)


def leaf(fn, interface, cost):
    """Contract of a scalar function without calls. `cost` comes from scalar.reduction."""
    return Contract(fn.name, interface, exact_scalar(fn.rows, interface), preserve_from(fn.rows, interface.frame),
                    cost is not None, str(len(fn.rows)) if cost is None else cost.expr, ())


def _binders(names, used):
    return " ".join(x if x in used else "_" + x for x in names)


@dataclass(frozen=True)
class Tail:
    fn: object
    interface: object
    child: Contract
    root: str          # Namespace of the layout.
    layout: str
    program: object
    author: str = ""   # Namespace around the author's text.

    def __post_init__(self):
        a, c = self.interface, self.child.interface
        site = call(self.fn)

        def gap(reason):
            raise Gap(site.word, site.tag, "call", f"in {self.fn.name}: {reason}")
        refuse_frames(self.fn, {self.fn.name: a, site.callee: c})
        if a.result != c.result:
            gap(f"{site.callee} returns in x{c.result}, but this function declares x{a.result}")
        if c.result_bits < a.result_bits:
            gap(f"{site.callee} defines only the low {c.result_bits} bits of x{c.result}. "
                f"Declare returns U{c.result_bits} @ x{c.result}")
        try:
            preserve_from(self.fn.rows[:-1])
        except ValueError as exc:
            gap(exc)
        known = set(a.scalar_inputs).union(*(writes(r) for r in self.fn.rows[:-1]))
        for r in c.inputs:
            if r not in known:
                gap(f"{site.callee} reads x{r}, which is neither an argument nor computed here")

    @property
    def child_name(self):
        return f"{self.root}.{self.layout}.{self.child.name}"

    @property
    def reaches(self):
        return (*(n for n in self.child.reaches if n != self.child.name), self.child.name)

    @property
    def keep(self):
        return max(self.child.keep, preserve_from(self.fn.rows[:-1]))

    def contract(self, cost):
        return Contract(self.fn.name, self.interface, False, self.keep, self.child.branched, cost, self.reaches, True)


def certificate(t, name):
    """The full name of a callee's certificate in the author's file."""
    return "_root_." + ".".join([*filter(None, [t.author]), t.layout, name, "certified"])


def linked_definition(t):
    """The premise about the code: this function and every function it reaches."""
    loaded = " ∧\n    ".join(["Loaded img plan E", *(f"_root_.{t.root}.{t.layout}.{n}.Loaded img plan E"
                                                      for n in t.reaches)])
    return f"""/-- The code of this function and of every function it reaches. -/
def Linked (img : Image) (plan : AccessPlan) (E : Env) : Prop :=
    {loaded}
"""


def _spec(t, cost):
    """The same statement as typed_spec.emit, with the code of every reached function loaded."""
    a = t.interface
    inputs = [f"s.regs.gpr[{r}]" for r in a.inputs]
    shape = (f"{list(a.inputs)}, {a.result}, 0" if a.extra_inputs else f"{a.input}, none, {a.result}, 0")
    cycles = "(steps s)" if t.child.branched else "steps"
    binder = " (s : State)" if t.child.branched else ""
    return cycles, f"""def abi : {a.shape} := ⟨{shape}⟩

abbrev steps{binder} : Nat := {cost}

{linked_definition(t)}
def Same (s : State) (g : Vector (BitVec 64) 31) : Prop :=
  ∀ j (hj : j < 31), {t.keep} ≤ j → g[j] = s.regs.gpr[j]

def Done (s : State) (acc : BitVec {a.result_bits}) (u : State) : Prop :=
  ∃ g : Vector (BitVec 64) 31, atState s g s.regs.SP_EL0 none (initial s).V u ∧
    Same s g ∧ {project(f"g[{a.result}]", a.result_bits)} = acc

def Spec (img : Image) (shape : {a.shape}) (f : {a.scalar_type}) : Prop :=
  shape = abi ∧ ∀ (plan : AccessPlan) (E : Env) (s : State),
    Linked img plan E → E.Safe → CodeDet E.code → At E (site img 0) s →
    E.ret.toNat < 2^55 → s.regs.gpr[30] = E.ret →
    ∃ dst, Run E {cycles} s dst ∧ Recorded plan E (fun _ => False) {cycles} s dst ∧
      dst.regs._PC = E.ret ∧ Done s (f {a.model_args(inputs)}) dst
"""


def _plan(t):
    """One access plan for all the code, used by the concrete examples."""
    names = [f"_root_.{t.root}.{t.layout}.{n}" for n in t.reaches]
    parts = ["accessPlan", *(f"{n}.accessPlan" for n in names)]
    joint = parts[-1]
    for p in reversed(parts[:-1]):
        joint = f"(KnownCall.both {p} {joint})"
    hyps = "\n    ".join(f"(h{i} : ∀ i < {n}.listing.count, E.code ({n}.site image i) ({n}.listing.words i))"
                         for i, n in enumerate(["", *names]) if i)
    proofs = []
    for i, n in enumerate(["", *names]):
        prefix = n + "." if n else ""
        proof = f"({prefix}loaded h{i})"
        if i < len(names):
            proof = f"(KnownCall.first {proof})"
        for _ in range(i):
            proof = f"(KnownCall.later {proof} (by decide +kernel))"
        proofs.append(proof)
    return f"""def jointPlan : AccessPlan := {joint}

theorem linked {{E : Env}}
    (h0 : ∀ i < listing.count, E.code (site image i) (listing.words i))
    {hyps} : Linked image jointPlan E :=
  ⟨{", ".join(proofs)}⟩
"""


def reduction(t):
    """Return (contract for further callers, Lean source of the statement and its proof)."""
    a, child, program = t.interface, t.child, t.program
    c = child.interface
    cn = f"_root_.{t.child_name}"
    n = len(t.fn.rows) - 1
    path, = program.paths
    xs = list(a.scalar_inputs.values())
    model, proof, needed, values = scalar_path._reduce(program, a, 0, None, outputs=c.inputs)
    word = call(t.fn).word
    g = "child"  # A symbol name could clash with a proof variable.
    args = " ".join(project(values[r], w) if w < 64 else f"({values[r]})"
                    for r, w in zip(c.inputs, c.input_bits, strict=True))
    value = f"{g} {args}"
    if a.result_bits < c.result_bits:
        value = f"({value}).extractLsb' 0 {a.result_bits}"
    definitions = [f"def scalarValue ({g} : {c.scalar_type}) ({_binders(xs, needed)} : BitVec 64) : "
                   f"BitVec {a.result_bits} :=\n" + indent("\n".join([*model, value]), "  ")]
    regs = " ".join(f"s.regs.gpr[{r}]" for r in a.inputs)
    cost = f"{n + 1} + ({child.cost})"
    if child.branched:
        def argument(m):
            r = int(m[1])
            return f"(arg{r} {regs})"
        for r in c.inputs:
            live, used = scalar_path._live([(ln.split()[1], ln, ln) for ln in model], values[r])
            definitions.append(f"def arg{r} ({_binders(xs, used)} : BitVec 64) : BitVec 64 :=\n"
                               + indent("\n".join([*live, values[r]]), "  "))
        cost = f"{n + 1} + (" + re.sub(r"s\.regs\.gpr\[(\d+)\]", argument, _qualify(cn, child.cost)) + ")"
    cycles, spec = _spec(t, cost)
    # The count may depend on some of the arguments only.
    counted = [r for r in c.inputs if f"s.regs.gpr[{r}]" in child.cost]
    out = "(path0.out img (initial s))"
    names = [f"l{i}" for i in range(len(t.reaches) + 1)]
    below = {name: f"l{i+1}" for i, name in enumerate(t.reaches)}
    given = ([below[child.name]] if not child.reaches else
             ["⟨" + ", ".join([below[child.name], *(below[x] for x in child.reaches)]) + "⟩"])[0]
    entry = below[child.name]
    writes_ = ", ".join([f"write{i}" for i in reversed(range(n))] + ["Vector.getElem_setIfInBounds_ne"])
    snap = scalar_path._snap(0, path.words, n) + ".g" if n else "s.regs.gpr"
    done = ("⟨_, done, fun j hj hi => Vector.getElem_setIfInBounds_ne _ (by omega), "
            f"Vector.getElem_setIfInBounds_self _⟩" if child.exact else "done")
    final = f"congrArg (fun z => {project('z', a.result_bits)}) " if a.result_bits < c.result_bits else ""
    if a.result_bits < c.result_bits < 64:
        # The low bits of the low bits of a register are its low bits.
        final = f"(BitVec.extractLsb'_extractLsb'_of_le (by decide)).symm.trans <| {final}"
    body = [
        "obtain ⟨u,pathRun,cursor,snap,log⟩ :=",
        "  path0.body l0 good det s (fun _ => False) (initial s) s start (startSnap s)",
        *(f"let {x} := s.regs.gpr[{r}]" for r, x in a.scalar_inputs.items()), *proof,
        f"have same : ∀ j (hj : j < 31), {t.keep} ≤ j → {out}.g[j] = s.regs.gpr[j] := by",
        "  intro j hj hi", f"  change {snap}[j] = s.regs.gpr[j]",
        f"  simp (disch := omega) only [{writes_}]" if n else "  rfl",
        f"obtain ⟨v,branch,taken,atChild,after⟩ := KnownCall.tail (scope := fun _ => False) l0 {entry} (by decide)",
        "  good det target cursor snap",
        f"have regs : v.regs.gpr = {out}.g := after.2.1",
        "have link : v.regs.gpr[30] = E.ret := by",
        "  rw [regs]", "  exact (same 30 (by decide) (by decide)).trans lr",
        f"obtain ⟨dst,run,trace,stop,done⟩ := callee.2 plan E v {given} good det atChild low link",
        *(f"have value{r} : v.regs.gpr[{r}] = {values[r]} := by\n  rw [regs]\n  exact answer{r}" for r in c.inputs),
        f"have cost : {n} + 1 + {cn}.steps{' v' if child.branched else ''} = {cycles.replace('(', '').replace(')', '')} := by",
        *([f"  change {n} + 1 + ({_at(_qualify(cn, child.cost), 'v')}) = _",
           *(["  rw [" + ", ".join(f"value{r}" for r in counted) + "]"] if counted else []), "  rfl"]
          if child.branched else ["  rfl"]),
        f"obtain ⟨g,final,kept,result⟩ : ∃ g : Vector (BitVec 64) 31,",
        "    atState v g v.regs.SP_EL0 none (initial v).V dst ∧",
        f"    (∀ j (hj : j < 31), {child.keep} ≤ j → g[j] = v.regs.gpr[j]) ∧",
        f"    {project(f'g[{c.result}]', c.result_bits)} = {g} "
        + " ".join(project(f"v.regs.gpr[{r}]", w) for r, w in zip(c.inputs, c.input_bits, strict=True)) + " :=",
        f"  {done}",
        "rw [" + ", ".join(f"value{r}" for r in c.inputs) + "] at result",
        "rw [← cost]",
        "refine ⟨dst, (pathRun.append branch).append run, (log.append taken).append trace, stop, g,",
        "  KnownCall.lift after rfl rfl final, ?_, ?_⟩",
        "· intro j hj hi",
        f"  exact (kept j hj (by omega)).trans ((congrArg (fun r : Vector (BitVec 64) 31 => r[j]) regs).trans (same j hj hi))",
        f"· exact ({final}result).trans (value {' '.join(xs)})"]
    theorem = f"""/-- The branch reaches the entry of {child.name} in this image. -/
def Target (img : Image) : Prop :=
  KnownCall.tailOK img.{t.fn.name}PC listing {word} ({cn}.site img 0) = true

theorem inImage : Target image := by unfold Target; decide +kernel

/-- The last two arguments are found by name. The first is the certificate of the callee,
whose model replaces `{g}` in the value goal. -/
theorem prove (img : Image) (shape : {a.shape}) (f : {a.scalar_type}) {{{g} : {c.scalar_type}}}
    (fit : shape = abi) (value : ∀ {' '.join(xs)}, scalarValue {g} {' '.join(xs)} = f {a.model_args(xs)})
    (callee : {cn}.Spec img {cn}.abi {g} := by exact {certificate(t, child.name)})
    (target : Target img := by exact _root_.{t.root}.{t.layout}.{t.fn.name}.inImage) : Spec img shape f := by
  refine ⟨fit, ?_⟩
  intro plan E s linked good det start low lr
  obtain ⟨{','.join(names)}⟩ := linked
"""
    source = "\n\n".join([*definitions, spec, _plan(t), theorem + indent("\n".join(body), "  ")]) + "\n"
    return t.contract(cost), source
