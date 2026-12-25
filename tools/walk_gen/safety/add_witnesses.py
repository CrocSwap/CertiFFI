# SPDX-License-Identifier: Apache-2.0
"""Exercise an actual forward dependence, disjoint addition and the empty path."""
from .linked import _ident
from .witnesses import _image, _locations, _payload


def _each(n, proofs):
    if not n:
        return "    cases hi"
    cases = " ∨ ".join(f"i = {j}" for j in range(n))
    patterns = " | ".join("rfl" for _ in range(n))
    return (f"    have casesEq : {cases} := by change i < {n} at hi; omega\n"
            f"    rcases casesEq with {patterns}\n" +
            "\n".join("    · exact " + proofs(j) for j in range(n)))


def _case(fn, abi, layout, dst, src, kind, xs, ys):
    n = len(xs)
    size = n * 4
    def read(base, j, value):
        return (f"Platform.Linked.readElement (d := args) mapping {fn.pc} {base+4*j} 4 {value} "
                "rfl (by decide +kernel) (by decide +kernel)")
    left = _each(n, lambda j: "(" + read(dst, j, xs[j]) + ").bytes")
    right = _each(n, lambda j: f"⟨{ys[j]}, {read(src, j, ys[j])}⟩")
    write = _each(n, lambda j:
                  f"Platform.Linked.Mapping.outputWindow (d := args) {fn.pc}#64 writable "
                  f"{dst+4*j} 4 (by decide) (by decide)")
    checks = ""
    if n:
        checks = f"""theorem writable : mapping.outputOK {dst} {size} = true := by decide +kernel
"""
    if n:
        indices = "".join(f", .inr ⟨{j}, by decide⟩" for j in range(n-1))
        selectors = f"[.inl {ys[0]}{indices}]"
        proof = f"""by
  have first : StoreLoop.read32 (WordLoop.initial start).V (WordLoop.source start) =
      some {ys[0]} := StoreLoop.read32_of_view ({read(src, 0, ys[0])}).bytes
  change ([.inl ((StoreLoop.read32 (WordLoop.initial start).V
    (WordLoop.source start)).getD 0){indices}] : List (StoreLoop.Source32 req.length)) = selectors
  rw [first] <;>
    rfl"""
    else:
        selectors, proof = "[]", "rfl"
    expected = {"empty": "[]", "one": "[9]", "overlap": "[3, 6, 10]"}[kind]
    domain = "(xs : List (BitVec 32)) → List (StoreLoop.Source32 xs.length) → List (BitVec 32)"
    return f"""namespace {kind}Case
abbrev args : SynCore.Input :=
  ⟨page, ((((Vector.replicate 31 0).setIfInBounds {abi.target} {dst}).setIfInBounds
    {abi.source} {src}).setIfInBounds {abi.length} {n}).setIfInBounds 30 stopPC, 0x2000, false, 2#2⟩
abbrev start := @Platform.Linked.state args mapping {fn.pc}#64
abbrev req : WordLoop.Request := {xs}
abbrev selectors : List (StoreLoop.Source32 req.length) := {selectors}
abbrev machine := Platform.Linked.outputEnv page sites stopPC {dst} {size}

theorem safe : machine.Safe := by
  apply Platform.Linked.outputSafe checked (by decide)
  intro i hi
  have := separated i hi
  omega

theorem entered : At machine (site image 0) start :=
  Platform.Linked.initialAt (d := args) (i := {fn.pc}) rfl checked (by decide +kernel)

{checks}theorem grant : WordLoop.Input machine start req := by
  have reads : ∀ i < req.length, ∃ d, ReadOK start (WordLoop.initial start).V
      (StoreLoop.wordAt (WordLoop.source start) i) 4 d := by
    intro i hi
{right}
  refine ⟨rfl, by change {dst} + {size} ≤ 2^55; decide, by change {src} + {size} ≤ 2^55; decide,
    rfl, rfl, ?_, ?_, reads, ?_⟩
  · intro i hi
{left}
  · intro j hj
    obtain ⟨d,h⟩ := reads (j / 4) (by omega)
    have byte := h.bytes (j % 4) (by omega)
    rw [StoreLoop.wordAt, BitVec.add_assoc, ← BitVec.ofNat_add, Nat.div_add_mod] at byte
    rw [byte]
    rfl
  · intro i hi
{write}

/-- What `Spec` gives to the model. `Result` keeps this form, because acceptance compares it with `Spec`. -/
abbrev given := StoreLoop.selectors (WordLoop.initial start).V (WordLoop.dest start) (WordLoop.source start) req.length

theorem selected : given = selectors := {proof}

theorem forward : StoreLoop.forward32 req selectors = {expected} := by decide +kernel

def Result {{model : {domain}}} (_ : Spec image abi model) : Prop :=
  ∃ dst, Run machine (WordLoop.cost req) start dst ∧
    Recorded accessPlan machine (WordLoop.dataScope start req) (WordLoop.cost req) start dst ∧
    dst.regs._PC = machine.ret ∧
    ∃ g V, atState start g start.regs.SP_EL0 none V dst ∧ WordLoop.Same start g ∧
      StoreLoop.WordOutput (WordLoop.initial start).V V (WordLoop.dest start) 4 req.length
        (model req given)

theorem concrete_run {{model : {domain}}} (h : Spec image abi model) :
    Result h :=
  h.2 accessPlan machine start req (loaded link) safe (Platform.Linked.det checked)
    entered grant (by decide +kernel) rfl

theorem witnessed : Result _root_.{layout}.{fn.name}.certified :=
  concrete_run _root_.{layout}.{fn.name}.certified

end {kind}Case
"""


def emit(fn, abi, namespace, layout, *, author_namespace=""):
    for component in (*namespace.split("."), layout, fn.name):
        _ident(component)
    if author_namespace:
        for component in author_namespace.split("."):
            _ident(component)
    owner = f"{author_namespace}.{layout}" if author_namespace else layout
    sites, chunks = _image({fn.name: fn})
    base, src, stop = _locations(sites)
    dst = base + 4
    chunks += (f"\n  if {base} ≤ i ∧ i < {base+16} then "
               f"part [1, 2, 3, 4] (i - {base}) else")
    cases = "\n".join(_case(fn, abi, owner, dst, a, kind, xs, ys) for a, kind, xs, ys in (
        (src, "empty", [], []), (src, "one", [2], [7]),
        (base, "overlap", [2, 3, 4], [1, 2, 3])))
    return f"""namespace {namespace}.Concrete
open CertiFFI.Card.Entry CertiFFI.Card.Entry.CallSafety
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep
open CertiFFI.Card.Walk.CalleeFrame CertiFFI.Card.Rules.Release.Export
open IsaWitness.Std IsaWitness.Std.Cycle
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

{_payload(sites, chunks, src)}def mapping := Platform.Linked.mappingFor sites {src} [{base // 4096}]
abbrev stopPC := {stop:#x}#64
theorem checked : Platform.Linked.valid mapping page sites stopPC = true := by decide +kernel
theorem separated : ∀ i ∈ sites, i + 4 ≤ {dst} ∨ {dst} + 12 ≤ i := by
  have ok : (sites.all fun i => decide (i + 4 ≤ {dst} ∨ {dst} + 12 ≤ i)) = true := by
    decide +kernel
  simpa only [List.all_eq_true, decide_eq_true_eq] using ok

namespace {fn.name}
open _root_.{namespace}.{layout}.{fn.name}
theorem link : ∀ i < listing.count, (Platform.Linked.imageEnv page sites stopPC).code
    (site image i) (listing.words i) :=
  Platform.Linked.links (by decide +kernel)

{cases}
end {fn.name}
end {namespace}.Concrete
"""
