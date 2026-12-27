/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Rules.Std.MemModel.Interface.RunMT

/-!
# Thin Foundational Interface for Exclusives and Atomics in N-Thread Runs (Lane CO, stage C2)

Definitions ONLY (zero proofs, zero tactics, chip-agnostic per D1629; Rule 7).

`LDXR`/`STXR` are two instructions, hence two cycle steps; the per-cycle bridge (`Bridge.Exec`,
`lxsxB`) only pairs exclusive bytes inside ONE cycle log, so `RealizesRunMT` has no
load-exclusive/store-exclusive pair across cycles. This module adds the run-level pairing:

* `runLxsxMT R thr`: an exclusive read byte of a cycle of thread `t` paired with a LATER
  exclusive write byte of another cycle of the same thread `t` to the same address, with no
  exclusive access of `t` in a third cycle between them. A failed `STXR` logs no write (Sail:
  `AArch64.ExclusiveMonitorsPass` false skips the store), so it creates no pair; a `CLREX` or
  an intervening `LDXR` between the pair makes the Sail store fail, so it creates none either.
  A store-exclusive to a different address than its load-exclusive pairs no byte (fewer `rmw`
  edges: a weaker premise).
* `RealizesRunMTX`: `RealizesRunMT` with `rmw` and `lxsx` extended by `runLxsxMT` (as herd7
  builds `rmw = lxsx | amo` for candidate executions). LSE atomics (`CAS`/`LDADD`/`SWP`/...)
  are single instructions: their read/write bytes are already intra-cycle `amo` (`rmwB`).
* `ConformsRunMTX`: the weak-memory C2 premise over `RealizesRunMTX`.
* `NoPoInterveningWrite v ex r w`: no write of the same thread to `r`'s location lies strictly
  between `r` and `w` in `po`. This is the side condition under which `aarch64.cat`'s `atomic`
  axiom (`aarch64.cat:177`, whose exception is the internal bypass `fri; [Exp & W]; coi`) means
  "no write at all intervenes in `co` between the read's source and the write".
-/

open IsaWitness.Std.MemModel.Conformance (HwRunTrace)
namespace CertiFFI.Card.Rules.Std.MemModel.Conformance
open IsaWitness.Std.MemModel IsaWitness.Std.MemModel.Conformance

set_option autoImplicit false
@[expose] public section

/-- Run-level load-exclusive/store-exclusive byte pairs of an N-thread run. -/
def runLxsxMT (R : HwRunTrace) (thr : Nat → Nat) : Rel (RunEv R) := fun a b =>
  (runBaseEvMT R thr a).isR = true ∧ (runBaseEvMT R thr a).isExclusive = true ∧
  (runBaseEvMT R thr b).isW = true ∧ (runBaseEvMT R thr b).isExclusive = true ∧
  (runBaseEvMT R thr a).loc = (runBaseEvMT R thr b).loc ∧
  runPoMT R thr a b ∧ a.stepIdx ≠ b.stepIdx ∧
  ∀ c : RunEv R, runPoMT R thr a c → runPoMT R thr c b →
    (runBaseEvMT R thr c).isExclusive = true →
      c.stepIdx = a.stepIdx ∨ c.stepIdx = b.stepIdx

/-- N-thread realisation with run-level exclusive pairs: `RealizesRunMT` except that `rmw` and
`lxsx` also contain `runLxsxMT R thr`. -/
def RealizesRunMTX (v : Variant) (R : HwRunTrace) (thr : Nat → Nat)
    (ex : CandidateExec (RunEv R)) : Prop :=
  ex.ev = runBaseEvMT R thr ∧
  ex.po = runPoMT R thr ∧
  ex.rmw = rUnion (liftCycleRel R (fun tr => tr.base.rmw)) (runLxsxMT R thr) ∧
  ex.amo = liftCycleRel R (fun tr => tr.base.amo) ∧
  ex.lxsx = rUnion (liftCycleRel R (fun tr => tr.base.lxsx)) (runLxsxMT R thr) ∧
  ex.sm = liftCycleRel R (fun tr => tr.base.sm) ∧
  ex.iicoData = liftCycleRel R (fun tr => tr.base.iicoData) ∧
  ex.iicoCtrl = liftCycleRel R (fun tr => tr.base.iicoCtrl) ∧
  ex.iicoOrder = liftCycleRel R (fun tr => tr.base.iicoOrder) ∧
  (∀ w r, ex.rf w r → (ex.ev w).val = (ex.ev r).val) ∧
  (∀ r, ex.R r → ∃ w, ex.rf w r) ∧
  (∀ a b, ex.co a b → (ex.ev b).tid.isSome = true) ∧
  ex.WellFormed v

/-- N-thread weak-memory C2 conformance with run-level exclusive pairs (named premise). -/
def ConformsRunMTX (C : ChipMemConfig) (ExecutesRunMT : HwRunTraceMT → Prop) : Prop :=
  ∀ R : HwRunTraceMT, ExecutesRunMT R →
    ∃ ex : CandidateExec (RunEv R.run),
      RealizesRunMTX C.variant R.run R.thr ex ∧ Cat.Consistent C.variant ex

/-- No same-location write lies strictly between `r` and `w` in program order. -/
def NoPoInterveningWrite {E : Type} (v : Variant) (ex : CandidateExec E) (r w : E) : Prop :=
  ∀ c : E, ex.po r c → ex.po c w → ex.W c → ¬ ex.locRel v r c

end
end CertiFFI.Card.Rules.Std.MemModel.Conformance
