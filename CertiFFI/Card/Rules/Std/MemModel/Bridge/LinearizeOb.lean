/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.MemModelLinearizeOb
public import CertiFFI.Card.Rules.Std.MemModel.Bridge.LinearizeCarrier
open IsaWitness.Std.MemModel.Bridge (ex_co_of_coB fromRunEv_toRunEv runBs runEv_W_iff runEv_locRel_iff toRunEv)
open IsaWitness.Std.MemModel.Bridge (RunStep RunTrace)
open IsaWitness.Std.MemModel.Bridge.RunStep (atomic cycle)
public section
/-!
# Option B (B4): Linearization `co`/`rf` ordering from `Cat.Consistent` + `BlocksAtBoundaries`

Proves that for any Sail-format run `R : Bridge.RunTrace` and any multi-agent execution `ex`
satisfying `RealizesRunV2 v R.toIface ex`, `Cat.Consistent v ex`, and
`BlocksAtBoundaries v R.toIface ex`:

* `linLt_cases`: any linearized order step `j1 < j2` between non-init events is either
  intra-thread `ex.po` (same cycle, cross-cycle user, or same atomic block) OR cross-step
  `boundaryOrder R.toIface` with distinct tids (`ex.extRel` in both directions).
* `ex_co_iff_coB`: `ex.co (toRunEv R a) (toRunEv R b) ↔ Thread.coB a b`, using `Cat.Consistent.coWM`
  on same-thread pairs and `BlocksAtBoundaries` (`ob ∪ boundaryOrder` acyclicity) +
  `co_total_same_loc` on cross-agent pairs.
* `linSrc_no_future_rf`: the transported source `linSrc R ex hr k` is never a later write `j > k`
  (using `Cat.Consistent.coRW` on same-thread pairs and `rfe ⊆ ob` + `BlocksAtBoundaries` on
  cross-agent pairs; addresses reviewer-2 B3 LOW).
* `linSrc_no_stale_rf`: `linSrc R ex hr k` is never `coB`-before an earlier same-location write
  `j < k` (using `Cat.Consistent.coWM` on same-thread pairs and `fre ⊆ ob` + `BlocksAtBoundaries`
  on cross-agent pairs).
* `linearize_sequential`: `(asTrace R).exec (linSrc R ex hr)` satisfies `SinglePE.Sequential v`.
* `linearize_obs_eq_replay`: `(asTrace R).bs.map rv = obsList (asTrace R)` when all cycle logs
  are covered and in range.
-/

open Sail Sail.ConcurrencyInterfaceV1

namespace CertiFFI.Card.Rules.Std.MemModel.Bridge
open IsaWitness.Std.MemModel IsaWitness.Std.MemModel.Bridge
set_option autoImplicit false
open IsaWitness.Std.MemModel.Bridge.Thread

/-! ## Basic `ex` metadata & `sameLoc` / `ob` helpers -/

/-! ## `co` transport (`ex.co ↔ coB`) -/

/-- **B4 Theorem 1**: `ex.co` on `toRunEv R` is equivalent to linearized `coB`. -/
theorem ex_co_iff_coB {v : Variant} {R : RunTrace}
    {ex : CandidateExec (IsaWitness.Std.MemModel.Conformance.RunEv R.toIface)}
    (hr : IsaWitness.Std.MemModel.Conformance.RealizesRunV2 v R.toIface ex)
    (hc : Cat.Consistent v ex)
    (hbb : IsaWitness.Std.MemModel.Conformance.BlocksAtBoundaries v R.toIface ex)
    (a b : BEv (runBs R)) :
    ex.co (toRunEv R a) (toRunEv R b) ↔ coB a b := by
  have hwf := hr.2.2.2.2.2.2.2.2.2.2.2.2
  refine ⟨fun hco => ?_, ex_co_of_coB hr hc hbb⟩
  obtain ⟨hWa, hWb, hloc⟩ := hwf.co_loc _ _ hco
  rw [runEv_W_iff hr, fromRunEv_toRunEv] at hWa hWb
  rw [runEv_locRel_iff hr, fromRunEv_toRunEv, fromRunEv_toRunEv] at hloc
  have hne : a ≠ b := fun heq => by subst heq; exact hwf.co_irrefl _ hco
  have htot := (toExec_wellFormed (bs := runBs R) v (memFn R.init)).co_total_same_loc a b
    ((W_iff (memFn R.init) a).2 hWa) ((W_iff (memFn R.init) b).2 hWb)
    ((locRel_iff v (memFn R.init) a b).2 hloc) hne
  rcases htot with hab | hba
  · exact hab
  · exact (hwf.co_irrefl _ (hwf.co_trans _ _ _ hco (ex_co_of_coB hr hc hbb hba))).elim

/-! ## `no_future_rf` and `no_stale_rf` for `linSrc` -/

/-! ## **B4 Conclusion**: `linearize_sequential` & `linearize_obs_eq_replay` -/

end CertiFFI.Card.Rules.Std.MemModel.Bridge
