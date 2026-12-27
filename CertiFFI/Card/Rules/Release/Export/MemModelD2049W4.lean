/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Rules.Release.Export.MemModelMPWitness
open IsaWitness.Std.MemModel.Bridge (RunTrace)
@[expose] public section
/-!
# D2049 joint witness for `MemModelConcurrency.crossAgentForward_of_drf`, batch 4 (boss 084521)

At the 2-thread message-passing run of `MemModelMPWitness`, variant `{}`: `RealizesRunMT`,
`Cat.Consistent` and global `DataRaceFree` as in `MemModelD2049W2.mp_drf_sc`, plus
`StepForward T (hb ex)`, which is new here. Every `hb` edge goes forward in step order. Proof as
`MemModelConcurrencyWitness.hcompat`: `hb ⊆ ord` (the run's linear rank), and rank order on two
steps is step order (`mp_rank_key`). The run is hand-built (D2049; the Sail premise remains W3).
-/
open CertiFFI.Card.Rules.Std.MemModel
open CertiFFI.Card.Rules.Std.MemModel.Bridge
open IsaWitness.Std.MemModel.Bridge.RunTrace
open CertiFFI.Card.Rules.Std.MemModel.Conformance
namespace CertiFFI.Card.Rules.Release.Export.MemModelD2049W4
set_option autoImplicit false
open IsaWitness.Std.MemModel IsaWitness.Std.MemModel.Bridge IsaWitness.Std.MemModel.Bridge.Thread
open CertiFFI.Card.Rules.Release.Export.MemModelMPWitness

private theorem mp_rank_key (a b : IsaWitness.Std.MemModel.Conformance.RunEv T) (p q : Nat × Nat) (h : rank a < rank b)
    (hp : key a = some p) (hq : key b = some q) : p.1 ≤ q.1 := by
  rcases ev_cases a with ⟨_, rfl⟩ | rfl | rfl | rfl | rfl <;>
    rcases ev_cases b with ⟨_, rfl⟩ | rfl | rfl | rfl | rfl <;> cases hp <;> cases hq <;>
    first | decide | exact absurd h (by decide)

theorem mp_hb_ord : Included (DRFSC.hb ex) ord :=
  trans_ord fun a b h =>
    h.elim (fun h => po_ord a b h.2.2.2.2) (fun h => rf_ord a b h.2.2.2.2.2.2.1)

theorem mp_hcompat : IsaWitness.Std.MemModel.Conformance.StepForward T (DRFSC.hb ex) := by
  intro i j a b h hne
  have h1 : rank _ < rank _ := mp_hb_ord _ _ h
  have h2 := mp_rank_key _ _ _ _ h1 rfl rfl
  dsimp only at h2
  have : i.val ≠ j.val := fun e => hne (Fin.ext e)
  omega

theorem mp_crossAgentForward_drf :
    ∃ (R : RunTrace) (thr : Nat → Nat) (v : Variant)
      (ex : CandidateExec (IsaWitness.Std.MemModel.Conformance.RunEv R.toIface)),
      IsaWitness.Std.MemModel.Conformance.RealizesRunMT v R.toIface thr ex ∧ Cat.Consistent v ex ∧
        DRFSC.DataRaceFree v ex ∧ IsaWitness.Std.MemModel.Conformance.StepForward R.toIface (DRFSC.hb ex) :=
  ⟨_, _, {}, _, realizes {}, consistent {}, drf {}, mp_hcompat⟩

end CertiFFI.Card.Rules.Release.Export.MemModelD2049W4
