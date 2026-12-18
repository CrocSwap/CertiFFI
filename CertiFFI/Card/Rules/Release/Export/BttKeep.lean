/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.FormInventory
public import CertiFFI.Card.Rules.Release.Export.S3Rebuild

/-!
# `Release.Export.BttKeep`: `BttNotReset` is kept by user cycles (Doug D2082/D2083)

`Branchtypetaken` is never `RESET` after a user `.instr` cycle that starts with the S3 bundle
(`S3RebuildEnd.btt_end`, at the card's `fullInventory`, with the same instance discharges as
`S3Rebuild.next_noReset`). So inside a window whose states carry the S3 bundle, `hnoReset`
is needed at the window's first state only:
* `instrCycle_bttKeep`: S3 bundle at `s` (which holds `BttNotReset s.regs`) and `InstrCycle s t`
  give `BttNotReset t.regs`;
* `userCycle_bttKeep`: the same over `UserCycle s t` (from `seeReset s` to `seeReset t`; the SEE
  reset does not touch `Branchtypetaken`);
* `userCycle_bttKeep_seq`: for a sequence of user cycles `f 0 → f 1 → … → f n` whose every
  state has the rest of the S3 bundle once `BttNotReset` holds there (`hwin`), `BttNotReset` at
  `f 0` gives it at every `f i`, `i ≤ n`.
Cycles outside such a window (kernel entries, ERET, other code before the window) are not
covered: that is the bare lemma (option (b), runtime-arch 02:21Z).
-/

@[expose] public noncomputable section
open IsaWitness.Release.Export.FormInventory
namespace CertiFFI.Card.Rules.Release.Export.BttKeep
open IsaWitness.ModelIface.Model
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.UserView
open IsaWitness.Std.Release
set_option autoImplicit false

/-- The S3 bundle `btt_end` needs at a cycle start, at the card's `fullInventory`. -/
def BttBundle (real : Type) [SailReal real] (inv : InventoryWitnesses) (s : State) : Prop :=
  ∃ (c : Translate.Cfg) (acc : AccessDescriptor),
    S3HypFullG IsaWitness.Release.Export.FormInventory.fullInventory inv s c acc ∧ CfgScope s ∧
      WitnessedRetry inv s c acc ∧ S3RunScope real @LandScopeQ357S inv s

variable {real : Type} [SailReal real] [SailReal.Laws real] {inv : InventoryWitnesses}

/-- **An `.instr` user cycle keeps `BttNotReset`** (the S3 bundle at `s` includes
`BttNotReset s.regs`). -/
theorem instrCycle_bttKeep {s t : State} {c : Translate.Cfg} {acc : AccessDescriptor}
    (H : S3HypFullG IsaWitness.Release.Export.FormInventory.fullInventory inv s c acc)
    (hcs : CfgScope s) (hWR : WitnessedRetry inv s c acc)
    (hRS : S3RunScope real @LandScopeQ357S inv s) (hcyc : InstrCycle real inv s t) :
    BttNotReset t.regs := by
  haveI := IsaWitness.Std.SveV1.stepSupplier
  haveI := IsaWitness.Release.s3V2Leaves_of_remaining
  haveI : IsaWitness.Cycle.Proof.S3V2Top.Facts IsaWitness.Release.Export.FormInventory.fullInventory :=
    IsaWitness.Release.s3V2Facts_of_remaining IsaWitness.Release.Export.FormInventory.fullInstance rfl
  exact IsaWitness.Release.Export.S3RebuildEnd.btt_end H hcs hWR hRS hcyc

/-- **A user cycle keeps `BttNotReset`** at the SEE-reset states. -/
theorem userCycle_bttKeep {s t : State} (hB : BttBundle real inv (seeReset s))
    (hcyc : UserCycle real inv s t) : BttNotReset (seeReset t).regs := by
  obtain ⟨c, acc, H, hcs, hWR, hRS⟩ := hB
  have h : BttNotReset t.regs := instrCycle_bttKeep H hcs hWR hRS hcyc
  exact h

/-- **Window induction**: along user cycles `f i → f (i+1)` (`i < n`) whose states have the S3
bundle once `BttNotReset` holds there, `BttNotReset` at the first state gives it at every
state. -/
theorem userCycle_bttKeep_seq (f : Nat → State) (n : Nat)
    (hstep : ∀ i < n, UserCycle real inv (f i) (f (i + 1)))
    (hwin : ∀ i < n, BttNotReset (seeReset (f i)).regs → BttBundle real inv (seeReset (f i)))
    (h0 : BttNotReset (seeReset (f 0)).regs) :
    ∀ i ≤ n, BttNotReset (seeReset (f i)).regs := by
  intro i
  induction i with
  | zero => intro _; exact h0
  | succ k ih =>
    intro hk
    have hk' : k < n := by omega
    exact userCycle_bttKeep (hwin k hk' (ih (by omega))) (hstep k hk')

end CertiFFI.Card.Rules.Release.Export.BttKeep
