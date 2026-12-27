/- SPDX-License-Identifier: Apache-2.0 -/
module
public import OSWitness.Deploy.Execution.Premises
public import CertiFFI.Card.Tests.State.W11.Code
public import IsaWitness.Chip.Interface.Discharge

open OSWitness.Deploy.Execution.Assumptions (L1CycleStartPremises357S)
@[expose] public noncomputable section
open OSWitness.Deploy.Execution.Assumptions
open IsaWitness.Release.Export.FormInventory
open Sail ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Translate
open IsaWitness.Std.Leak IsaWitness.Std.UserView IsaWitness.Std.Release
open IsaWitness.ModelIface.Step.Leak.L3A.Mapped
open IsaWitness.ModelIface.Arch.L3A.Chain
namespace CertiFFI.Card.Tests.State.W11
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 1800000

open IsaWitness.Release.Export.FormInventory IsaWitness.Release.Export.Retry IsaWitness.Std.Cycle.Proof
open IsaWitness.Chip IsaWitness.Chip.GB10

private def readable (x : BitVec 64) : Bool :=
  match cfgAt st x with
  | none => false
  | some c =>
    !c.vaOutOfRange readAccess x &&
      match (c.walkFrom byte x 4 c.startLevel c.tableBase0 {}).2 with
      | .ok (_, _, d, t) => (c.el0Perms t d.toNat).r
      | .error _ => false

private theorem checked : ∀ i : Fin 4, readable (BitVec.ofNat 64 i.val) = true := by
  decide +kernel

theorem leaves (i : Fin 4) : ReadableLeaf st (st.regs._PC + BitVec.ofNat 64 i.val) := by
  change ReadableLeaf st (0#64 + BitVec.ofNat 64 i.val)
  rw [BitVec.zero_add]
  intro c hc
  have h := checked i
  unfold readable at h
  rw [hc] at h
  obtain ⟨valid, leaf⟩ := Bool.and_eq_true_iff.mp h
  refine ⟨by simpa using valid, ?_⟩
  rw [mem]
  intro reads l a d t hw
  rw [hw] at leaf
  exact leaf

private theorem idx (f : Feature) : Sail.Int.toNatChecked (num_of_Feature f) < 259 := by
  cases f <;> decide
private theorem rt (f : Feature) : Feature_of_num (Sail.Int.toNatChecked (num_of_Feature f)) = f
      := by
  cases f <;> rfl
theorem matchesGb10 : MatchesChipFull gb10 st.regs := by
  refine ⟨witnessPe, ⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · intro b h
    cases h
    unfold RegisterBits.holds
    decide +kernel
  · intro b h
    cases h
    unfold RegisterBits.holds
    decide +kernel
  · intro f v h
    change witnessCore.implemented f = some v at h
    change witnessFeatures[Sail.Int.toNatChecked (num_of_Feature f)]! = v
    rw [getElem!_pos witnessFeatures _ (idx f)]
    simp only [witnessFeatures, Vector.getElem_ofFn, rt, h, Option.getD_some]
  · intro n h
    cases h
    rfl
  · intro n h
    cases h


theorem readable_start_sat :
    ∃ (s : State) (c : Translate.Cfg) (acc : AccessDescriptor),
      L1CycleStartPremises357S fullInventory fullInventory s c acc ∧ CfgScope s ∧
      (∀ i : Fin 4, ReadableLeaf s (s.regs._PC + BitVec.ofNat 64 i.val)) ∧
      MatchesChipFull gb10 s.regs ∧ s = st := by
  obtain ⟨c, acc, run, good, ls⟩ := fetch
  exact ⟨st, c, acc, ⟨chip, maintained, code good ls, run⟩, cfgScope, leaves, matchesGb10, rfl⟩

end CertiFFI.Card.Tests.State.W11
