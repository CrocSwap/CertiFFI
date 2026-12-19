/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Execution.Memory.Lanes.PrefixSchedule
public import CertiFFI.Card.Execution.Release.Export.SimdStructL5AP4

@[expose] public noncomputable section
open Sail ArmFull IsaWitness.Std IsaWitness.Std.Cycle
open IsaWitness.Forms.Impl IsaWitness.Forms.Impl.Forms.SimdStructure
open IsaWitness.Cycle.Proof.User.Lanes (structureTargets targetReg formsStructureLoads)
namespace CertiFFI.Card.Execution.Memory.Lanes.Prefix
set_option autoImplicit false
set_option maxRecDepth 6000
set_option maxHeartbeats 1600000

theorem checkLd1 : CheckedForm Ld1.form := by
  apply ofData Ld1.data rfl
  refine bti Ld1.exec Ld1.form.seeIndex [7] Ld1.encode ?_
  intro x
  change Prefix _ (Ld1.program x)
  unfold Ld1.program multipleProg
  cases hf : Ld1.operands x with
  | none => exact fail
  | some shape =>
    unfold Ld1.operands at hf
    have hs : structureTargets (Ld1.encode x) =
        IsaWitness.Cycle.Proof.User.Lanes.multipleTargets (Transfer.toSize (memorySize x.q x.size))
          (Transfer.toShape shape) (targetReg x.rt) 0 shape.repeats := by
      refine schedule (ld1Mult_bit24_false x) ?_ ?_ ?_ ?_ hf
      all_goals
        apply BitVec.eq_of_getLsbD_eq; intro j hj
        simp only [Ld1.encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
        repeat' first | omega | (rcases j with _ | j; · simp (config := {decide := true}))
    rw [hs]
    exact @mult (memorySize x.q x.size) shape x.rn (targetReg x.rt) none

theorem checkLd1MultiplePost : CheckedForm Ld1MultiplePost.form := by
  apply ofData Ld1MultiplePost.data rfl
  refine bti Ld1MultiplePost.exec Ld1MultiplePost.form.seeIndex [] Ld1MultiplePost.encode ?_
  intro x
  change Prefix _ (Ld1MultiplePost.program x)
  unfold Ld1MultiplePost.program
  cases hf : Ld1MultiplePost.operands x with
  | none => exact fail
  | some shape =>
    unfold Ld1MultiplePost.operands Ld1MultiplePost.opcode at hf
    have hs : structureTargets (Ld1MultiplePost.encode x) =
        IsaWitness.Cycle.Proof.User.Lanes.multipleTargets (Transfer.toSize (memorySize x.q x.size))
          (Transfer.toShape shape) (targetReg x.rt) 0 shape.repeats := by
      refine schedule (ld1MultPost_bit24_false x) ?_ ?_ ?_ ?_ hf
      all_goals
        apply BitVec.eq_of_getLsbD_eq; intro j hj
        simp only [Ld1MultiplePost.encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
        repeat' first | omega | (rcases j with _ | j; · simp (config := {decide := true}))
    rw [hs]
    exact @mult (memorySize x.q x.size) shape x.rn (targetReg x.rt) (some x.rm)

theorem checkLd2 : CheckedForm Ld2.form := by
  apply ofData Ld2.data rfl
  refine bti Ld2.exec Ld2.form.seeIndex [7] Ld2.encode ?_
  intro x
  change Prefix _ (Ld2.program x)
  unfold Ld2.program multipleProg
  cases hf : Ld2.operands x with
  | none => exact fail
  | some shape =>
    unfold Ld2.operands at hf
    have hs : structureTargets (Ld2.encode x) =
        IsaWitness.Cycle.Proof.User.Lanes.multipleTargets (Transfer.toSize (memorySize x.q x.size))
          (Transfer.toShape shape) (targetReg x.rt) 0 shape.repeats := by
      refine schedule (ld2Mult_bit24_false x) ?_ ?_ ?_ ?_ hf
      all_goals
        apply BitVec.eq_of_getLsbD_eq; intro j hj
        simp only [Ld2.encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
        repeat' first | omega | (rcases j with _ | j; · simp (config := {decide := true}))
    rw [hs]
    exact @mult (memorySize x.q x.size) shape x.rn (targetReg x.rt) none

theorem checkLd2MultiplePost : CheckedForm Ld2MultiplePost.form := by
  apply ofData Ld2MultiplePost.data rfl
  refine bti Ld2MultiplePost.exec Ld2MultiplePost.form.seeIndex [] Ld2MultiplePost.encode ?_
  intro x
  change Prefix _ (Ld2MultiplePost.program x)
  unfold Ld2MultiplePost.program
  cases hf : Ld2MultiplePost.operands x with
  | none => exact fail
  | some shape =>
    unfold Ld2MultiplePost.operands at hf
    have hs : structureTargets (Ld2MultiplePost.encode x) =
        IsaWitness.Cycle.Proof.User.Lanes.multipleTargets (Transfer.toSize (memorySize x.q x.size))
          (Transfer.toShape shape) (targetReg x.rt) 0 shape.repeats := by
      refine schedule (ld2MultPost_bit24_false x) ?_ ?_ ?_ ?_ hf
      all_goals
        apply BitVec.eq_of_getLsbD_eq; intro j hj
        simp only [Ld2MultiplePost.encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
        repeat' first | omega | (rcases j with _ | j; · simp (config := {decide := true}))
    rw [hs]
    exact @mult (memorySize x.q x.size) shape x.rn (targetReg x.rt) (some x.rm)

theorem checkLd3 : CheckedForm Ld3.form := by
  apply ofData Ld3.data rfl
  refine bti Ld3.exec Ld3.form.seeIndex [7] Ld3.encode ?_
  intro x
  change Prefix _ (Ld3.program x)
  unfold Ld3.program multipleProg
  cases hf : Ld3.operands x with
  | none => exact fail
  | some shape =>
    unfold Ld3.operands at hf
    have hs : structureTargets (Ld3.encode x) =
        IsaWitness.Cycle.Proof.User.Lanes.multipleTargets (Transfer.toSize (memorySize x.q x.size))
          (Transfer.toShape shape) (targetReg x.rt) 0 shape.repeats := by
      refine schedule (ld3Mult_bit24_false x) ?_ ?_ ?_ ?_ hf
      all_goals
        apply BitVec.eq_of_getLsbD_eq; intro j hj
        simp only [Ld3.encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
        repeat' first | omega | (rcases j with _ | j; · simp (config := {decide := true}))
    rw [hs]
    exact @mult (memorySize x.q x.size) shape x.rn (targetReg x.rt) none

theorem checkLd3MultiplePost : CheckedForm Ld3MultiplePost.form := by
  apply ofData Ld3MultiplePost.data rfl
  refine bti Ld3MultiplePost.exec Ld3MultiplePost.form.seeIndex [] Ld3MultiplePost.encode ?_
  intro x
  change Prefix _ (Ld3MultiplePost.program x)
  unfold Ld3MultiplePost.program
  cases hf : Ld3MultiplePost.operands x with
  | none => exact fail
  | some shape =>
    unfold Ld3MultiplePost.operands at hf
    have hs : structureTargets (Ld3MultiplePost.encode x) =
        IsaWitness.Cycle.Proof.User.Lanes.multipleTargets (Transfer.toSize (memorySize x.q x.size))
          (Transfer.toShape shape) (targetReg x.rt) 0 shape.repeats := by
      refine schedule (ld3MultPost_bit24_false x) ?_ ?_ ?_ ?_ hf
      all_goals
        apply BitVec.eq_of_getLsbD_eq; intro j hj
        simp only [Ld3MultiplePost.encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
        repeat' first | omega | (rcases j with _ | j; · simp (config := {decide := true}))
    rw [hs]
    exact @mult (memorySize x.q x.size) shape x.rn (targetReg x.rt) (some x.rm)

theorem checkLd4 : CheckedForm Ld4.form := by
  apply ofData Ld4.data rfl
  refine bti Ld4.exec Ld4.form.seeIndex [7] Ld4.encode ?_
  intro x
  change Prefix _ (Ld4.program x)
  unfold Ld4.program multipleProg
  cases hf : Ld4.operands x with
  | none => exact fail
  | some shape =>
    unfold Ld4.operands at hf
    have hs : structureTargets (Ld4.encode x) =
        IsaWitness.Cycle.Proof.User.Lanes.multipleTargets (Transfer.toSize (memorySize x.q x.size))
          (Transfer.toShape shape) (targetReg x.rt) 0 shape.repeats := by
      refine schedule (ld4Mult_bit24_false x) ?_ ?_ ?_ ?_ hf
      all_goals
        apply BitVec.eq_of_getLsbD_eq; intro j hj
        simp only [Ld4.encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
        repeat' first | omega | (rcases j with _ | j; · simp (config := {decide := true}))
    rw [hs]
    exact @mult (memorySize x.q x.size) shape x.rn (targetReg x.rt) none

theorem checkLd4MultiplePost : CheckedForm Ld4MultiplePost.form := by
  apply ofData Ld4MultiplePost.data rfl
  refine bti Ld4MultiplePost.exec Ld4MultiplePost.form.seeIndex [] Ld4MultiplePost.encode ?_
  intro x
  change Prefix _ (Ld4MultiplePost.program x)
  unfold Ld4MultiplePost.program
  cases hf : Ld4MultiplePost.operands x with
  | none => exact fail
  | some shape =>
    unfold Ld4MultiplePost.operands at hf
    have hs : structureTargets (Ld4MultiplePost.encode x) =
        IsaWitness.Cycle.Proof.User.Lanes.multipleTargets (Transfer.toSize (memorySize x.q x.size))
          (Transfer.toShape shape) (targetReg x.rt) 0 shape.repeats := by
      refine schedule (ld4MultPost_bit24_false x) ?_ ?_ ?_ ?_ hf
      all_goals
        apply BitVec.eq_of_getLsbD_eq; intro j hj
        simp only [Ld4MultiplePost.encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
        repeat' first | omega | (rcases j with _ | j; · simp (config := {decide := true}))
    rw [hs]
    exact @mult (memorySize x.q x.size) shape x.rn (targetReg x.rt) (some x.rm)

end CertiFFI.Card.Execution.Memory.Lanes.Prefix
