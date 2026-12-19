/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Execution.Cycle.Export.SimdStructL5AP2
public import IsaWitness.Forms.Export

@[expose] public noncomputable section

/-! # User Lane L5A (`M3`): `LdMultPort` — real `Forms.SimdStructure.Ld{1..4}*` mult ports -/

open IsaWitness
open Sail ArmFull
open IsaWitness.ModelIface.Model
open IsaWitness.Forms.Impl
open IsaWitness.Std IsaWitness.Std.LdstKit IsaWitness.Std.UserView
open IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof
open IsaWitness.Std.Exception.SvcDecode

namespace CertiFFI.Card.Execution.Memory.Lanes
open IsaWitness.Cycle.Proof.User.Lanes CertiFFI.Card.Execution.Proof.Lanes
set_option autoImplicit false

variable {real : Type} [SailReal real] {inv : InventoryWitnesses} {s t : State}

theorem ld1Mult_encode_mask (x : Forms.SimdStructure.Ld1.Fields) :
    Forms.SimdStructure.Ld1.encode x &&& Forms.SimdStructure.Ld1.form.mask =
    Forms.SimdStructure.Ld1.form.value :=
  IsaWitness.Forms.Export.encode_mask _ Forms.SimdStructure.Ld1.data rfl x

theorem ld1Mult_encode_inj :
    Function.Injective Forms.SimdStructure.Ld1.encode :=
  IsaWitness.Forms.Export.encode_inj _ Forms.SimdStructure.Ld1.data rfl

theorem ld1Mult_bit24_false (x : Forms.SimdStructure.Ld1.Fields) :
    (Forms.SimdStructure.Ld1.encode x).getLsbD 24 = false := by
  simp only [Forms.SimdStructure.Ld1.encode, BitVec.getLsbD_append]
  simp (config := {decide := true})

theorem ld1Mult_clearTop (x : Forms.SimdStructure.Ld1.Fields) :
    (Forms.SimdStructure.Ld1.encode x).getLsbD 31 = false := by
  simp only [Forms.SimdStructure.Ld1.encode, BitVec.getLsbD_append]
  simp (config := {decide := true})

theorem structureEntry_ld1Mult_form (h : StructureEntry real inv s t)
    (hword : ∀ f x dr w, ReachExec s f x dr w → cycleA64Word s = some w)
    (x : Forms.SimdStructure.Ld1.Fields)
    (obs : cycleA64Word s = some (Forms.SimdStructure.Ld1.encode x)) :
    let rt := targetReg ((Forms.SimdStructure.Ld1.encode x).extractLsb' 0 5)
    LaneAgree [rt, rotateRegister rt 1, rotateRegister rt 2, rotateRegister rt 3]
      (projRegs s) (projRegs t) :=
  h.multBound hword obs (ld1Mult_bit24_false x)

theorem ld1MultPost_encode_mask (x : Forms.SimdStructure.Ld1MultiplePost.Fields) :
    Forms.SimdStructure.Ld1MultiplePost.encode x &&& Forms.SimdStructure.Ld1MultiplePost.form.mask =
    Forms.SimdStructure.Ld1MultiplePost.form.value :=
  IsaWitness.Forms.Export.encode_mask _ Forms.SimdStructure.Ld1MultiplePost.data rfl x

theorem ld1MultPost_encode_inj :
    Function.Injective Forms.SimdStructure.Ld1MultiplePost.encode :=
  IsaWitness.Forms.Export.encode_inj _ Forms.SimdStructure.Ld1MultiplePost.data rfl

theorem ld1MultPost_bit24_false (x : Forms.SimdStructure.Ld1MultiplePost.Fields) :
    (Forms.SimdStructure.Ld1MultiplePost.encode x).getLsbD 24 = false := by
  simp only [Forms.SimdStructure.Ld1MultiplePost.encode, BitVec.getLsbD_append]
  simp (config := {decide := true})

theorem ld1MultPost_clearTop (x : Forms.SimdStructure.Ld1MultiplePost.Fields) :
    (Forms.SimdStructure.Ld1MultiplePost.encode x).getLsbD 31 = false := by
  simp only [Forms.SimdStructure.Ld1MultiplePost.encode, BitVec.getLsbD_append]
  simp (config := {decide := true})

theorem structureEntry_ld1MultPost_form (h : StructureEntry real inv s t)
    (hword : ∀ f x dr w, ReachExec s f x dr w → cycleA64Word s = some w)
    (x : Forms.SimdStructure.Ld1MultiplePost.Fields)
    (obs : cycleA64Word s = some (Forms.SimdStructure.Ld1MultiplePost.encode x)) :
    let rt := targetReg ((Forms.SimdStructure.Ld1MultiplePost.encode x).extractLsb' 0 5)
    LaneAgree [rt, rotateRegister rt 1, rotateRegister rt 2, rotateRegister rt 3]
      (projRegs s) (projRegs t) :=
  h.multBound hword obs (ld1MultPost_bit24_false x)

theorem ld2Mult_encode_mask (x : Forms.SimdStructure.Ld2.Fields) :
    Forms.SimdStructure.Ld2.encode x &&& Forms.SimdStructure.Ld2.form.mask =
    Forms.SimdStructure.Ld2.form.value :=
  IsaWitness.Forms.Export.encode_mask _ Forms.SimdStructure.Ld2.data rfl x

theorem ld2Mult_encode_inj :
    Function.Injective Forms.SimdStructure.Ld2.encode :=
  IsaWitness.Forms.Export.encode_inj _ Forms.SimdStructure.Ld2.data rfl

theorem ld2Mult_bit24_false (x : Forms.SimdStructure.Ld2.Fields) :
    (Forms.SimdStructure.Ld2.encode x).getLsbD 24 = false := by
  simp only [Forms.SimdStructure.Ld2.encode, BitVec.getLsbD_append]
  simp (config := {decide := true})

theorem ld2Mult_clearTop (x : Forms.SimdStructure.Ld2.Fields) :
    (Forms.SimdStructure.Ld2.encode x).getLsbD 31 = false := by
  simp only [Forms.SimdStructure.Ld2.encode, BitVec.getLsbD_append]
  simp (config := {decide := true})

theorem structureEntry_ld2Mult_form (h : StructureEntry real inv s t)
    (hword : ∀ f x dr w, ReachExec s f x dr w → cycleA64Word s = some w)
    (x : Forms.SimdStructure.Ld2.Fields)
    (obs : cycleA64Word s = some (Forms.SimdStructure.Ld2.encode x)) :
    let rt := targetReg ((Forms.SimdStructure.Ld2.encode x).extractLsb' 0 5)
    LaneAgree [rt, rotateRegister rt 1, rotateRegister rt 2, rotateRegister rt 3]
      (projRegs s) (projRegs t) :=
  h.multBound hword obs (ld2Mult_bit24_false x)

theorem ld2MultPost_encode_mask (x : Forms.SimdStructure.Ld2MultiplePost.Fields) :
    Forms.SimdStructure.Ld2MultiplePost.encode x &&& Forms.SimdStructure.Ld2MultiplePost.form.mask =
    Forms.SimdStructure.Ld2MultiplePost.form.value :=
  IsaWitness.Forms.Export.encode_mask _ Forms.SimdStructure.Ld2MultiplePost.data rfl x

theorem ld2MultPost_encode_inj :
    Function.Injective Forms.SimdStructure.Ld2MultiplePost.encode :=
  IsaWitness.Forms.Export.encode_inj _ Forms.SimdStructure.Ld2MultiplePost.data rfl

theorem ld2MultPost_bit24_false (x : Forms.SimdStructure.Ld2MultiplePost.Fields) :
    (Forms.SimdStructure.Ld2MultiplePost.encode x).getLsbD 24 = false := by
  simp only [Forms.SimdStructure.Ld2MultiplePost.encode, BitVec.getLsbD_append]
  simp (config := {decide := true})

theorem ld2MultPost_clearTop (x : Forms.SimdStructure.Ld2MultiplePost.Fields) :
    (Forms.SimdStructure.Ld2MultiplePost.encode x).getLsbD 31 = false := by
  simp only [Forms.SimdStructure.Ld2MultiplePost.encode, BitVec.getLsbD_append]
  simp (config := {decide := true})

theorem structureEntry_ld2MultPost_form (h : StructureEntry real inv s t)
    (hword : ∀ f x dr w, ReachExec s f x dr w → cycleA64Word s = some w)
    (x : Forms.SimdStructure.Ld2MultiplePost.Fields)
    (obs : cycleA64Word s = some (Forms.SimdStructure.Ld2MultiplePost.encode x)) :
    let rt := targetReg ((Forms.SimdStructure.Ld2MultiplePost.encode x).extractLsb' 0 5)
    LaneAgree [rt, rotateRegister rt 1, rotateRegister rt 2, rotateRegister rt 3]
      (projRegs s) (projRegs t) :=
  h.multBound hword obs (ld2MultPost_bit24_false x)

theorem ld3Mult_encode_mask (x : Forms.SimdStructure.Ld3.Fields) :
    Forms.SimdStructure.Ld3.encode x &&& Forms.SimdStructure.Ld3.form.mask =
    Forms.SimdStructure.Ld3.form.value :=
  IsaWitness.Forms.Export.encode_mask _ Forms.SimdStructure.Ld3.data rfl x

theorem ld3Mult_encode_inj :
    Function.Injective Forms.SimdStructure.Ld3.encode :=
  IsaWitness.Forms.Export.encode_inj _ Forms.SimdStructure.Ld3.data rfl

theorem ld3Mult_bit24_false (x : Forms.SimdStructure.Ld3.Fields) :
    (Forms.SimdStructure.Ld3.encode x).getLsbD 24 = false := by
  simp only [Forms.SimdStructure.Ld3.encode, BitVec.getLsbD_append]
  simp (config := {decide := true})

theorem ld3Mult_clearTop (x : Forms.SimdStructure.Ld3.Fields) :
    (Forms.SimdStructure.Ld3.encode x).getLsbD 31 = false := by
  simp only [Forms.SimdStructure.Ld3.encode, BitVec.getLsbD_append]
  simp (config := {decide := true})

theorem structureEntry_ld3Mult_form (h : StructureEntry real inv s t)
    (hword : ∀ f x dr w, ReachExec s f x dr w → cycleA64Word s = some w)
    (x : Forms.SimdStructure.Ld3.Fields)
    (obs : cycleA64Word s = some (Forms.SimdStructure.Ld3.encode x)) :
    let rt := targetReg ((Forms.SimdStructure.Ld3.encode x).extractLsb' 0 5)
    LaneAgree [rt, rotateRegister rt 1, rotateRegister rt 2, rotateRegister rt 3]
      (projRegs s) (projRegs t) :=
  h.multBound hword obs (ld3Mult_bit24_false x)

theorem ld3MultPost_encode_mask (x : Forms.SimdStructure.Ld3MultiplePost.Fields) :
    Forms.SimdStructure.Ld3MultiplePost.encode x &&& Forms.SimdStructure.Ld3MultiplePost.form.mask =
    Forms.SimdStructure.Ld3MultiplePost.form.value :=
  IsaWitness.Forms.Export.encode_mask _ Forms.SimdStructure.Ld3MultiplePost.data rfl x

theorem ld3MultPost_encode_inj :
    Function.Injective Forms.SimdStructure.Ld3MultiplePost.encode :=
  IsaWitness.Forms.Export.encode_inj _ Forms.SimdStructure.Ld3MultiplePost.data rfl

theorem ld3MultPost_bit24_false (x : Forms.SimdStructure.Ld3MultiplePost.Fields) :
    (Forms.SimdStructure.Ld3MultiplePost.encode x).getLsbD 24 = false := by
  simp only [Forms.SimdStructure.Ld3MultiplePost.encode, BitVec.getLsbD_append]
  simp (config := {decide := true})

theorem ld3MultPost_clearTop (x : Forms.SimdStructure.Ld3MultiplePost.Fields) :
    (Forms.SimdStructure.Ld3MultiplePost.encode x).getLsbD 31 = false := by
  simp only [Forms.SimdStructure.Ld3MultiplePost.encode, BitVec.getLsbD_append]
  simp (config := {decide := true})

theorem structureEntry_ld3MultPost_form (h : StructureEntry real inv s t)
    (hword : ∀ f x dr w, ReachExec s f x dr w → cycleA64Word s = some w)
    (x : Forms.SimdStructure.Ld3MultiplePost.Fields)
    (obs : cycleA64Word s = some (Forms.SimdStructure.Ld3MultiplePost.encode x)) :
    let rt := targetReg ((Forms.SimdStructure.Ld3MultiplePost.encode x).extractLsb' 0 5)
    LaneAgree [rt, rotateRegister rt 1, rotateRegister rt 2, rotateRegister rt 3]
      (projRegs s) (projRegs t) :=
  h.multBound hword obs (ld3MultPost_bit24_false x)

theorem ld4Mult_encode_mask (x : Forms.SimdStructure.Ld4.Fields) :
    Forms.SimdStructure.Ld4.encode x &&& Forms.SimdStructure.Ld4.form.mask =
    Forms.SimdStructure.Ld4.form.value :=
  IsaWitness.Forms.Export.encode_mask _ Forms.SimdStructure.Ld4.data rfl x

theorem ld4Mult_encode_inj :
    Function.Injective Forms.SimdStructure.Ld4.encode :=
  IsaWitness.Forms.Export.encode_inj _ Forms.SimdStructure.Ld4.data rfl

theorem ld4Mult_bit24_false (x : Forms.SimdStructure.Ld4.Fields) :
    (Forms.SimdStructure.Ld4.encode x).getLsbD 24 = false := by
  simp only [Forms.SimdStructure.Ld4.encode, BitVec.getLsbD_append]
  simp (config := {decide := true})

theorem ld4Mult_clearTop (x : Forms.SimdStructure.Ld4.Fields) :
    (Forms.SimdStructure.Ld4.encode x).getLsbD 31 = false := by
  simp only [Forms.SimdStructure.Ld4.encode, BitVec.getLsbD_append]
  simp (config := {decide := true})

theorem structureEntry_ld4Mult_form (h : StructureEntry real inv s t)
    (hword : ∀ f x dr w, ReachExec s f x dr w → cycleA64Word s = some w)
    (x : Forms.SimdStructure.Ld4.Fields)
    (obs : cycleA64Word s = some (Forms.SimdStructure.Ld4.encode x)) :
    let rt := targetReg ((Forms.SimdStructure.Ld4.encode x).extractLsb' 0 5)
    LaneAgree [rt, rotateRegister rt 1, rotateRegister rt 2, rotateRegister rt 3]
      (projRegs s) (projRegs t) :=
  h.multBound hword obs (ld4Mult_bit24_false x)

theorem ld4MultPost_encode_mask (x : Forms.SimdStructure.Ld4MultiplePost.Fields) :
    Forms.SimdStructure.Ld4MultiplePost.encode x &&& Forms.SimdStructure.Ld4MultiplePost.form.mask =
    Forms.SimdStructure.Ld4MultiplePost.form.value :=
  IsaWitness.Forms.Export.encode_mask _ Forms.SimdStructure.Ld4MultiplePost.data rfl x

theorem ld4MultPost_encode_inj :
    Function.Injective Forms.SimdStructure.Ld4MultiplePost.encode :=
  IsaWitness.Forms.Export.encode_inj _ Forms.SimdStructure.Ld4MultiplePost.data rfl

theorem ld4MultPost_bit24_false (x : Forms.SimdStructure.Ld4MultiplePost.Fields) :
    (Forms.SimdStructure.Ld4MultiplePost.encode x).getLsbD 24 = false := by
  simp only [Forms.SimdStructure.Ld4MultiplePost.encode, BitVec.getLsbD_append]
  simp (config := {decide := true})

theorem ld4MultPost_clearTop (x : Forms.SimdStructure.Ld4MultiplePost.Fields) :
    (Forms.SimdStructure.Ld4MultiplePost.encode x).getLsbD 31 = false := by
  simp only [Forms.SimdStructure.Ld4MultiplePost.encode, BitVec.getLsbD_append]
  simp (config := {decide := true})

theorem structureEntry_ld4MultPost_form (h : StructureEntry real inv s t)
    (hword : ∀ f x dr w, ReachExec s f x dr w → cycleA64Word s = some w)
    (x : Forms.SimdStructure.Ld4MultiplePost.Fields)
    (obs : cycleA64Word s = some (Forms.SimdStructure.Ld4MultiplePost.encode x)) :
    let rt := targetReg ((Forms.SimdStructure.Ld4MultiplePost.encode x).extractLsb' 0 5)
    LaneAgree [rt, rotateRegister rt 1, rotateRegister rt 2, rotateRegister rt 3]
      (projRegs s) (projRegs t) :=
  h.multBound hword obs (ld4MultPost_bit24_false x)

end CertiFFI.Card.Execution.Memory.Lanes
