/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Execution.Cycle.Export.SimdStructL5AP2
public import IsaWitness.Forms.Export

@[expose] public noncomputable section

/-! # User Lane L5B (`M3`): `StMultPort` — real `Forms.SimdStructure.St{1..4}*` mult ports -/

open IsaWitness
open Sail ArmFull
open IsaWitness.ModelIface.Model
open IsaWitness.Forms.Impl
open IsaWitness.Std IsaWitness.Std.LdstKit IsaWitness.Std.UserView
open IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof
open IsaWitness.Std.Exception.SvcDecode

namespace CertiFFI.Card.Execution.Memory.Faults
open IsaWitness.Cycle.Proof.User.Lanes CertiFFI.Card.Execution.Proof.Lanes
set_option autoImplicit false

variable {real : Type} [SailReal real] {inv : InventoryWitnesses} {s t : State}

theorem st1Mult_encode_mask (x : Forms.SimdStructure.St1.Fields) :
    Forms.SimdStructure.St1.encode x &&& Forms.SimdStructure.St1.form.mask =
    Forms.SimdStructure.St1.form.value :=
  IsaWitness.Forms.Export.encode_mask _ Forms.SimdStructure.St1.data rfl x

theorem st1Mult_encode_inj :
    Function.Injective Forms.SimdStructure.St1.encode :=
  IsaWitness.Forms.Export.encode_inj _ Forms.SimdStructure.St1.data rfl

theorem st1Mult_bit24_false (x : Forms.SimdStructure.St1.Fields) :
    (Forms.SimdStructure.St1.encode x).getLsbD 24 = false := by
  simp only [Forms.SimdStructure.St1.encode, BitVec.getLsbD_append]
  simp (config := {decide := true})

theorem st1Mult_clearTop (x : Forms.SimdStructure.St1.Fields) :
    (Forms.SimdStructure.St1.encode x).getLsbD 31 = false := by
  simp only [Forms.SimdStructure.St1.encode, BitVec.getLsbD_append]
  simp (config := {decide := true})

theorem st1Mult_loadBit (x : Forms.SimdStructure.St1.Fields) :
    (Forms.SimdStructure.St1.encode x).getLsbD 22 = false := by
  simp only [Forms.SimdStructure.St1.encode, BitVec.getLsbD_append]
  simp (config := {decide := true})

theorem structureEntry_st1Mult_form (h : StructureEntry real inv s t)
    (hword : ∀ f x dr w, ReachExec s f x dr w → cycleA64Word s = some w)
    (x : Forms.SimdStructure.St1.Fields)
    (obs : cycleA64Word s = some (Forms.SimdStructure.St1.encode x)) :
    let rt := targetReg ((Forms.SimdStructure.St1.encode x).extractLsb' 0 5)
    LaneAgree [rt, rotateRegister rt 1, rotateRegister rt 2, rotateRegister rt 3]
      (projRegs s) (projRegs t) :=
  h.multBound hword obs (st1Mult_bit24_false x)

theorem st1MultPost_encode_mask (x : Forms.SimdStructure.St1MultiplePost.Fields) :
    Forms.SimdStructure.St1MultiplePost.encode x &&& Forms.SimdStructure.St1MultiplePost.form.mask =
    Forms.SimdStructure.St1MultiplePost.form.value :=
  IsaWitness.Forms.Export.encode_mask _ Forms.SimdStructure.St1MultiplePost.data rfl x

theorem st1MultPost_encode_inj :
    Function.Injective Forms.SimdStructure.St1MultiplePost.encode :=
  IsaWitness.Forms.Export.encode_inj _ Forms.SimdStructure.St1MultiplePost.data rfl

theorem st1MultPost_bit24_false (x : Forms.SimdStructure.St1MultiplePost.Fields) :
    (Forms.SimdStructure.St1MultiplePost.encode x).getLsbD 24 = false := by
  simp only [Forms.SimdStructure.St1MultiplePost.encode, BitVec.getLsbD_append]
  simp (config := {decide := true})

theorem st1MultPost_clearTop (x : Forms.SimdStructure.St1MultiplePost.Fields) :
    (Forms.SimdStructure.St1MultiplePost.encode x).getLsbD 31 = false := by
  simp only [Forms.SimdStructure.St1MultiplePost.encode, BitVec.getLsbD_append]
  simp (config := {decide := true})

theorem st1MultPost_loadBit (x : Forms.SimdStructure.St1MultiplePost.Fields) :
    (Forms.SimdStructure.St1MultiplePost.encode x).getLsbD 22 = false := by
  simp only [Forms.SimdStructure.St1MultiplePost.encode, BitVec.getLsbD_append]
  simp (config := {decide := true})

theorem structureEntry_st1MultPost_form (h : StructureEntry real inv s t)
    (hword : ∀ f x dr w, ReachExec s f x dr w → cycleA64Word s = some w)
    (x : Forms.SimdStructure.St1MultiplePost.Fields)
    (obs : cycleA64Word s = some (Forms.SimdStructure.St1MultiplePost.encode x)) :
    let rt := targetReg ((Forms.SimdStructure.St1MultiplePost.encode x).extractLsb' 0 5)
    LaneAgree [rt, rotateRegister rt 1, rotateRegister rt 2, rotateRegister rt 3]
      (projRegs s) (projRegs t) :=
  h.multBound hword obs (st1MultPost_bit24_false x)

theorem st2Mult_encode_mask (x : Forms.SimdStructure.St2.Fields) :
    Forms.SimdStructure.St2.encode x &&& Forms.SimdStructure.St2.form.mask =
    Forms.SimdStructure.St2.form.value :=
  IsaWitness.Forms.Export.encode_mask _ Forms.SimdStructure.St2.data rfl x

theorem st2Mult_encode_inj :
    Function.Injective Forms.SimdStructure.St2.encode :=
  IsaWitness.Forms.Export.encode_inj _ Forms.SimdStructure.St2.data rfl

theorem st2Mult_bit24_false (x : Forms.SimdStructure.St2.Fields) :
    (Forms.SimdStructure.St2.encode x).getLsbD 24 = false := by
  simp only [Forms.SimdStructure.St2.encode, BitVec.getLsbD_append]
  simp (config := {decide := true})

theorem st2Mult_clearTop (x : Forms.SimdStructure.St2.Fields) :
    (Forms.SimdStructure.St2.encode x).getLsbD 31 = false := by
  simp only [Forms.SimdStructure.St2.encode, BitVec.getLsbD_append]
  simp (config := {decide := true})

theorem st2Mult_loadBit (x : Forms.SimdStructure.St2.Fields) :
    (Forms.SimdStructure.St2.encode x).getLsbD 22 = false := by
  simp only [Forms.SimdStructure.St2.encode, BitVec.getLsbD_append]
  simp (config := {decide := true})

theorem structureEntry_st2Mult_form (h : StructureEntry real inv s t)
    (hword : ∀ f x dr w, ReachExec s f x dr w → cycleA64Word s = some w)
    (x : Forms.SimdStructure.St2.Fields)
    (obs : cycleA64Word s = some (Forms.SimdStructure.St2.encode x)) :
    let rt := targetReg ((Forms.SimdStructure.St2.encode x).extractLsb' 0 5)
    LaneAgree [rt, rotateRegister rt 1, rotateRegister rt 2, rotateRegister rt 3]
      (projRegs s) (projRegs t) :=
  h.multBound hword obs (st2Mult_bit24_false x)

theorem st2MultPost_encode_mask (x : Forms.SimdStructure.St2MultiplePost.Fields) :
    Forms.SimdStructure.St2MultiplePost.encode x &&& Forms.SimdStructure.St2MultiplePost.form.mask =
    Forms.SimdStructure.St2MultiplePost.form.value :=
  IsaWitness.Forms.Export.encode_mask _ Forms.SimdStructure.St2MultiplePost.data rfl x

theorem st2MultPost_encode_inj :
    Function.Injective Forms.SimdStructure.St2MultiplePost.encode :=
  IsaWitness.Forms.Export.encode_inj _ Forms.SimdStructure.St2MultiplePost.data rfl

theorem st2MultPost_bit24_false (x : Forms.SimdStructure.St2MultiplePost.Fields) :
    (Forms.SimdStructure.St2MultiplePost.encode x).getLsbD 24 = false := by
  simp only [Forms.SimdStructure.St2MultiplePost.encode, BitVec.getLsbD_append]
  simp (config := {decide := true})

theorem st2MultPost_clearTop (x : Forms.SimdStructure.St2MultiplePost.Fields) :
    (Forms.SimdStructure.St2MultiplePost.encode x).getLsbD 31 = false := by
  simp only [Forms.SimdStructure.St2MultiplePost.encode, BitVec.getLsbD_append]
  simp (config := {decide := true})

theorem st2MultPost_loadBit (x : Forms.SimdStructure.St2MultiplePost.Fields) :
    (Forms.SimdStructure.St2MultiplePost.encode x).getLsbD 22 = false := by
  simp only [Forms.SimdStructure.St2MultiplePost.encode, BitVec.getLsbD_append]
  simp (config := {decide := true})

theorem structureEntry_st2MultPost_form (h : StructureEntry real inv s t)
    (hword : ∀ f x dr w, ReachExec s f x dr w → cycleA64Word s = some w)
    (x : Forms.SimdStructure.St2MultiplePost.Fields)
    (obs : cycleA64Word s = some (Forms.SimdStructure.St2MultiplePost.encode x)) :
    let rt := targetReg ((Forms.SimdStructure.St2MultiplePost.encode x).extractLsb' 0 5)
    LaneAgree [rt, rotateRegister rt 1, rotateRegister rt 2, rotateRegister rt 3]
      (projRegs s) (projRegs t) :=
  h.multBound hword obs (st2MultPost_bit24_false x)

theorem st3Mult_encode_mask (x : Forms.SimdStructure.St3.Fields) :
    Forms.SimdStructure.St3.encode x &&& Forms.SimdStructure.St3.form.mask =
    Forms.SimdStructure.St3.form.value :=
  IsaWitness.Forms.Export.encode_mask _ Forms.SimdStructure.St3.data rfl x

theorem st3Mult_encode_inj :
    Function.Injective Forms.SimdStructure.St3.encode :=
  IsaWitness.Forms.Export.encode_inj _ Forms.SimdStructure.St3.data rfl

theorem st3Mult_bit24_false (x : Forms.SimdStructure.St3.Fields) :
    (Forms.SimdStructure.St3.encode x).getLsbD 24 = false := by
  simp only [Forms.SimdStructure.St3.encode, BitVec.getLsbD_append]
  simp (config := {decide := true})

theorem st3Mult_clearTop (x : Forms.SimdStructure.St3.Fields) :
    (Forms.SimdStructure.St3.encode x).getLsbD 31 = false := by
  simp only [Forms.SimdStructure.St3.encode, BitVec.getLsbD_append]
  simp (config := {decide := true})

theorem st3Mult_loadBit (x : Forms.SimdStructure.St3.Fields) :
    (Forms.SimdStructure.St3.encode x).getLsbD 22 = false := by
  simp only [Forms.SimdStructure.St3.encode, BitVec.getLsbD_append]
  simp (config := {decide := true})

theorem structureEntry_st3Mult_form (h : StructureEntry real inv s t)
    (hword : ∀ f x dr w, ReachExec s f x dr w → cycleA64Word s = some w)
    (x : Forms.SimdStructure.St3.Fields)
    (obs : cycleA64Word s = some (Forms.SimdStructure.St3.encode x)) :
    let rt := targetReg ((Forms.SimdStructure.St3.encode x).extractLsb' 0 5)
    LaneAgree [rt, rotateRegister rt 1, rotateRegister rt 2, rotateRegister rt 3]
      (projRegs s) (projRegs t) :=
  h.multBound hword obs (st3Mult_bit24_false x)

theorem st3MultPost_encode_mask (x : Forms.SimdStructure.St3MultiplePost.Fields) :
    Forms.SimdStructure.St3MultiplePost.encode x &&& Forms.SimdStructure.St3MultiplePost.form.mask =
    Forms.SimdStructure.St3MultiplePost.form.value :=
  IsaWitness.Forms.Export.encode_mask _ Forms.SimdStructure.St3MultiplePost.data rfl x

theorem st3MultPost_encode_inj :
    Function.Injective Forms.SimdStructure.St3MultiplePost.encode :=
  IsaWitness.Forms.Export.encode_inj _ Forms.SimdStructure.St3MultiplePost.data rfl

theorem st3MultPost_bit24_false (x : Forms.SimdStructure.St3MultiplePost.Fields) :
    (Forms.SimdStructure.St3MultiplePost.encode x).getLsbD 24 = false := by
  simp only [Forms.SimdStructure.St3MultiplePost.encode, BitVec.getLsbD_append]
  simp (config := {decide := true})

theorem st3MultPost_clearTop (x : Forms.SimdStructure.St3MultiplePost.Fields) :
    (Forms.SimdStructure.St3MultiplePost.encode x).getLsbD 31 = false := by
  simp only [Forms.SimdStructure.St3MultiplePost.encode, BitVec.getLsbD_append]
  simp (config := {decide := true})

theorem st3MultPost_loadBit (x : Forms.SimdStructure.St3MultiplePost.Fields) :
    (Forms.SimdStructure.St3MultiplePost.encode x).getLsbD 22 = false := by
  simp only [Forms.SimdStructure.St3MultiplePost.encode, BitVec.getLsbD_append]
  simp (config := {decide := true})

theorem structureEntry_st3MultPost_form (h : StructureEntry real inv s t)
    (hword : ∀ f x dr w, ReachExec s f x dr w → cycleA64Word s = some w)
    (x : Forms.SimdStructure.St3MultiplePost.Fields)
    (obs : cycleA64Word s = some (Forms.SimdStructure.St3MultiplePost.encode x)) :
    let rt := targetReg ((Forms.SimdStructure.St3MultiplePost.encode x).extractLsb' 0 5)
    LaneAgree [rt, rotateRegister rt 1, rotateRegister rt 2, rotateRegister rt 3]
      (projRegs s) (projRegs t) :=
  h.multBound hword obs (st3MultPost_bit24_false x)

theorem st4Mult_encode_mask (x : Forms.SimdStructure.St4.Fields) :
    Forms.SimdStructure.St4.encode x &&& Forms.SimdStructure.St4.form.mask =
    Forms.SimdStructure.St4.form.value :=
  IsaWitness.Forms.Export.encode_mask _ Forms.SimdStructure.St4.data rfl x

theorem st4Mult_encode_inj :
    Function.Injective Forms.SimdStructure.St4.encode :=
  IsaWitness.Forms.Export.encode_inj _ Forms.SimdStructure.St4.data rfl

theorem st4Mult_bit24_false (x : Forms.SimdStructure.St4.Fields) :
    (Forms.SimdStructure.St4.encode x).getLsbD 24 = false := by
  simp only [Forms.SimdStructure.St4.encode, BitVec.getLsbD_append]
  simp (config := {decide := true})

theorem st4Mult_clearTop (x : Forms.SimdStructure.St4.Fields) :
    (Forms.SimdStructure.St4.encode x).getLsbD 31 = false := by
  simp only [Forms.SimdStructure.St4.encode, BitVec.getLsbD_append]
  simp (config := {decide := true})

theorem st4Mult_loadBit (x : Forms.SimdStructure.St4.Fields) :
    (Forms.SimdStructure.St4.encode x).getLsbD 22 = false := by
  simp only [Forms.SimdStructure.St4.encode, BitVec.getLsbD_append]
  simp (config := {decide := true})

theorem structureEntry_st4Mult_form (h : StructureEntry real inv s t)
    (hword : ∀ f x dr w, ReachExec s f x dr w → cycleA64Word s = some w)
    (x : Forms.SimdStructure.St4.Fields)
    (obs : cycleA64Word s = some (Forms.SimdStructure.St4.encode x)) :
    let rt := targetReg ((Forms.SimdStructure.St4.encode x).extractLsb' 0 5)
    LaneAgree [rt, rotateRegister rt 1, rotateRegister rt 2, rotateRegister rt 3]
      (projRegs s) (projRegs t) :=
  h.multBound hword obs (st4Mult_bit24_false x)

theorem st4MultPost_encode_mask (x : Forms.SimdStructure.St4MultiplePost.Fields) :
    Forms.SimdStructure.St4MultiplePost.encode x &&& Forms.SimdStructure.St4MultiplePost.form.mask =
    Forms.SimdStructure.St4MultiplePost.form.value :=
  IsaWitness.Forms.Export.encode_mask _ Forms.SimdStructure.St4MultiplePost.data rfl x

theorem st4MultPost_encode_inj :
    Function.Injective Forms.SimdStructure.St4MultiplePost.encode :=
  IsaWitness.Forms.Export.encode_inj _ Forms.SimdStructure.St4MultiplePost.data rfl

theorem st4MultPost_bit24_false (x : Forms.SimdStructure.St4MultiplePost.Fields) :
    (Forms.SimdStructure.St4MultiplePost.encode x).getLsbD 24 = false := by
  simp only [Forms.SimdStructure.St4MultiplePost.encode, BitVec.getLsbD_append]
  simp (config := {decide := true})

theorem st4MultPost_clearTop (x : Forms.SimdStructure.St4MultiplePost.Fields) :
    (Forms.SimdStructure.St4MultiplePost.encode x).getLsbD 31 = false := by
  simp only [Forms.SimdStructure.St4MultiplePost.encode, BitVec.getLsbD_append]
  simp (config := {decide := true})

theorem st4MultPost_loadBit (x : Forms.SimdStructure.St4MultiplePost.Fields) :
    (Forms.SimdStructure.St4MultiplePost.encode x).getLsbD 22 = false := by
  simp only [Forms.SimdStructure.St4MultiplePost.encode, BitVec.getLsbD_append]
  simp (config := {decide := true})

theorem structureEntry_st4MultPost_form (h : StructureEntry real inv s t)
    (hword : ∀ f x dr w, ReachExec s f x dr w → cycleA64Word s = some w)
    (x : Forms.SimdStructure.St4MultiplePost.Fields)
    (obs : cycleA64Word s = some (Forms.SimdStructure.St4MultiplePost.encode x)) :
    let rt := targetReg ((Forms.SimdStructure.St4MultiplePost.encode x).extractLsb' 0 5)
    LaneAgree [rt, rotateRegister rt 1, rotateRegister rt 2, rotateRegister rt 3]
      (projRegs s) (projRegs t) :=
  h.multBound hword obs (st4MultPost_bit24_false x)

end CertiFFI.Card.Execution.Memory.Faults
