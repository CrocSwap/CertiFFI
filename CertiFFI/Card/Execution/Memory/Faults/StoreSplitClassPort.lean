/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Execution.Memory.Faults.StructureStoreSummary
public import IsaWitness.Release.Export.InstructionFacts.Instruction.Lanes.Ld1LanePort
public import IsaWitness.Release.Export.InstructionFacts.Instruction.Lanes.Ld2LanePort
public import IsaWitness.Release.Export.InstructionFacts.Instruction.Lanes.Ld3LanePort
public import IsaWitness.Release.Export.InstructionFacts.Instruction.Lanes.Ld4LanePort

open IsaWitness.Release.Export.Memory.Faults (st1Mult_bit24_false st2Mult_bit24_false st3Mult_bit24_false st4Mult_bit24_false)
@[expose] public noncomputable section

/-! # User Lane L5B (`M3`): `StoreSplitClassPort` — real `St1..St4` vs `Ld1..Ld4` word separation -/

open IsaWitness
open IsaWitness.Release.Instruction.Faults
open Sail ArmFull
open IsaWitness.ModelIface.Model
open IsaWitness.Forms.Impl
open IsaWitness.Std

namespace CertiFFI.Card.Execution.Memory.Faults
set_option autoImplicit false

theorem st1Lane_ne_ld1Lane (x : Forms.SimdStructure.St1Lane.Fields)
    (y : Forms.SimdStructure.Ld1Lane.Fields) :
    Forms.SimdStructure.St1Lane.encode x ≠ Forms.SimdStructure.Ld1Lane.encode y := by
  intro h
  have hs := st1Lane_loadBit x
  have hl : (Forms.SimdStructure.Ld1Lane.encode y).getLsbD 22 = true := by
    simp only [Forms.SimdStructure.Ld1Lane.encode, BitVec.getLsbD_append]
    simp (config := {decide := true})
  rw [h, hl] at hs
  cases hs

theorem st2Lane_ne_ld2Lane (x : Forms.SimdStructure.St2Lane.Fields)
    (y : Forms.SimdStructure.Ld2Lane.Fields) :
    Forms.SimdStructure.St2Lane.encode x ≠ Forms.SimdStructure.Ld2Lane.encode y := by
  intro h
  have hs := st2Lane_loadBit x
  have hl : (Forms.SimdStructure.Ld2Lane.encode y).getLsbD 22 = true := by
    simp only [Forms.SimdStructure.Ld2Lane.encode, BitVec.getLsbD_append]
    simp (config := {decide := true})
  rw [h, hl] at hs
  cases hs

theorem st3Lane_ne_ld3Lane (x : Forms.SimdStructure.St3Lane.Fields)
    (y : Forms.SimdStructure.Ld3Lane.Fields) :
    Forms.SimdStructure.St3Lane.encode x ≠ Forms.SimdStructure.Ld3Lane.encode y := by
  intro h
  have hs := st3Lane_loadBit x
  have hl : (Forms.SimdStructure.Ld3Lane.encode y).getLsbD 22 = true := by
    simp only [Forms.SimdStructure.Ld3Lane.encode, BitVec.getLsbD_append]
    simp (config := {decide := true})
  rw [h, hl] at hs
  cases hs

theorem st4Lane_ne_ld4Lane (x : Forms.SimdStructure.St4Lane.Fields)
    (y : Forms.SimdStructure.Ld4Lane.Fields) :
    Forms.SimdStructure.St4Lane.encode x ≠ Forms.SimdStructure.Ld4Lane.encode y := by
  intro h
  have hs := st4Lane_loadBit x
  have hl : (Forms.SimdStructure.Ld4Lane.encode y).getLsbD 22 = true := by
    simp only [Forms.SimdStructure.Ld4Lane.encode, BitVec.getLsbD_append]
    simp (config := {decide := true})
  rw [h, hl] at hs
  cases hs

theorem st1Mult_ne_st1Lane (x : Forms.SimdStructure.St1.Fields)
    (y : Forms.SimdStructure.St1Lane.Fields) :
    Forms.SimdStructure.St1.encode x ≠ Forms.SimdStructure.St1Lane.encode y := by
  intro h
  have hm := st1Mult_bit24_false x
  have hl : (Forms.SimdStructure.St1Lane.encode y).getLsbD 24 = true := by
    simp only [Forms.SimdStructure.St1Lane.encode, BitVec.getLsbD_append]
    simp (config := {decide := true})
  rw [h, hl] at hm
  cases hm

theorem st2Mult_ne_st2Lane (x : Forms.SimdStructure.St2.Fields)
    (y : Forms.SimdStructure.St2Lane.Fields) :
    Forms.SimdStructure.St2.encode x ≠ Forms.SimdStructure.St2Lane.encode y := by
  intro h
  have hm := st2Mult_bit24_false x
  have hl : (Forms.SimdStructure.St2Lane.encode y).getLsbD 24 = true := by
    simp only [Forms.SimdStructure.St2Lane.encode, BitVec.getLsbD_append]
    simp (config := {decide := true})
  rw [h, hl] at hm
  cases hm

theorem st3Mult_ne_st3Lane (x : Forms.SimdStructure.St3.Fields)
    (y : Forms.SimdStructure.St3Lane.Fields) :
    Forms.SimdStructure.St3.encode x ≠ Forms.SimdStructure.St3Lane.encode y := by
  intro h
  have hm := st3Mult_bit24_false x
  have hl : (Forms.SimdStructure.St3Lane.encode y).getLsbD 24 = true := by
    simp only [Forms.SimdStructure.St3Lane.encode, BitVec.getLsbD_append]
    simp (config := {decide := true})
  rw [h, hl] at hm
  cases hm

theorem st4Mult_ne_st4Lane (x : Forms.SimdStructure.St4.Fields)
    (y : Forms.SimdStructure.St4Lane.Fields) :
    Forms.SimdStructure.St4.encode x ≠ Forms.SimdStructure.St4Lane.encode y := by
  intro h
  have hm := st4Mult_bit24_false x
  have hl : (Forms.SimdStructure.St4Lane.encode y).getLsbD 24 = true := by
    simp only [Forms.SimdStructure.St4Lane.encode, BitVec.getLsbD_append]
    simp (config := {decide := true})
  rw [h, hl] at hm
  cases hm

end CertiFFI.Card.Execution.Memory.Faults
