/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Execution.Memory.Lanes.PrefixDecode
public import CertiFFI.Card.Execution.Release.Export.SimdStructL5AP4

@[expose] public noncomputable section
open IsaWitness
open Sail ArmFull IsaWitness.Std IsaWitness.Std.Cycle
open IsaWitness.Forms.Impl IsaWitness.Forms.Impl.Forms.SimdStructure
open IsaWitness.Cycle.Proof.User.Lanes (structureTargets targetReg formsStructureLoads)
namespace CertiFFI.Card.Execution.Memory.Lanes.Prefix
set_option autoImplicit false
set_option maxRecDepth 6000
set_option maxHeartbeats 1600000

open IsaWitness.Cycle.Proof.User.Lanes (multipleTargets)
open IsaWitness.Forms.Impl.LdstKit

theorem sizeMatch : ∀ (q : BitVec 1) (sz : BitVec 2),
    Transfer.toSize (memorySize q sz) = IsaWitness.Cycle.Proof.User.Lanes.memorySize q sz := by
  intro q sz
  unfold memorySize Forms.SimdStructure.memoryLane IsaWitness.Cycle.Proof.User.Lanes.memorySize
    IsaWitness.Cycle.Proof.User.Lanes.memoryLane
  split <;> first | rfl | split <;> first | rfl | split <;> rfl

theorem shapeMatch (op : BitVec 4) (sz : BitVec 2) (q : BitVec 1) :
    IsaWitness.Cycle.Proof.User.Lanes.multipleFormat op sz q =
      (multipleFormat op sz q).map Transfer.toShape := by
  unfold multipleFormat multipleShape IsaWitness.Cycle.Proof.User.Lanes.multipleFormat
    IsaWitness.Cycle.Proof.User.Lanes.multipleShape
  cases hb : (sz +++ q == 6#3) <;> repeat' first | rfl | split

theorem schedule {w : BitVec 32} {q : BitVec 1} {sz : BitVec 2} {rt : BitVec 5}
    {op : BitVec 4} {shape : StructureShape}
    (bit : w.getLsbD 24 = false) (hr : w.extractLsb' 0 5 = rt)
    (hs : w.extractLsb' 10 2 = sz) (hq : w.extractLsb' 30 1 = q)
    (ho : w.extractLsb' 12 4 = op) (hf : multipleFormat op sz q = some shape) :
    structureTargets w =
      multipleTargets (Transfer.toSize (memorySize q sz)) (Transfer.toShape shape)
        (targetReg rt) 0 shape.repeats := by
  simp only [structureTargets, bit, hr, hs, hq, ho, shapeMatch, hf, sizeMatch,
    Bool.false_eq_true, ↓reduceIte, Option.map_some]
  rfl

end CertiFFI.Card.Execution.Memory.Lanes.Prefix
