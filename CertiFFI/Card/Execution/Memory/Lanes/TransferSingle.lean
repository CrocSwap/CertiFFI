/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Execution.Memory.Lanes.TransferWrite

@[expose] public noncomputable section
open Sail ArmFull ArmFull.Functions IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView
open IsaWitness.Forms.Impl IsaWitness.Forms.Impl.LdstKit
open IsaWitness.Cycle.Proof.User.Lanes (laneTargets multipleTargets)
open IsaWitness.Cycle.Proof.User.Faults (BranchTail)
namespace CertiFFI.Card.Execution.Memory.Lanes.Transfer
set_option autoImplicit false
set_option maxRecDepth 6000
set_option maxHeartbeats 1600000

abbrev LaneRun (ts : List (Fin 32)) := Transfer ts false

theorem lane {ts : List (Fin 32)} (sz : StructureSize) (e : Nat) (rt : Fin 32)
    (addr : BitVec 64) (acc : AccessDescriptor) {k : Prog} (h : LaneRun ts k) :
    LaneRun (rt :: ts) (loadStructureLane sz e rt addr acc k) :=
  peek fun _ => read rt _ _ _ fun _ => writeThen rt _ h

theorem lanes (w : StructureLaneSize) (idx : Nat) (base : BitVec 64) (acc : AccessDescriptor)
    (start n : Nat) (st : BitVec 64 × Fin 32) {k : BitVec 64 × Fin 32 → Prog}
    (h : ∀ v, LaneRun [] (k v)) : LaneRun (laneTargets n st.2)
      (IsaWitness.Forms.Impl.RangeTransfer.programFrom start n (laneStepProg w true idx base acc)
        st k) := by
  induction n generalizing start st with
  | zero => exact h _
  | succ n ih =>
    rw [laneTargets, IsaWitness.Forms.Impl.RangeTransfer.programFrom]
    exact lane _ _ _ _ _ (ih (start+1) (_, nextVectorReg st.2))

theorem replicate (sz : StructureSize) (base : BitVec 64) (acc : AccessDescriptor)
    (start n : Nat) (st : BitVec 64 × Fin 32) {k : BitVec 64 × Fin 32 → Prog}
    (h : ∀ v, LaneRun [] (k v)) : LaneRun (laneTargets n st.2)
      (IsaWitness.Forms.Impl.RangeTransfer.programFrom start n (replicateStepProg sz base acc) st
        k) := by
  induction n generalizing start st with
  | zero => exact h _
  | succ n ih =>
    rw [laneTargets, IsaWitness.Forms.Impl.RangeTransfer.programFrom]
    exact read _ _ _ _ fun _ => writeThen _ _ (ih (start+1) (_, nextVectorReg st.2))

theorem singleTransfers (n : Nat) (f : SingleStructureFormat true) (rt : Fin 32)
    (base : BitVec 64) (a : AccessDescriptor) (rn : BitVec 5) (post : Option (BitVec 5)) :
    LaneRun (laneTargets n rt) (transferLoopProg n true f rt base a (structureExitProg rn post
      base)) := by
  cases f with
  | lane w i =>
    exact lanes w i.val base a 0 n (0#64, rt) (k := fun st => structureExitProg rn post base st.1)
      fun _ => finish (.structureExitProg _ _ _ _)
  | replicate sz =>
    exact replicate sz base a 0 n (0#64, rt) (k := fun st => structureExitProg rn post base st.1)
      fun _ => finish (.structureExitProg _ _ _ _)

end CertiFFI.Card.Execution.Memory.Lanes.Transfer
