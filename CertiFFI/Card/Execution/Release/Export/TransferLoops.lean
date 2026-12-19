/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Execution.Memory.Lanes.TransferSingle

@[expose] public noncomputable section
open Sail ArmFull ArmFull.Functions IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView
open IsaWitness.Forms.Impl IsaWitness.Forms.Impl.LdstKit
open IsaWitness.Cycle.Proof.User.Lanes (laneTargets multipleTargets)
open IsaWitness.Cycle.Proof.User.Faults (BranchTail)
namespace CertiFFI.Card.Execution.Memory.Lanes.Transfer
set_option autoImplicit false
set_option maxRecDepth 6000
set_option maxHeartbeats 1600000

def toSize (sz : StructureSize) : IsaWitness.Std.LdstKit.StructureSize :=
  ⟨sz.quad, match sz.lane with
    | .byte => .byte
    | .half => .half
    | .word => .word
    | .double => .double⟩

def toShape (s : StructureShape) : IsaWitness.Std.LdstKit.StructureShape :=
  ⟨s.repeats,s.registers,s.repeatsPositive,s.registersPositive⟩

theorem elements_eq (sz : StructureSize) : (toSize sz).elements = sz.elements := by
  rcases sz with ⟨q,l⟩
  cases l <;> cases q <;> rfl

theorem registers (sz : StructureSize) (base : BitVec 64) (a : AccessDescriptor)
    (e start n : Nat) (st : StructureCursor) {k : StructureCursor → Prog}
    {ts : List (Fin 32)} (h : ∀ v, LaneRun ts (k v)) :
    LaneRun (laneTargets n st.2 ++ ts)
      (IsaWitness.Forms.Impl.RangeTransfer.programFrom start n (fun _ => elementProg sz true base
        a e) st k) := by
  induction n generalizing start st with
  | zero => exact h _
  | succ n ih =>
    rw [laneTargets, List.cons_append, IsaWitness.Forms.Impl.RangeTransfer.programFrom]
    exact lane _ _ _ _ _ (ih (start + 1) (_, rotateRegister st.2 1))

theorem elements (sz : StructureSize) (base : BitVec 64) (a : AccessDescriptor)
    (count : Nat) (rt : Fin 32) (start n : Nat) (off : BitVec 64) {k : BitVec 64 → Prog}
    {ts : List (Fin 32)} (h : ∀ v, LaneRun ts (k v)) :
    LaneRun ((List.replicate n (laneTargets count rt)).flatten ++ ts)
      (IsaWitness.Forms.Impl.RangeTransfer.programFrom start n
        (fun e p rest => structureRegisters sz true base a count e (p, rt) (fun c => rest c.1))
          off k) := by
  induction n generalizing start off with
  | zero => exact h _
  | succ n ih =>
    rw [List.replicate_succ, List.flatten_cons, List.append_assoc,
      IsaWitness.Forms.Impl.RangeTransfer.programFrom]
    unfold structureRegisters IsaWitness.Forms.Impl.RangeTransfer.program
    exact registers sz base a start 0 count (off, rt) fun _ => ih (start + 1) _

theorem repeats (sz : StructureSize) (shape : StructureShape) (base : BitVec 64)
    (a : AccessDescriptor) (rt : Fin 32) (start n : Nat) (off : BitVec 64) {k : BitVec 64 → Prog}
    (h : ∀ v, LaneRun [] (k v)) : LaneRun (multipleTargets (toSize sz) (toShape shape) rt start n)
      (IsaWitness.Forms.Impl.RangeTransfer.programFrom start n
        (fun r p rest => structureElements sz true base a shape.registers (rotateRegister rt r) p
          rest)
        off k) := by
  induction n generalizing start off with
  | zero => exact h _
  | succ n ih =>
    rw [multipleTargets, elements_eq, IsaWitness.Forms.Impl.RangeTransfer.programFrom]
    unfold structureElements IsaWitness.Forms.Impl.RangeTransfer.program
    exact elements _ _ _ _ _ 0 _ _ fun _ => ih (start+1) _

theorem multipleTransfers (sz : StructureSize) (shape : StructureShape) (base : BitVec 64)
    (a : AccessDescriptor) (rt : Fin 32) (rn : BitVec 5) (post : Option (BitVec 5)) :
    LaneRun (multipleTargets (toSize sz) (toShape shape) rt 0 shape.repeats)
      (structureTransfers sz shape true base a rt 0#64 (structureExitProg rn post base)) :=
  repeats sz shape base a rt 0 shape.repeats 0#64 fun _ => finish (.structureExitProg _ _ _ _)

end CertiFFI.Card.Execution.Memory.Lanes.Transfer
