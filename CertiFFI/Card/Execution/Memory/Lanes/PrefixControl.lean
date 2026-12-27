/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Cycle.Export.InstructionFacts.Proof.User.RegisterProjection
public import CertiFFI.Card.Execution.Memory.Lanes.Prefix
import IsaWitness.ModelIface.Arch.Export.UserEntryVlow
import IsaWitness.ModelIface.Step.Export.UserSvc
import IsaWitness.Release.Export.SveV1.Step
import IsaWitness.Release.Export.InstructionFacts.S3V2Wiring
import IsaWitness.ModelIface.Arch.Export.UserEntryFlags
import IsaWitness.ModelIface.Step.Export.UserBti
import IsaWitness.ModelIface.Step.Export.UserSyncEnd
import IsaWitness.ModelIface.Step.Export.S3Undef

open IsaWitness.Release.Export.Faults (simpleKinds)
@[expose] public noncomputable section
open IsaWitness.Cycle.Proof.User.Faults
open IsaWitness.Release
open IsaWitness.Release.Export.FormInventory
open IsaWitness.Release.Instruction.Lanes
open Sail ArmFull ArmFull.Functions
open IsaWitness.Release.Export.FormInventory CertiFFI.Card.Execution.Release.Export.Retry
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.UserView
open IsaWitness.Std.Release IsaWitness.Std.Exception IsaWitness.Cycle.Proof.User CertiFFI.Card.Execution.Proof
open CertiFFI.Card.Execution.Release.Export.Faults
namespace CertiFFI.Card.Execution.Memory.Lanes
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

local instance : IsaWitness.ModelIface.Step.StepFacts := SveV1.stepSupplier
local instance : IsaWitness.Cycle.Proof.S3V2Top.Leaves := s3V2Leaves_of_remaining
local instance : IsaWitness.Cycle.Proof.S3V2Top.Facts fullInventory :=
  s3V2Facts_of_remaining fullInstance rfl

open IsaWitness.Cycle.Proof.User.Lanes IsaWitness.Cycle.Proof.User.Effects CertiFFI.Card.Execution.Proof.Effects
open IsaWitness.Cycle.Proof.User.Faults (BranchTail projRegs_of_execInvP)
open IsaWitness.Std.Cycle.Proof.S3V2Surge
open IsaWitness.Forms.Impl.SimdControlFacts

open IsaWitness.Forms
open IsaWitness.Forms.Impl IsaWitness.Forms.Impl.LdstKit
namespace Prefix
variable {ts : List (Fin 32)}

theorem done : Prefix ts .done := by
  intro W x back mem hd calls sets frames safe G args s hg hi e u err
  cases err

theorem fail : Prefix ts (.raise (fun _ => .Error_Undefined ())) := by
  intro W x back mem hd calls sets frames safe G args s hg hi e u err
  cases err
  exact .inl (projRegs_of_execInvP hi)

theorem streaming : Prefix ts Impl.SimdAccess.streamingTrap :=
  IsaWitness.Forms.Kit.Raises.Facts.streamingTrap (closed ts)
    (fun _ => choice fun _ => choice fun _ => choice fun _ =>
    (by
        apply call
        · intro s; simp [Call.kind, Exc.kind, simpleKinds]
        · exact fun _ h => h
        · exact fun _ => And.intro rfl rfl
        · exact fun _ => done))

theorem adv {p : Prog} (h : Prefix ts p) : Prefix ts (Impl.SimdAccess.checkAdvSimd p) :=
  IsaWitness.Forms.Kit.Raises.Facts.checkFpen (closed ts)
    (IsaWitness.Forms.Kit.Raises.Facts.checkStreaming (closed ts) h streaming)
    (fun _ => (by
        apply call
        · intro s; simp [Call.kind, Exc.kind, simpleKinds]
        · exact fun _ h => h
        · exact fun _ => trivial
        · exact fun _ => done)) fail

theorem base (rn : BitVec 5) {k : BitVec 64 → Prog} (h : ∀ a, Prefix ts (k a)) :
    Prefix ts (baseProg rn k) := by
  unfold baseProg
  split
  · exact (closed ts).bump (skip ((closed ts).test
      ((by
        apply call
        · intro s; simp [Call.kind, Exc.kind, simpleKinds]
        · exact fun _ h => h
        · exact fun _ => trivial
        · exact fun _ => peek h)) (peek h)))
  · exact peek h

theorem start (sites : List Nat) (rn : BitVec 5) (tag : Bool)
    {k : AccessDescriptor → BitVec 64 → Prog} (next : ∀ acc addr, Prefix ts (k acc addr)) :
    Prefix ts (structureBaseProg sites true rn tag k) :=
  adv ((closed ts).bumps sites (choice fun _ => skip (peek fun acc => base rn (next acc))))

theorem singleN (n : Nat) (f : SingleStructureFormat true) (rn : BitVec 5)
    (post : Option (BitVec 5)) (rt : Fin 32) :
    Prefix (laneTargets n rt) (singleStructureNProg n true f rn post rt) := by
  unfold singleStructureNProg
  apply start
  exact fun a b => loop (Transfer.singleTransfers n f rt b a rn post)

theorem single (f : SingleStructureFormat true) (rn : BitVec 5)
    (post : Option (BitVec 5)) (rt : Fin 32) :
    Prefix (laneTargets 1 rt) (singleStructureProg true f rn post rt) := by
  unfold singleStructureProg
  apply start
  intro a b
  cases f with
  | lane w i => exact loop (Transfer.lane _ _ _ _ _
      (Transfer.finish (.structureExitProg _ _ _ _)))
  | replicate sz => exact loop (Transfer.read _ _ _ _ fun _ =>
      Transfer.writeThen _ _ (Transfer.finish (.structureExitProg _ _ _ _)))

theorem mult (sz : StructureSize) (shape : StructureShape) (rn : BitVec 5)
    (rt : Fin 32) (post : Option (BitVec 5)) :
    Prefix (multipleTargets (Transfer.toSize sz) (Transfer.toShape shape) rt 0 shape.repeats)
      (match post with
       | none => structureProg sz shape true rn rt
       | some rm => structurePostProg sz shape rn rm rt) := by
  cases post with
  | none =>
    exact start [4362,4363,4364] rn (rn.toNat != 31)
      (k := fun a b => structureTransfers sz shape true b a rt 0#64 (structureExitProg rn none b))
      fun a b => loop (Transfer.multipleTransfers sz shape b a rt rn none)
  | some rm =>
    unfold structurePostProg
    apply start
    exact fun a b => loop (Transfer.multipleTransfers sz shape b a rt rn (some rm))

end Prefix
end CertiFFI.Card.Execution.Memory.Lanes
