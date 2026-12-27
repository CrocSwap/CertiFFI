/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Execution.Release.Export.StructureCase
public import CertiFFI.Card.Execution.Release.Export.FullCensus
public import CertiFFI.Card.Execution.Cycle.Export.SimdStructL5BP1

open IsaWitness.Release.Export.Faults (FaultArg FaultOrder)
@[expose] public noncomputable section
open IsaWitness.Std IsaWitness.ModelIface.Model IsaWitness.Forms
open IsaWitness.Forms.Impl IsaWitness.Forms.Impl.LdstKit
open IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof
open IsaWitness.Cycle.Proof.User.Effects CertiFFI.Card.Execution.Proof.Effects IsaWitness.Cycle.Proof.User.Lanes CertiFFI.Card.Execution.Proof.Lanes
open IsaWitness.Release.Export.FormInventory CertiFFI.Card.Execution.Release.Export.Retry CertiFFI.Card.Execution.Release.Export.Faults
namespace CertiFFI.Card.Execution.Memory.Lanes.StoreOrder
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

private theorem noArgs {p : Prog} (h : p.Calls []) : ∀ G, p.CallArgs @FaultArg G := by
  induction h with
  | done | raise => intro _; trivial
  | setRegs _ ih | bump _ ih | skip _ ih => intro _; exact ih _
  | peek _ ih | choose _ ih => intro _ v; exact ih v _
  | test _ _ a b => intro _; exact ⟨a _,b _⟩
  | call hk _ ih =>
    intro _
    exact ⟨fun s _ => (nomatch hk s),fun v => ih v _⟩

theorem finish (rn : BitVec 5) (post : Option (BitVec 5)) (base stride : BitVec 64) :
    FaultOrder (structureExitProg rn post base stride) :=
  ⟨errorOrder_structureExitProg _ _ _ _, noArgs (structureExitProg_quiet _ _ _ _).1⟩

theorem peek {α : Type} {f : Regs → α} {k : α → Prog} (h : ∀ v, FaultOrder (k v)) :
    FaultOrder (.peek f k) := ⟨fun v => (h v).1, fun _ v => (h v).2 _⟩

theorem skip {ks : Regs → List Nat} {p : Prog} (h : FaultOrder p) :
    FaultOrder (.skip ks p) := ⟨h.1,fun _ => h.2 _⟩

theorem base (rn : BitVec 5) {k : BitVec 64 → Prog} (h : ∀ b, FaultOrder (k b)) :
    FaultOrder (baseProg rn k) := by
  unfold baseProg
  split
  · exact IsaWitness.Release.Export.Faults.FaultOrder.closed.bump (skip (IsaWitness.Release.Export.Faults.FaultOrder.closed.test
      (IsaWitness.Release.Export.Faults.FaultOrder.call (fun _ h => h) (fun _ => trivial) (fun _ => peek h)) (peek h)))
  · exact peek h

theorem start (sites : List Nat) (rn : BitVec 5) (tag : Bool)
    {k : AccessDescriptor → BitVec 64 → Prog} (next : ∀ acc addr, FaultOrder (k acc addr)) :
    FaultOrder (structureBaseProg sites false rn tag k) :=
  IsaWitness.Release.Export.Faults.FaultOrder.adv (IsaWitness.Release.Export.Faults.FaultOrder.closed.bumps sites
    (IsaWitness.Release.Export.Faults.FaultOrder.choice fun _ => skip (peek fun acc => base rn (next acc))))

theorem store (sz : StructureSize) (e : Nat) (rt : Fin 32) (addr : BitVec 64)
    (acc : AccessDescriptor) {k : Prog} (h : FaultOrder k) :
    FaultOrder (storeStructureLane sz e rt addr acc k) :=
  peek fun _ => IsaWitness.Release.Export.Faults.FaultOrder.call (fun _ h => h) (fun _ => trivial) (fun _ => h)

theorem single (f : SingleStructureFormat false) (rn : BitVec 5)
    (post : Option (BitVec 5)) (rt : Fin 32) :
    FaultOrder (singleStructureProg false f rn post rt) := by
  unfold singleStructureProg
  apply start
  intro a b
  cases f
  exact store _ _ _ _ _ (finish _ _ _ _)

theorem singleN (n : Nat) (f : SingleStructureFormat false) (rn : BitVec 5)
    (post : Option (BitVec 5)) (rt : Fin 32) :
    FaultOrder (singleStructureNProg n false f rn post rt) := by
  unfold singleStructureNProg
  apply start
  intro a b
  cases f
  unfold transferLoopProg
  apply Impl.RangeTransfer.program_property FaultOrder
  · intro i st k next; exact store _ _ _ _ _ (next _)
  · exact fun _ => finish _ _ _ _

theorem mult (sz : StructureSize) (shape : StructureShape) (rn : BitVec 5)
    (rt : Fin 32) (post : Option (BitVec 5)) :
    FaultOrder (structureBaseProg [4362,4363,4364] false rn (structureTag rn post)
      (fun a b => structureTransfers sz shape false b a rt 0#64
        (structureExitProg rn post b))) := by
  apply start
  intro a b
  apply structureTransfers_property FaultOrder
  · intro e st k next; exact store _ _ _ _ _ (next _)
  · exact fun _ => finish _ _ _ _

end CertiFFI.Card.Execution.Memory.Lanes.StoreOrder
