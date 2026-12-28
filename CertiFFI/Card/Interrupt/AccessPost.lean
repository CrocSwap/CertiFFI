/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Interrupt.AccessProgram
public import IsaWitness.Release.Export.KitLoadPost
public import IsaWitness.Release.Export.KitStorePost

/-! The descriptor sees the original address on post-indexed scalar accesses.
The base writeback is a register-only tail after the successful memory call. -/
open IsaWitness.Release.Export.KitLdpPost (baseVal)
@[expose] public noncomputable section
namespace CertiFFI.Card.Interrupt
open IsaWitness.Std IsaWitness.ModelIface.Model
open IsaWitness.Forms.Impl.LdstKit
open CertiFFI.Card.Rules.Release.Export
open IsaWitness.Release.Export.KitLdpPost (baseVal)
set_option autoImplicit false

variable {R : Regs → Prop} {allow : ∀ {α : Type}, (AccessDescriptor → Mem.Call α) → Prop}
  {n t : BitVec 5} {off : BitVec 64} {dsz l₁ l₂ : Nat} {tc : Bool}

theorem AccessProgram.readOffset {regsize : Nat} {signed : Bool}
    (sp : n.toNat = 31 → ∀ r, R r → spBad r = false)
    (mem : ∀ r, R r → allow (fun a => Mem.Call.read (baseVal n r + off) (dbytes dsz) a)) :
    AccessProgram R @allow .MemOp_LOAD
      (loadProg l₁ l₂ dsz regsize signed n t off false false false tc) := by
  refine .bump (.bump (.descriptor (.base sp ?_) fun _ => ShortReads.base _ fun _ =>
    .call (fun _ _ _ => rfl) fun _ => ShortReads.setX _ _ ShortReads.spe))
  intro r hr
  exact .call (mem r hr) (fun _ => AccessTail.spe.x)

theorem AccessProgram.readPost {regsize : Nat} {signed : Bool}
    (sp : n.toNat = 31 → ∀ r, R r → spBad r = false)
    (mem : ∀ r, R r → allow (fun a => Mem.Call.read (baseVal n r) (dbytes dsz) a)) :
    AccessProgram R @allow .MemOp_LOAD
      (IsaWitness.Release.Export.KitLoadPost.loadWbProg l₁ l₂ dsz regsize signed n t off true tc) := by
  refine .bump (.bump (.descriptor (.base sp ?_) fun _ => ShortReads.base _ fun _ =>
    .call (fun _ _ _ => rfl) fun _ => ShortReads.setX _ _ (ShortReads.writeback _ _ _)))
  intro r hr
  exact .call (mem r hr) (fun _ => (AccessTail.writeback _ _ _).x)

theorem AccessProgram.writePost
    (sp : n.toNat = 31 → ∀ r, R r → spBad r = false)
    (mem : ∀ r, R r → ∀ v : BitVec (dbytes dsz * 8),
      allow (fun a => Mem.Call.write (baseVal n r) (dbytes dsz) a v)) :
    AccessProgram R @allow .MemOp_STORE
      (IsaWitness.Release.Export.KitStorePost.storeWbProg l₁ l₂ dsz n t off true tc) := by
  refine .bump (.bump (.descriptor (.base sp ?_) fun _ => ShortReads.base _ fun _ =>
    .peek (fun _ _ h => ShortReads.data _ _ h.same) fun _ =>
      .call (fun _ _ _ => rfl) fun _ => ShortReads.writeback _ _ _))
  intro r hr
  exact .peek (fun _ _ => .call (mem r hr _) (fun _ => AccessTail.writeback _ _ _))

end CertiFFI.Card.Interrupt
end
