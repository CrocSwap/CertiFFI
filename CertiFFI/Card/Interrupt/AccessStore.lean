/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Interrupt.AccessProgram

/-! Scalar stores at an unscaled immediate or at a register offset. Neither
form writes the base back, so the tail after the memory call is empty. -/
open IsaWitness.Release.Export.KitLdpPost (baseVal)
@[expose] public noncomputable section
namespace CertiFFI.Card.Interrupt
open IsaWitness.Std IsaWitness.ModelIface.Model
open IsaWitness.Forms.Impl.LdstKit
open CertiFFI.Card.Rules.Release.Export
open CertiFFI.Card.Rules.Release.Export.LineCert
open IsaWitness.Release.Export.KitLdpPost (baseVal)
set_option autoImplicit false

variable {R : Regs → Prop} {allow : ∀ {α : Type}, (AccessDescriptor → Mem.Call α) → Prop}
  {n t : BitVec 5} {dsz : Nat}

theorem AccessProgram.writeOffset {off : BitVec 64} {l₁ l₂ : Nat} {tc : Bool}
    (sp : n.toNat = 31 → ∀ r, R r → spBad r = false)
    (mem : ∀ r, R r → ∀ v : BitVec (dbytes dsz * 8),
      allow (fun a => Mem.Call.write (baseVal n r + off) (dbytes dsz) a v)) :
    AccessProgram R @allow .MemOp_STORE
      (storeProg l₁ l₂ dsz n t off false false false false tc) := by
  refine .bump (.bump (.descriptor (.base sp ?_) fun _ => ShortReads.base _ fun _ =>
    .peek (fun _ _ h => ShortReads.data _ _ h.same) fun _ => .call (fun _ _ _ => rfl) fun _ => ShortReads.spe))
  intro r hr
  exact .peek (fun _ _ => .call (mem r hr _) (fun _ => AccessTail.spe))

theorem AccessProgram.writeIndexed {rm : BitVec 5} {ext : ExtendType} {sh : Nat}
    (sp : n.toNat = 31 → ∀ r, R r → spBad r = false)
    (mem : ∀ r, R r → ∀ r', R r' → ∀ v : BitVec (dbytes dsz * 8),
      allow (fun a => Mem.Call.write
        (baseVal n r + (SingleMode.reg rm ext sh).offset r') (dbytes dsz) a v)) :
    AccessProgram R @allow .MemOp_STORE
      (storeSingleProg (.reg rm ext sh) dsz n t) := by
  refine .peek (fun _ _ h => ShortReads.x _ h.same) (fun r' hr' => .bumps _ (.bump (.bump
    (.descriptor (.base sp ?_) fun _ => ShortReads.base _ fun _ =>
    .peek (fun _ _ h => ShortReads.data _ _ h.same) fun _ => .call (fun _ _ _ => rfl) fun _ => ShortReads.spe))))
  intro r hr
  exact .peek (fun _ _ => .call (mem r hr r' hr' _) (fun _ => AccessTail.spe))

end CertiFFI.Card.Interrupt
end
