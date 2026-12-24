/- SPDX-License-Identifier: Apache-2.0 -/
module
public meta import Lean
public import CertiFFI.Programs.Signer.Function.Runtime.EntryCard.IndexedSites
public import CertiFFI.Programs.Signer.Function.Runtime.EntryCard.MemorySites
public import CertiFFI.Programs.Signer.Function.Runtime.EntryCard.RecordedReplay

/-! Retry proof for `STR Xt, [Xn|SP, #imm]!`. It is the post-indexed store with the offset added before the access. -/
@[expose] public noncomputable section
namespace CertiFFI.Card.Interrupt
open IsaWitness.Std IsaWitness.ModelIface.Model
open IsaWitness.Forms.Impl.LdstKit
open CertiFFI.Card.Rules.Release.Export
open KitLdpPost (baseVal)
set_option autoImplicit false

variable {R : Regs → Prop} {allow : ∀ {α : Type}, (AccessDescriptor → Mem.Call α) → Prop}
  {n t : BitVec 5} {off : BitVec 64} {dsz l₁ l₂ : Nat} {tc : Bool}

theorem AccessProgram.writePre
    (sp : n.toNat = 31 → ∀ r, R r → spBad r = false)
    (mem : ∀ r, R r → ∀ v : BitVec (dbytes dsz * 8),
      allow (fun a => Mem.Call.write (baseVal n r + off) (dbytes dsz) a v)) :
    AccessProgram R @allow .MemOp_STORE
      (KitStorePost.storeWbProg l₁ l₂ dsz n t off false tc) := by
  refine .bump (.bump (.descriptor (.base sp ?_) fun _ => ShortReads.base _ fun _ =>
    .peek (fun _ _ h => ShortReads.data _ _ h) fun _ =>
      .call (fun _ _ _ => rfl) fun _ => ShortReads.writeback _ _ _))
  intro r hr
  exact .peek (fun _ _ => .call (mem r hr _) (fun _ => AccessTail.writeback _ _ _))

end CertiFFI.Card.Interrupt
end

public meta section
namespace CertiFFI.Programs.Signer.Runtime.EntryCard
open CertiFFI.Card.Walk CertiFFI.Card.Entry
open CertiFFI.Card.Interrupt CertiFFI.Card.Interrupt.Replay
open CertiFFI.Card.Rules.Release.Export (KitStorePost.storeWbProg)
open IsaWitness.Std IsaWitness.Forms.Impl.Forms.LoadStore
open Lean Meta Elab Tactic

/-- One pre-indexed store with operands `x`. The access is at base plus offset; the base is written after it. -/
elab "str_pre_row " x:term : tactic => withMainContext do
  evalTactic (← `(tactic| (
    intro E P p recd
    right
    intro m a rel stop R ok h _
    have valid := (show CertiFFI.Card.Entry.Access.Valid E P p _ _ from recd.access)
    have span := valid.span
    refine accessSingle StrImmPre.data ($x : StrImmPre.Fields) indexLimits rfl
      (Limits.ofTest (by decide +kernel)) h.short (by decide +kernel) (by decide +kernel)
      h.kit h.bt (by decide +kernel) (ks := [4522,4523,4524])
      (q := KitStorePost.storeWbProg 4463 4464 (StrImmPre.dsz $x) ($x : StrImmPre.Fields).Rn
        ($x : StrImmPre.Fields).Rt (StrImmPre.offset $x) false true) (by
          intro c hc
          cases hc with
          | head => exact ⟨false,rfl⟩
          | tail _ hc =>
            cases hc with
            | head => exact ⟨true,rfl⟩
            | tail _ hc => cases hc) (h.calls _ .MemOp_STORE) (h.late _ _) ?_
    apply AccessProgram.writePre
    case' mem => intro r e; subst r; refine writeAt span (by unfold ScalarSize; decide +kernel) ?_
    case' sp => first
      | (intro eq; apply False.elim; revert eq; decide +kernel)
      | (intro _ r e; subst r; refine h.stack _ ?_)
    all_goals first
      | exact alignedStack (valid.stack rfl)
      | change OpStep.baseOf m.regs.gpr m.regs.SP_EL0 _ + _ = _
        rw [h.gpr,h.sp]
        <;> rfl)))

end CertiFFI.Programs.Signer.Runtime.EntryCard
end
