/- SPDX-License-Identifier: Apache-2.0 -/
module
public meta import Lean
public import IsaWitness.Release.Export.TwoRunInterruptEntryIndexedSites
public import CertiFFI.Card.Interrupt.Entry.MemorySites
public import CertiFFI.Card.Interrupt.Entry.RecordedReplay

/-! Retry proofs for loads and stores that move the base register before the access: `STR`, `STRB`, `STRH`, `LDR`,
`LDRB` and `LDRH` with `[Xn|SP, #imm]!`. Each is the post-indexed form with the offset added before the access. -/
open IsaWitness.Release.Export.KitLdpPost (baseVal)
@[expose] public noncomputable section
namespace CertiFFI.Card.Interrupt
open IsaWitness.Release.Export.Interrupt.Entry (alignedStack)
open IsaWitness.Std IsaWitness.ModelIface.Model
open IsaWitness.Forms.Impl.LdstKit
open CertiFFI.Card.Rules.Release.Export
open IsaWitness.Release.Export.KitLdpPost (baseVal)
set_option autoImplicit false

variable {R : Regs → Prop} {allow : ∀ {α : Type}, (AccessDescriptor → Mem.Call α) → Prop}
  {n t : BitVec 5} {off : BitVec 64} {dsz l₁ l₂ : Nat} {tc : Bool}

theorem AccessProgram.writePre
    (sp : n.toNat = 31 → ∀ r, R r → spBad r = false)
    (mem : ∀ r, R r → ∀ v : BitVec (dbytes dsz * 8),
      allow (fun a => Mem.Call.write (baseVal n r + off) (dbytes dsz) a v)) :
    AccessProgram R @allow .MemOp_STORE
      (IsaWitness.Release.Export.KitStorePost.storeWbProg l₁ l₂ dsz n t off false tc) := by
  refine .bump (.bump (.descriptor (.base sp ?_) fun _ => ShortReads.base _ fun _ =>
    .peek (fun _ _ h => ShortReads.data _ _ h.same) fun _ =>
      .call (fun _ _ _ => rfl) fun _ => ShortReads.writeback _ _ _))
  intro r hr
  exact .peek (fun _ _ => .call (mem r hr _) (fun _ => AccessTail.writeback _ _ _))

theorem AccessProgram.readPre {regsize : Nat} {signed : Bool}
    (sp : n.toNat = 31 → ∀ r, R r → spBad r = false)
    (mem : ∀ r, R r → allow (fun a => Mem.Call.read (baseVal n r + off) (dbytes dsz) a)) :
    AccessProgram R @allow .MemOp_LOAD
      (IsaWitness.Release.Export.KitLoadPost.loadWbProg l₁ l₂ dsz regsize signed n t off false tc) := by
  refine .bump (.bump (.descriptor (.base sp ?_) fun _ => ShortReads.base _ fun _ =>
    .call (fun _ _ _ => rfl) fun _ => ShortReads.setX _ _ (ShortReads.writeback _ _ _)))
  intro r hr
  exact .call (mem r hr) (fun _ => (AccessTail.writeback _ _ _).x)

end CertiFFI.Card.Interrupt
end

public meta section
namespace CertiFFI.Card.Interrupt.Entry
open IsaWitness.Release.Export.Interrupt.Entry (alignedStack)
open CertiFFI.Card.Walk CertiFFI.Card.Entry
open CertiFFI.Card.Interrupt CertiFFI.Card.Interrupt.Replay
open IsaWitness.Release.Export (KitStorePost.storeWbProg KitLoadPost.loadWbProg)
open IsaWitness.Std IsaWitness.Forms.Impl.Forms.LoadStore
open Lean Meta Elab Tactic

/-- One pre-indexed store of the form `form` with operands `x` and the decoder sites `ks`. The access is at base plus offset; the base is written after it. -/
elab "str_pre_row " form:ident ks:term:max x:term:max : tactic => withMainContext do
  let id := fun s => mkIdent (form.getId.eraseMacroScopes.str s)
  let (data,ty,dsz,offset) := (id "data",id "Fields",id "dsz",id "offset")
  evalTactic (← `(tactic| (
    intro E P p recd
    right
    intro m a rel stop R ok h _
    have valid := (show CertiFFI.Card.Entry.Access.Valid E P p _ _ from recd.access)
    have span := valid.span
    refine accessSingle $data ($x : $ty) indexLimits rfl
      (Limits.ofTest (by decide +kernel)) h.short (by decide +kernel) (by decide +kernel)
      h.kit h.ref h.act (by decide +kernel) (ks := $ks)
      (q := IsaWitness.Release.Export.KitStorePost.storeWbProg 4463 4464 ($dsz $x) ($x : $ty).Rn
        ($x : $ty).Rt ($offset $x) false true) (by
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

/-- One pre-indexed load of the form `form` with operands `x` and the decoder sites `ks`. The access is at base plus offset; the data register and then the base are written after it. -/
elab "ldr_pre_row " form:ident ks:term:max x:term:max : tactic => withMainContext do
  let id := fun s => mkIdent (form.getId.eraseMacroScopes.str s)
  let (data,ty,dsz,regsz,offset) := (id "data",id "Fields",id "dsz",id "regsz",id "offset")
  evalTactic (← `(tactic| (
    intro E P p recd
    right
    intro m a rel stop R ok h _
    have valid := (show CertiFFI.Card.Entry.Access.Valid E P p _ _ from recd.access)
    have span := valid.span
    have clean := (show CertiFFI.Card.Entry.Access.Read _ _ _ from valid.permission).clean
    refine accessSingle $data ($x : $ty) indexLimits rfl
      (Limits.ofTest (by decide +kernel)) h.short (by decide +kernel) (by decide +kernel)
      h.kit h.ref h.act (by decide +kernel) (ks := $ks)
      (q := IsaWitness.Release.Export.KitLoadPost.loadWbProg 4463 4464 ($dsz $x) ($regsz $x) false ($x : $ty).Rn
        ($x : $ty).Rt ($offset $x) false true) (by
          intro c hc
          cases hc with
          | head => exact ⟨false,rfl⟩
          | tail _ hc =>
            cases hc with
            | head => exact ⟨true,rfl⟩
            | tail _ hc => cases hc) (h.calls _ .MemOp_LOAD) (h.late _ _) ?_
    apply AccessProgram.readPre
    case' mem => intro r e; subst r; first
      | refine readDoubleAt span clean ?_
      | refine readWordAt span clean ?_
      | refine readAt span clean (by unfold ScalarSize; decide +kernel) ?_
    case' sp => first
      | (intro eq; apply False.elim; revert eq; decide +kernel)
      | (intro _ r e; subst r; refine h.stack _ ?_)
    all_goals first
      | exact alignedStack (valid.stack rfl)
      | change OpStep.baseOf m.regs.gpr m.regs.SP_EL0 _ + _ = _
        rw [h.gpr,h.sp]
        <;> rfl)))

end CertiFFI.Card.Interrupt.Entry
end
