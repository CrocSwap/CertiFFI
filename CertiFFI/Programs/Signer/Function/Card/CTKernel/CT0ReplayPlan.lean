/- SPDX-License-Identifier: Apache-2.0 -/
module
public meta import Lean
public import CertiFFI.Card.Interrupt.IdleSample
public import CertiFFI.Programs.Signer.Function.Runtime.EntryCard.IndexedSites
public import CertiFFI.Programs.Signer.Function.Runtime.EntryCard.RegisterSites
public import CertiFFI.Programs.Signer.Function.Runtime.EntryCard.RecordedReplay
public import CertiFFI.Programs.Signer.Function.CTKernel.Gen.CtFeNorm
public import CertiFFI.Programs.Signer.Function.CTKernel.Gen.CtFeIsZero

/-! Closed instruction dispatch for the retirement pilot. Read permissions
and clean spans come from the very step that is being replayed. -/
@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Function.Card.CTKernel.CT0ReplayPlan
open CertiFFI.Programs.Signer.Runtime.EntryCard
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Entry
open IsaWitness.Std OSWitness.Machine
set_option autoImplicit false

def Replayable (op : Listing.Op) :=
  ∀ {E : Env} {P : VA → Prop} {p : RunStep}, Retired E P p op 8 →
    BranchWord op.encode ∨ SiteProof P p op.encode

def Prefix (l : Listing.Text) (n : Nat) := ∀ k < n, Replayable (l.op k)

theorem empty (l : Listing.Text) : Prefix l 0 := fun k h => False.elim (Nat.not_lt_zero k h)

theorem snoc {l : Listing.Text} {n : Nat}
    (last : Replayable (l.op n)) (prev : Prefix l n) : Prefix l (n+1) := by
  intro k hk
  rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hk) with rfl|lt
  · exact last
  exact prev k lt

end CertiFFI.Programs.Signer.Function.Card.CTKernel.CT0ReplayPlan
end

public meta section
namespace CertiFFI.Programs.Signer.Function.Card.CTKernel.CT0ReplayPlan
open CertiFFI.Programs.Signer.Runtime.EntryCard
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Decode CertiFFI.Card.Entry
open CertiFFI.Card.Interrupt CertiFFI.Card.Interrupt.Replay
open IsaWitness.Forms.Impl.Forms.Conditional
open Lean Meta Elab Tactic

elab "replay_row" : tactic => withMainContext do
  let_expr Replayable op := (← getMainTarget) | throwError "expected Replayable"
  let tag := (← withTransparency .all (whnf op)).getAppFn.constName?.getD .anonymous
  match tag with
  | ``Listing.Op.csinc | ``Listing.Op.csel | ``Listing.Op.csinv =>
    let sel := tag == ``Listing.Op.csel
    let inv := tag == ``Listing.Op.csinv
    let root := if sel then ``Csel.data else if inv then ``Csinv.data else ``Csinc.data
    let data := mkIdent root
    let ty := mkIdent (root.getPrefix.str "Fields")
    let form := mkIdent (root.getPrefix.str "form")
    let operands := mkIdent (root.getPrefix.str "operands")
    let inc ← if sel || inv then `(term| false) else `(term| true)
    let invert ← if inv then `(term| true) else `(term| false)
    let x ← PrettyPrinter.delab (← withTransparency .all (whnf op)).appArg!
    evalTactic (← `(tactic| (
      intro E P p _
      right
      intro m a rel stop R ok h idle
      have st : Static regLimits $data := Limits.ofTest (by decide +kernel)
      refine ⟨_,$data,regLimits,($x : $ty),rfl,st,h.reads,rfl,
        by decide +kernel,by decide +kernel,?_⟩
      intro c hc
      have kit := h.kit.restrict (S := ($data).reads) fun l hl => h.reads (st.reads l hl)
      refine ReadyAt.single kit h.bt (see := ($form).seeIndex) (ks := [])
        (q := execProg (.select $inc $invert) ($operands $x)) ?_ ?_
      · cases hc with
        | head => exact ⟨false,rfl⟩
        | tail _ rest =>
          cases rest with
          | head => exact ⟨true,rfl⟩
          | tail _ more => cases more
      apply ReadyAt.bumpsOf kit
      apply ReadyAt.test kit
      all_goals apply ReadyAt.idleSample kit
      all_goals first | decide +kernel | exact idle)))
  | ``Listing.Op.cbz => evalTactic (← `(tactic| exact fun _ => .inl (.compare (by decide +kernel))))
  | ``Listing.Op.bl => evalTactic (← `(tactic| exact fun _ => .inl (.link (by decide +kernel))))
  | ``Listing.Op.ret => evalTactic (← `(tactic| exact fun _ => .inl (.ret (by decide +kernel))))
  | ``Listing.Op.condBranch => evalTactic (← `(tactic| exact fun _ => .inl (.cond (by decide +kernel))))
  | ``Listing.Op.stpPre => evalTactic (← `(tactic| (intro E P p recd; right; stp_pre_site recd)))
  | ``Listing.Op.ldpPost => evalTactic (← `(tactic| (intro E P p recd; right; ldp_post_site recd)))
  | ``Listing.Op.ldp | ``Listing.Op.stp | ``Listing.Op.ldrU | ``Listing.Op.strU =>
    evalTactic (← `(tactic| (
      intro E P p recd
      right
      intro m a rel stop R ok h _
      have valid := (show CertiFFI.Card.Entry.Access.Valid E P p _ 8 from recd.access)
      have span := valid.span
      memory_site h, span, (show CertiFFI.Card.Entry.Access.Read _ _ _ from valid.permission).clean
      all_goals first
        | exact alignedStack (valid.stack rfl)
        | change CertiFFI.Card.Walk.OpStep.baseOf m.regs.gpr m.regs.SP_EL0 _ + _ = _
          rw [h.gpr,h.sp]
          <;> rfl)))
  | _ =>
    evalTactic (← `(tactic| (
      intro E P p _
      right
      intro m a rel stop R ok h _
      have kit := h.kit
      have sub := h.reads
      have bt := h.bt
      apply Site.atInput _ kit a
      register_site kit, sub, bt)))

elab "replay_prefix" : tactic => withMainContext do
  let_expr Prefix _ count := (← getMainTarget) | throwError "expected Prefix"
  let n ← closedNat count
  for i in [:n] do
    let k := Syntax.mkNumLit (toString (n - 1 - i))
    evalTactic (← `(tactic| (refine snoc (n := $k) ?_ ?_; focus replay_row)))
  evalTactic (← `(tactic| exact empty _))

end CertiFFI.Programs.Signer.Function.Card.CTKernel.CT0ReplayPlan
end
