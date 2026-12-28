/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Entry.Site
public import CertiFFI.Card.Walk.Listing
public import CertiFFI.Card.Walk.Inverted
import IsaWitness.Release.Export.TwoRunInterruptDecoderReady
import IsaWitness.Release.Export.SvebRegFormFacts
import IsaWitness.Release.Export.TwoRunNop

/-! HINT #0 cannot finish a visit through a targetless SEE retry. -/
open IsaWitness.Release.Export.SvebM1b (btiShape_run site_bti)
open IsaWitness.Release.Export.Walk (BranchOk)
open IsaWitness.Release.Export.SvebM1b (BtiShape)
open IsaWitness.Release.Export.Walk (Ready)
open IsaWitness.Release.Export.SvebM1b (reachFetchHyp)
@[expose] public noncomputable section
namespace CertiFFI.Card.Entry
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region
open CertiFFI.Card.Rules.Release.Export
open SvebM1b S3Rebuild IsaWitness.Release.Export.CardCycle
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.Translate
open IsaWitness.Std.UserView IsaWitness.ModelIface.Model
open IsaWitness.Release.Export.FormInventory (fullInventory)
open IsaWitness.Forms.Impl.Forms
set_option autoImplicit false
set_option maxRecDepth 20000
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.step_StepFacts IsaWitness.Release.Export.SveV1Closed.arch_S3Fetch
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.modelFacts_ForArch

/-- Only the zero-immediate encoding is covered. The fetch and the BTI check
both use this visit's cursor. The candidate retry successor is arbitrary. -/
theorem nopNoRetry {s : State} {code : Text}
    (cur : Cursor code s s.regs._PC Listing.Op.nop.encode) :
    ∀ t, ¬ NoTargetRetryV2 Rat fullInventory (seeReset s) t := by
  intro t
  rintro ⟨sF,sX,drawn,w,d,cs,e,s₁,e',tE,reach,cl,hc,_,err,_⟩
  have r := cur.ready
  obtain ⟨cfg,acc,_,start⟩ := r.start
  have H := start.H
  have scope : InScope (seeReset s) (seeReset s).regs._PC acc cfg := by
    cases H.tr <;> assumption
  have sc : IsaWitness.ModelIface.Arch.S3Fetch.FetchScopeF (seeReset s) :=
    ⟨H.ready.el0,H.ready.aarch64,H.hnoIllegal,r.aligned,H.ready.cfg.debugOff.mdscr.1,
      ⟨acc,cfg,H.hacc,scope⟩⟩
  obtain ⟨_,_,_,_,eq,bytes⟩ := r.code
  have fw : fetchWord? (seeReset s) (seeReset s).regs._PC = some Listing.Op.nop.encode := by
    rw [← eq]
    exact IsaWitness.Release.Export.CodeFetchView.fetchWord_of_code bytes
  have word : w = Listing.Op.nop.encode := by
    obtain ⟨s4,rf,fetch,_⟩ := reach
    obtain ⟨_,ok⟩ := IsaWitness.Cycle.Proof.S3V2.PartFetch.fetch_ok_of_reach H rf fw sc
    rw [ok] at fetch
    cases fetch
    rfl
  subst w
  have shape := IsaWitness.Release.Export.Nop.nop_case (real := Rat) d cl cs hc
  have bt := site_bti IsaWitness.Export.S4.s4_fetchInstr System.Hint.form.seeIndex H reach cur.bt
  obtain ⟨_,run,_⟩ := btiShape_run _ _ _ _ shape sX (fun q h => by
    unfold btiFault at bt ⊢
    rw [h]
    exact bt)
  rw [run] at err
  cases err

attribute [local instance] IsaWitness.Release.Export.SveV1Closed.missingSysValid

open Sail ArmFull ArmFull.Functions in
/-- HINT #0 decodes successfully at every input reached from a ready state
that takes no branch-target fault. Other encodings of the form are not covered. -/
theorem nopDecodes {s : State} {pc : BitVec 64} (r : Ready s pc Listing.Op.nop.encode)
    (bt : BranchOk s) :
    ∀ f a drawn, ReachExec (seeReset s) f a drawn Listing.Op.nop.encode →
      ∃ b, (__DecodeA64 (real := Rat) a.regs._PC.toNat Listing.Op.nop.encode : SailM Unit) a =
        .ok () b := by
  intro f a drawn reach
  obtain ⟨_,_,_,start⟩ := r.start
  have ready := IsaWitness.Release.Export.Interrupt.decoderReady (reachFetchHyp start.H) reach
    System.Hint.form (by decide +kernel) (by decide +kernel)
  have valid := (IsaWitness.Forms.Export.Inventory.fullInstance IsaWitness.Release.Export.SveV1Closed.I0 IsaWitness.Release.Export.SveV1Closed.hI0).valid
    System.Hint.form System.Hint.data rfl
  obtain ⟨c,hc,ctx⟩ := valid.covers a ready
  have step := valid.step
  simp only [FormData.Step,show System.Hint.data.lawful = false from rfl,
    Bool.false_eq_true,↓reduceIte] at step
  have shape : BtiShape System.Hint.form.seeIndex [4018] .done
      (c.prog Rat (⟨0#4,0#3,by decide +kernel⟩ : System.Hint.Fields)) := by
    rcases List.mem_cons.1 hc with rfl | hc
    · exact ⟨false,rfl⟩
    rcases List.mem_cons.1 hc with rfl | hc
    · exact ⟨true,rfl⟩
    cases hc
  have off := site_bti IsaWitness.Export.S4.s4_fetchInstr System.Hint.form.seeIndex start.H reach bt
  obtain ⟨b,run,_⟩ := btiShape_run _ _ _ _ shape a (fun q h => by
    unfold btiFault at off ⊢
    rw [h]
    exact off)
  exact ⟨b,(step c hc Rat _ _ a ready ctx).trans run⟩

/-- The form-wide no-retry check, or exactly HINT #0. -/
def NoRetryWord (w : BitVec 32) : Prop :=
  IsaWitness.Release.Export.CardNoRetry.NonRaiserWord w = true ∨ w = Listing.Op.nop.encode

open Sail ArmFull ArmFull.Functions OSWitness.Machine in
/-- Both kinds of word give the same end of the reference decode. -/
theorem NoRetryWord.ended {s t : State} {pc : BitVec 64} {w : BitVec 32} (nr : NoRetryWord w)
    (r : Ready s pc w) (bt : BranchOk s)
    (cycle : SailCycleV42 Rat s t) (el : t.regs.PSTATE.EL = 0#2) :
    ∃ a b, ∃ d : DecodedForm fullInventory, Decoded s t w a b d ∧
      ((__DecodeA64 (real := Rat) a.regs._PC.toNat w : SailM Unit) a = .ok () b →
        (∀ l : Loc, (∀ y ∈ IsaWitness.Std.Cycle.InstrFrame.endFp, y.overlaps l = false) →
          Agree [l] b.regs t.regs) ∧ BttNotReset b.regs) := by
  rcases nr with nr | rfl
  · exact CertiFFI.Card.Walk.Ready.ended r nr cycle el
  · exact CertiFFI.Card.Walk.Ready.endedOfSuccess r (nopDecodes r bt) cycle el

end CertiFFI.Card.Entry
end
