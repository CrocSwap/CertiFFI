/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Entry.Site
public import CertiFFI.Card.Walk.Listing
import CertiFFI.Card.Rules.Release.Export.Nop

/-! HINT #0 cannot finish a visit through a targetless SEE retry. -/
@[expose] public noncomputable section
namespace CertiFFI.Card.Entry
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region
open CertiFFI.Card.Rules.Release.Export
open SvebM1b S3Rebuild CardCycle
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.Translate
open IsaWitness.Std.UserView IsaWitness.ModelIface.Model
open IsaWitness.Release.Export.FormInventory (fullInventory)
open IsaWitness.Forms.Impl.Forms
set_option autoImplicit false
set_option maxRecDepth 20000
attribute [local instance] SveV1Closed.step_StepFacts SveV1Closed.arch_S3Fetch
attribute [local instance] SveV1Closed.modelFacts_ForArch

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
    exact CodeFetchView.fetchWord_of_code bytes
  have word : w = Listing.Op.nop.encode := by
    obtain ⟨s4,rf,fetch,_⟩ := reach
    obtain ⟨_,ok⟩ := IsaWitness.Cycle.Proof.S3V2.PartFetch.fetch_ok_of_reach H rf fw sc
    rw [ok] at fetch
    cases fetch
    rfl
  subst w
  have shape := Nop.nop_case (real := Rat) d cl cs hc
  have bt := site_bti IsaWitness.Export.S4.s4_fetchInstr System.Hint.form.seeIndex H reach cur.bt
  obtain ⟨_,run,_⟩ := btiShape_run _ _ _ _ shape sX (fun q h => by
    unfold btiFault at bt ⊢
    rw [h]
    exact bt)
  rw [run] at err
  cases err

end CertiFFI.Card.Entry
end
