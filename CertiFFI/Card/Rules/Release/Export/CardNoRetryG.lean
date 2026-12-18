/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.FormInventory
public import CertiFFI.Card.Rules.Release.Export.CardNoRetry
public import CertiFFI.Card.Rules.Release.Export.CardCore
import IsaWitness.ModelIface.Step.Export.CallNoSee
import IsaWitness.Release.Export.InstructionFacts.S3V2Wiring
/-!
# IsaWitness.Release.Export.CardNoRetryG

D2d for a generic forms instance. `not_noTargetRetryG` is `CardNoRetry.not_noTargetRetry` with
`fullInventory` replaced by `canon I hI`, the inventory a card generic over `I` states its S3
bundle with. The data is `Export.data` either way, so the case lists and the non-raiser
classification are the same.
-/

@[expose] public section
open IsaWitness.Release.Export.FormInventory
open CertiFFI.Card.Rules.Release.Export.CardCycle
open CertiFFI.Card.Rules.Release.Export.CardProgress
set_option autoImplicit false

namespace CertiFFI.Card.Rules.Release.Export.CardNoRetryG
open IsaWitness.ModelIface.Model
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.Release
open IsaWitness.Cycle.Proof.S3V2 IsaWitness.Cycle.Proof.User.Entry
open IsaWitness.ModelIface.Arch.S3Fetch IsaWitness.Std.UserView

variable {Q : ∀ {α : Type}, State → Call α → Prop} {V : Prog → Prop}
  (I : IsaWitness.Forms.Api.Instance Q V) (hI : I.data = IsaWitness.Forms.Export.data)
  [IsaWitness.Forms.Export.Inventory.MissingSysValid Q V]

theorem noSee_of_nonRaiserG {real : Type} [SailReal real] [SailReal.Laws real] {f : Form}
    (hno : f ∉ IsaWitness.Forms.Export.SeeClean.seeRaiserForms18)
    (W : FormWitness f) (cs : Case W.spec.Fields) (x : W.spec.Fields)
    (sX s1 : State) (e : exception)
    (hw : IsaWitness.Forms.Export.Inventory.canon I hI f = some W) (hc : cs ∈ W.spec.cases)
    (run : (cs.prog real x).run sX = .error (.User e) s1) :
    IsSEE e = false := by
  unfold IsaWitness.Forms.Export.Inventory.canon IsaWitness.Forms.Api.Instance.inventory at hw
  split at hw
  · rename_i d hd
    cases hw
    have hdf : IsaWitness.Forms.Table.SeeCleanData.fullData f = some d := hd
    have hv := (IsaWitness.Forms.Export.Inventory.fullInstance I hI).valid f d hd
    have raises : (cs.prog real x).Raises IsaWitness.Cycle.Proof.CensusSee.seeFreeKinds :=
      IsaWitness.Cycle.Proof.CensusMono.raises_mono
        (IsaWitness.Forms.Export.SeeClean.nonRaiser_raiseKinds_seeFree f d hdf hno)
        (hv.raiseKinds_ok cs hc real x)
    exact SeeRetryInv.Prog.NoSee.run
      ⟨IsaWitness.Export.CallNoSee.primNoSee_call
        IsaWitness.ModelIface.Step.Export.ModelCallsNoSee.modelCallsNoSee⟩
      (SeeRetryInv.Prog.NoSee.of_raises_calls SeeRetryInv.see_not_mem_seeFreeKinds
        (IsaWitness.Forms.Export.SeeClean.all_noQuery f d hdf) raises
        (hv.calls_ok cs hc real x))
      (hv.drawsSafe_ok cs hc real x) run
  · cases hw

/-- **D2d, generic instance.** -/
theorem not_noTargetRetryG {real : Type} [SailReal real] [SailReal.Laws real]
    {inv : InventoryWitnesses} {s t : State}
    (hinv : ∀ f W, inv f = some W → IsaWitness.Forms.Export.Inventory.canon I hI f = some W)
    (hword : ∀ sF sX drawn w f, ReachExec s sF sX drawn w → classifyForm w = some f →
      f ∉ IsaWitness.Forms.Export.SeeClean.seeRaiserForms18) :
    ¬ NoTargetRetryV2 real inv s t := by
  rintro ⟨sF, sX, drawn, w, d, cs, e, s1, e', tE, reach, cl, hc, _, hrun, see, _⟩
  have hf : classifyForm w = some d.form := IsaWitness.Cycle.Proof.User.classify_form cl
  obtain ⟨f, W, hi, x⟩ := d
  have hno := hword sF sX drawn w f reach hf
  have hfalse := noSee_of_nonRaiserG I hI hno W cs x sX s1 e (hinv f W hi) hc hrun
  rw [hfalse] at see
  cases see

open CertiFFI.Card.Rules.Release.Export.CardCycle CertiFFI.Card.Rules.Release.Export.CardProgress
open CertiFFI.Card.Rules.Release.Export.CardNoRetry
open IsaWitness.ModelIface.Arch.Export.QuietPoll (QuietPend)

/-- **D2 core, generic instance, word side discharged.** `CardCore.progress_of_code` for a card
whose S3 bundle is stated over `canon I hI`; inventory agreement is the bundle's own
`invCanon`. -/
theorem progress_of_codeG [IsaWitness.ModelIface.ModelFacts.ForArch]
    [IsaWitness.ModelIface.ModelFacts.Add.PairReads.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.RestoreAlg.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.RestoreCompose.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.RestoreComposeMono.Facts]
    [IsaWitness.ModelIface.Arch.S3Fetch.Facts] [IsaWitness.ModelIface.Arch.S3Interrupt.Facts]
    [IsaWitness.ModelIface.Step.S3SyncEnd.Facts] [IsaWitness.Cycle.Proof.S3V2Top.Leaves]
    [IsaWitness.Cycle.Proof.S3V2Top.Facts (IsaWitness.Forms.Export.Inventory.canon I hI)]
    {real : Type} [SailReal real] [SailReal.Laws real]
    {inv : InventoryWitnesses} {s : State} {c : Translate.Cfg} {acc : AccessDescriptor}
    (H : S3HypFullG (IsaWitness.Forms.Export.Inventory.canon I hI) inv (seeReset s) c acc)
    (hCfg : CfgScope (seeReset s)) (wr : WitnessedRetry inv (seeReset s) c acc)
    (hS : S3RunScope real @LandScopeQ357S inv (seeReset s))
    (hq : QuietPend (seeReset s).regs) (w0 : BitVec 32)
    (hw : fetchWord? (seeReset s) (seeReset s).regs._PC = some w0)
    (sc : IsaWitness.ModelIface.Arch.S3Fetch.FetchScopeF (seeReset s))
    (hok : FormRunOkAt real inv (seeReset s) w0)
    (hnr : NonRaiserWord w0 = true) :
    ∃ t, UserCycle real inv s t := by
  have fetchOk := fun s4 drawn (hr : ReachFetch (seeReset s) s4 drawn) =>
    IsaWitness.Cycle.Proof.S3V2.PartFetch.fetch_ok_of_reach H hr hw sc
  have hw0 : ∀ sF sX drawn w, ReachExec (seeReset s) sF sX drawn w → w = w0 := by
    rintro sF sX drawn w ⟨s4, hRF, hF, -⟩
    obtain ⟨sF', h⟩ := fetchOk s4 drawn hRF
    rw [h] at hF
    cases hF
    rfl
  have r := H.ready
  have user : Debug.UserCtx (seeReset s) :=
    ⟨r.el0, r.aarch64, r.noAArch32Above, r.securityEncoding, r.aa64el0, r.census.pmuCounters⟩
  obtain ⟨req, s1, hd, htpi, -⟩ :=
    quiet_cycleTakePending user (noNmi_of_intCfg H.intCfg) hq
  obtain ⟨t, hrun, hout, hcase, -⟩ :=
    s3_body_of_notTaken_proved real inv (seeReset s) c acc H hCfg wr hS hd htpi
  have hnoRetry : ¬ NoTargetRetryV2 real inv (seeReset s) t :=
    not_noTargetRetryG I hI H.invCanon (fun sF sX drawn w f reach hf =>
      nonRaiser_of_word hnr f (hw0 sF sX drawn w reach ▸ hf))
  have hel : t.regs.PSTATE.EL = 0#2 := by
    rcases hcase with h | ⟨cls, hs⟩ | hr
    · exact h
    · exfalso
      cases hs with
      | fetch _ s4 _ drawn hreach hseg _ _ =>
        obtain ⟨_, hok4⟩ := fetchOk s4 drawn hreach
        rw [hok4] at hseg; cases hseg
      | taken _ sF sX sExec _ drawn w d cs hexec hform hrun' _ _ =>
        have := hw0 sF sX drawn w hexec; subst this
        obtain ⟨_, hok', _⟩ := hok sF sX sExec drawn d cs hexec hform
        rw [hok'] at hrun'; cases hrun'
      | undefined sF sX sExec _ drawn w d cs _ hexec hform hrun' _ _ _ =>
        have := hw0 sF sX drawn w hexec; subst this
        obtain ⟨_, hok', _⟩ := hok sF sX sExec drawn d cs hexec hform
        rw [hok'] at hrun'; cases hrun'
    · exact absurd hr hnoRetry
  have hout' : CycleOutcome real inv (seeReset s) t := by
    rcases hout with h | h
    · exact h
    · exact absurd h hnoRetry
  exact ⟨t, userCycle_of_el0 hrun hout' hel⟩

end CertiFFI.Card.Rules.Release.Export.CardNoRetryG
end
