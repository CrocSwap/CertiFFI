/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.FormInventory
public import CertiFFI.Card.Execution.Release.Export.Retry
public import CertiFFI.Card.Execution.Cycle.Export.PremisesP3
public import CertiFFI.Card.Execution.Cycle.Export.Core
public import IsaWitness.Forms.Export.SeeClean
import IsaWitness.Release.S3V2Wiring
/-!
# IsaWitness.Release.Export.CardNoRetry

D2d: a cycle whose fetched word classifies to a form outside the 18 SEE raisers
(`seeRaiserForms18`) never ends through `NoTargetRetryV2`, the SEE retry with no target. Such a
form's program never raises `SEE` (`noSee_of_nonRaiser`, the `svcNoSee` argument for any
non-raiser form of `fullInventory`).

At a card pc, the hypothesis `hword` comes from `fetchWord_of_reachExec` (the fetched word is an ok
fetch alternative's word) and R4's `fetchRun_of_code` (every ok alternative reads the card's code
word), together with a kernel check of the card's words against `seeRaiserForms18`.
-/

@[expose] public section
open IsaWitness.Release.Export.FormInventory
open IsaWitness.ModelIface.Model
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.Release
open IsaWitness.Cycle.Proof.S3V2 IsaWitness.Cycle.Proof.User.Entry
open CertiFFI.Card.Execution.Release.Export.Retry
namespace CertiFFI.Card.Rules.Release.Export.CardNoRetry
set_option autoImplicit false

/-- A non-raiser form of `fullInventory` never raises `SEE`. -/
theorem noSee_of_nonRaiser {real : Type} [SailReal real] [SailReal.Laws real] {f : Form}
    (hno : f ∉ IsaWitness.Forms.Export.SeeClean.seeRaiserForms18)
    (W : FormWitness f) (cs : Case W.spec.Fields) (x : W.spec.Fields)
    (sX s1 : State) (e : exception)
    (hw : fullInventory f = some W) (hc : cs ∈ W.spec.cases)
    (run : (cs.prog real x).run sX = .error (.User e) s1) :
    IsSEE e = false := by
  unfold fullInventory IsaWitness.Forms.Api.Instance.inventory at hw
  split at hw
  · rename_i d hd
    cases hw
    have hdf : IsaWitness.Forms.Table.SeeCleanData.fullData f = some d := hd
    have hv := fullInstance.valid f d hd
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

/-- **D2d.** If every word this cycle can fetch and decode classifies outside the SEE raisers,
and `inv` agrees with `fullInventory`, the cycle does not end through `NoTargetRetryV2`. -/
theorem not_noTargetRetry {real : Type} [SailReal real] [SailReal.Laws real]
    {inv : InventoryWitnesses} {s t : State}
    (hinv : ∀ f W, inv f = some W → fullInventory f = some W)
    (hword : ∀ sF sX drawn w f, ReachExec s sF sX drawn w → classifyForm w = some f →
      f ∉ IsaWitness.Forms.Export.SeeClean.seeRaiserForms18) :
    ¬ NoTargetRetryV2 real inv s t := by
  rintro ⟨sF, sX, drawn, w, d, cs, e, s1, e', tE, reach, cl, hc, _, hrun, see, _⟩
  have hf : classifyForm w = some d.form := IsaWitness.Cycle.Proof.User.classify_form cl
  obtain ⟨f, W, hi, x⟩ := d
  have hno := hword sF sX drawn w f reach hf
  have hfalse := noSee_of_nonRaiser hno W cs x sX s1 e (hinv f W hi) hc hrun
  rw [hfalse] at see
  cases see

/-- The per-word check: a word's classified form (if any) is not a SEE raiser. Decidable, for a
kernel check of a card's words. -/
def NonRaiserWord (w : BitVec 32) : Bool :=
  (classifyForm w).all (fun f => decide (f ∉ IsaWitness.Forms.Export.SeeClean.seeRaiserForms18))

theorem nonRaiser_of_word {w : BitVec 32} (h : NonRaiserWord w = true) (f : Form)
    (hf : classifyForm w = some f) : f ∉ IsaWitness.Forms.Export.SeeClean.seeRaiserForms18 := by
  unfold NonRaiserWord at h
  rw [hf] at h
  simpa using h

/-- Non-vacuity: W11's code word (`ADD X0, X0, #0`) passes the check. -/
theorem nonRaiser_w11 : NonRaiserWord 0x91000000#32 = true := by
  decide +kernel

end CertiFFI.Card.Rules.Release.Export.CardNoRetry
end
