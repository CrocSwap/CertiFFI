/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.Retry
public import CertiFFI.Card.Execution.Release.Export.RetryCerts5
import IsaWitness.Cycle.Export.S3SeeRetryInv
import CertiFFI.Card.Execution.Cycle.Export.Core
import IsaWitness.ModelIface.Step.Export.CallNoSee
import IsaWitness.ModelIface.Step.Export.ModelCallsNoSee
import IsaWitness.Forms.Export.SeeClean
import IsaWitness.Forms.Export.SeeRetryShapes

/-! # User Lane L2 (`#131`): the 5 possible SEE-retry target forms over `fullInventory` -/

open IsaWitness.Release.Export.RetryCerts5 (retryTargets5)
@[expose] public noncomputable section
open IsaWitness
open IsaWitness.Release.Export.FormInventory
open Sail ArmFull
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView IsaWitness.Std.Cycle.Proof
open IsaWitness.Std.Cycle.Proof.S3V2 IsaWitness.Std.Exception
open CertiFFI.Card.Execution.Cycle.Export.Core IsaWitness.ModelIface.Model
open IsaWitness.Release.Export.FormInventory IsaWitness.Release.Export.Retry CertiFFI.Card.Execution.Release.Export.RetryCerts5
open IsaWitness.Cycle.Proof.S3V2.SeeRetry
open IsaWitness.Cycle.Proof.S3V2.SeeRetryRaisers
open IsaWitness.Cycle.Proof.S3V2.SeeRetryInv

namespace CertiFFI.Card.Execution.Release.Export.RetryTargets5
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 2000000
set_option Elab.async false

theorem bumpsState_same (ks : List Nat) (s : State) :
    (Std.BtiStep.bumpsState ks s).regs = s.regs ∧
    (Std.BtiStep.bumpsState ks s).mem = s.mem ∧
    (Std.BtiStep.bumpsState ks s).tags = s.tags ∧
    (Std.BtiStep.bumpsState ks s).events = s.events := by
  induction ks generalizing s with
  | nil => exact ⟨rfl, rfl, rfl, rfl⟩
  | cons k ks ih => exact ih (bumpState k s)

private theorem formsNoSee_to_cycle : ∀ {p : Prog},
    IsaWitness.Forms.Table.SeeCleanRaisers.ProgNoSee p →
    IsaWitness.Cycle.Proof.S3V2.SeeRetryInv.Prog.NoSee p
  | .done, .done => .done
  | .setRegs _ _ _, .setRegs h => .setRegs (formsNoSee_to_cycle h)
  | .bump _ _, .bump h => .bump (formsNoSee_to_cycle h)
  | .skip _ _, .skip h => .skip (formsNoSee_to_cycle h)
  | .peek _ _, .peek h => .peek fun v => formsNoSee_to_cycle (h v)
  | .choose _ _ _, .choose h => .choose fun v => formsNoSee_to_cycle (h v)
  | .test _ _ _, .test ht he => .test (formsNoSee_to_cycle ht) (formsNoSee_to_cycle he)
  | .call _ _, .call hnq hk => .call hnq fun v => formsNoSee_to_cycle (hk v)
  | .raise _, .raise h => .raise h

theorem raiser_shape_and_target {real : Type} [SailReal real] [SailReal.Laws real]
    {w : BitVec 32} {x r : State} {d : DecodedForm fullInventory}
    (hd : classify fullInventory w = some d)
    {cs : Case d.witness.spec.Fields} (hc : cs ∈ d.witness.spec.cases)
    {e : exception} (hrun : (cs.prog real d.fields).run x = .error (.User e) r)
    (see : IsSEE e = true) :
    (∃ ks : List Nat,
      r = Std.BtiStep.bumpsState ks { x with regs := Register.SEE.set d.form.seeIndex x.regs }) ∧
    (∀ d' : DecodedForm fullInventory,
      classifyAbove fullInventory (Register.SEE.get r.regs) w = some d' →
      d'.form ∈ retryTargets5) := by
  have hPrim : PrimNoSee :=
    ⟨IsaWitness.Export.CallNoSee.primNoSee_call
      IsaWitness.ModelIface.Step.Export.ModelCallsNoSee.modelCallsNoSee⟩
  have hEnc : d.witness.spec.encode d.fields = w := by
    unfold classify at hd
    cases hcf : classifyForm w with
    | none => simp [hcf] at hd
    | some f0 =>
      simp only [hcf] at hd
      split at hd
      · cases hd
      · rename_i W0 hW0
        split at hd
        · rename_i hm
          injection hd with hd
          subst hd
          exact Classical.choose_spec (W0.spec.encode_onto w hm.1 hm.2)
        · cases hd
  have hClForm : classifyForm w = some d.form := classify_form hd
  rcases d with ⟨f, W, hw, fields⟩
  dsimp only at hc hrun hEnc hClForm ⊢
  have hDS : (cs.prog real fields).DrawsSafe := by
    have hW := hw
    unfold fullInventory Forms.Api.Instance.inventory at hW
    split at hW
    · rename_i fd hfd
      cases hW
      exact (fullInstance.valid f fd hfd).drawsSafe_ok cs hc real fields
    · cases hW
  have hRaiser : f ∈ seeRaiserForms := by
    apply Classical.byContradiction
    intro hnot
    have hW := hw
    unfold fullInventory Forms.Api.Instance.inventory at hW
    split at hW
    · rename_i fd hfd
      cases hW
      have hfalse : IsSEE e = false := by
        by_cases h18 : f ∈ IsaWitness.Forms.Export.SeeClean.seeRaiserForms18
        · exact IsaWitness.Cycle.Proof.S3V2.SeeRetryInv.Prog.NoSee.run hPrim
            (formsNoSee_to_cycle
              (IsaWitness.Forms.Export.SeeRetryShapes.fullData_sisd4_noSee
                f fd h18 hnot hfd cs hc real fields)) hDS hrun
        · have hv := fullInstance.valid f fd hfd
          have hR := IsaWitness.Cycle.Proof.CensusMono.raises_mono
            (IsaWitness.Forms.Export.SeeClean.nonRaiser_raiseKinds_seeFree f fd hfd h18)
            (hv.raiseKinds_ok cs hc real fields)
          exact IsaWitness.Cycle.Proof.S3V2.SeeRetryInv.Prog.NoSee.run hPrim
            (IsaWitness.Cycle.Proof.S3V2.SeeRetryInv.Prog.NoSee.of_raises_calls
              see_not_mem_seeFreeKinds (IsaWitness.Forms.Export.SeeClean.all_noQuery f fd hfd)
              hR (hv.calls_ok cs hc real fields)) hDS hrun
      rw [see] at hfalse; cases hfalse
    · cases hW
  have hSh : RaiserShapes fullInventory := by
    refine ⟨fun f0 W0 hmem hW real' _ _ c0 hc0 x0 => ?_⟩
    unfold fullInventory Forms.Api.Instance.inventory at hW
    split at hW
    · rename_i fd hfd
      cases hW
      rcases IsaWitness.Forms.Export.SeeRetryShapes.fullData_raisers_seeShape f0 fd hmem hfd
          c0 hc0 real' x0 with hno | ⟨ks, e0, hp, hw'⟩
      · exact .inl (formsNoSee_to_cycle hno)
      · exact .inr ⟨ks, e0, hp, hw'⟩
    · cases hW
  have hshape := hSh.shape f W hRaiser hw real cs hc fields
  obtain ⟨ks, hrEq, hwc⟩ : ∃ ks : List Nat,
      r = Std.BtiStep.bumpsState ks { x with regs := Register.SEE.set f.seeIndex x.regs } ∧
      raiserWordCond f w := by
    rcases hshape with hns | ⟨ks, e0, heq, hwc⟩
    · exfalso; have hfalse := hns.run hPrim hDS hrun; rw [see] at hfalse; cases hfalse
    · rw [heq] at hrun
      unfold Std.BtiStep.decodePrefix at hrun
      simp only [Prog.run, Bind.bind, EStateM.bind, get, getThe, MonadStateOf.get, EStateM.get,
        set, MonadStateOf.set, EStateM.set] at hrun
      have hb : ∀ (l : List Nat) (s0 : State),
          (Std.BtiStep.bumps l (.raise e0)).run s0 =
            .error (.User (e0 (Std.BtiStep.bumpsState l s0))) (Std.BtiStep.bumpsState l s0) := by
        intro l; induction l with
        | nil => intro _; rfl
        | cons k l ih => intro s0; exact ih (bumpState k s0)
      rw [hb] at hrun
      injection hrun with _ hs1
      exact ⟨ks, hs1.symm, hEnc ▸ hwc⟩
  refine ⟨⟨ks, hrEq⟩, fun d' cl => ?_⟩
  have hseeR : Register.SEE.get r.regs = f.seeIndex := by
    rw [hrEq, (bumpsState_same ks _).1]; rfl
  rw [hseeR] at cl
  exact raiser_target_mem_five hRaiser hClForm hwc (classifyAbove_form cl)

end CertiFFI.Card.Execution.Release.Export.RetryTargets5
end
