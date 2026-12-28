/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Rules.Release.TwoRun.RetBrbeF
public import CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.RetWordWitness

/-!
# `Release.TwoRun.RetWordPWitness`: `retWord_spairP`'s public-set premises hold (D2049)

At `retPubW` (`cyclePubP` without `x0` and `x8`..`x14`, the CT0 card's secret registers at word
34), every public-set premise of `retWord_spairP` for `RET X30` holds, by `decide`
(`retPubW_ok`). `retWordP_witness` instantiates `retWord_spairP` fully: `P := retPubW`,
`I := RetBase`, `R := SEE = -1`, `x := RET X30`, under the closed instances (`SveV1Closed`), and
pairs it with a state meeting the start label (`RetWordWitness.retWord_nonvacuous`).
-/

open IsaWitness.Release.TwoRun.RetWord (RetBase retBase_stepInv retWord_spairP)
public section
namespace CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.RetWord
open IsaWitness.Release.TwoRun
open IsaWitness.Release.TwoRun.RetWord
open CertiFFI.Card.Rules.Release.TwoRun
open CertiFFI.Card.Rules.Release.TwoRun.RetWord
open IsaWitness.ModelIface.Model IsaWitness.Std IsaWitness.Std.TwoRun IsaWitness.Std.UserView
open IsaWitness.Forms IsaWitness.Forms.TwoRun IsaWitness.Forms.Impl
open IsaWitness.Std.UserView.SpeQuery (speReads)
set_option autoImplicit false

set_option maxRecDepth 100000 in
theorem retPubW_ok :
    Loc.field .FeatureImpl ∈ retPubW ∧ Loc.field ._PC ∈ retPubW ∧
    (∀ l ∈ retPubW, isVlow l = false) ∧
    (∀ hn : retX30.Rn.toNat < 31, Loc.gpr ⟨retX30.Rn.toNat, hn⟩ ∈ retPubW) ∧
    (∀ l ∈ Impl.Forms.Branch.branchReads, l ∈ retPubW) ∧
    (∀ l ∈ speReads, l ∈ retPubW) ∧ Loc.bBitVec_64 .PMSIDR_EL1 ∈ retPubW ∧
    (∀ l ∈ retPubW, ∀ w ∈ CycleAmbient, w.overlaps l = false) := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel,
    fun _ => (by decide +kernel : Loc.gpr 30 ∈ retPubW),
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

section witness
open CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.RetWordWitness CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbCt0Witness
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.modelFacts_ForArch
  IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Exception_RestoreComposeMono
  IsaWitness.Release.Export.SveV1Closed.modelFacts_Model_LocFrame_Restore

/-- D2049: `retWord_spairP` at a concrete public set, record, step-start condition and
instruction, and a state meeting its start label. -/
theorem retWordP_witness {real : Type} [SailReal real] [SailReal.Laws real] (er : Event → Event)
    (pubMem : Nat → Prop) (k : Bool) :
    SPairM er ⟨aluLab retPubW pubMem, fun s => RetBase s ∧ Register.SEE.get s.regs = -1⟩
      ⟨aluLab retPubW pubMem, fun s => RetBase s ∧ Register.SEE.get s.regs = -1⟩
      ⟨aluLab retPubW pubMem, RetBase⟩ Eq
      (__DecodeExecute (real := real) .__A64 (Impl.Forms.Branch.RET.data.encode retX30))
      (__DecodeExecute (real := real) .__A64 (Impl.Forms.Branch.RET.data.encode retX30)) ∧
    (RetBase (st0 k) ∧ Register.SEE.get (st0 k).regs = -1) := by
  haveI := IsaWitness.Std.SveV1.stepSupplier
  obtain ⟨hf, hpc, hvl, hrn, hbr, hspe, hpm, hamb⟩ := retPubW_ok
  exact ⟨retWord_spairP retX30 retBase_stepInv (fun _ h => h) hf hpc hvl hrn hbr hspe hpm hamb,
    (retWord_nonvacuous (real := real) k 0).2.1⟩

/-- The secret-differing example pair (`stK true`, `stK false`, after the step-start `SEE`
reset) meets `retWord_spairP`'s start label at `retPubW`, with memory public off the two secret
limb bytes. -/
theorem retWordP_pair :
    SLow ⟨aluLab retPubW (fun p => p ≠ 0x20008 ∧ p ≠ 0x20048),
      fun s => RetBase s ∧ Register.SEE.get s.regs = -1⟩ (st0 true) (st0 false) := by
  have hb : RetBase (st0 true) ∧ Register.SEE.get (st0 true).regs = -1 :=
    ⟨retBase_st0 true, see_st0 true⟩
  have hb' : RetBase (st0 false) ∧ Register.SEE.get (st0 false).regs = -1 :=
    ⟨retBase_st0 false, see_st0 false⟩
  have e : (st0 true).regs = (st0 false).regs := by
    dsimp only [st0]
    rw [regs_stK, regs_stK]
  have hm : ∀ k, (st0 k).mem = (stK k).mem := fun k => by dsimp only [st0]
  have hc : ∀ k, (st0 k).choiceState = (stK k).choiceState := fun k => by dsimp only [st0]
  have ho : ∀ k, (st0 k).choiceOcc = (stK k).choiceOcc := fun k => by dsimp only [st0]
  refine ⟨⟨?_, by rw [hc, hc]; exact stK_choice true false,
    by rw [ho, ho]; exact stK_occ true false,
    fun pa hp => by rw [hm, hm]; exact mem_stK_agree true false pa hp.1 hp.2,
    profInv_noBti hb.1.2.1.1, profInv_noBti hb'.1.2.1.1⟩, hb, hb'⟩
  rw [← e]
  haveI := IsaWitness.Std.SveV1.stepSupplier
  exact IsaWitness.ModelIface.Step.TwoRun.ProfileOff.agreeL_refl _ _

end witness

end CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.RetWord
