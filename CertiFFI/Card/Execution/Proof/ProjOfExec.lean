/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Execution.Assumptions.Premises
public import IsaWitness.Cycle.Export.InstructionFacts.Proof.User.FetchProjection
public import IsaWitness.Cycle.Export.InstructionFacts.Proof.User.SeeProjection
public import IsaWitness.Cycle.Export.InstructionFacts.Proof.User.SvcDecoded
public import CertiFFI.Card.Execution.Proof.PremisesApi

@[expose] public noncomputable section

/-! # User Lane L1: `projRegs_of_execForm` and `svc_no_retry` -/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView
open IsaWitness.Std.Cycle.Proof IsaWitness.Std.Release
open IsaWitness.Cycle.Proof.S3V2.SeeRetryInv

open CertiFFI.Card.Execution.Assumptions
open IsaWitness.Cycle.Proof.User
namespace CertiFFI.Card.Execution.Proof
set_option autoImplicit false

/-- The actual start of either a direct or a retried form has the cycle's projection. -/
theorem projRegs_of_execForm
    [IsaWitness.ModelIface.ModelFacts.ForArch]
    [IsaWitness.ModelIface.ModelFacts.Kit.Memory.Internal.Security.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.Facts.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.PropsWalk.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchWord.Facts]
    [IsaWitness.ModelIface.Step.S3ExecSet.Facts]
    [IsaWitness.ModelIface.Step.S3ExecChain.Facts]
    [IsaWitness.ModelIface.Step.S3MemHelpers.Facts]
    [IsaWitness.ModelIface.Arch.S3Fetch.Facts]
    {real : Type} [SailReal real] [SailReal.Laws real]
    {canon inv : InventoryWitnesses} {s sF sX sExec : State} {c : Translate.Cfg}
    {acc : AccessDescriptor} {drawn : __InstrEnc × BitVec 32} {w : BitVec 32}
    {d : DecodedForm inv} {cs : Case d.witness.spec.Fields}
    (hCL : IsaWitness.Std.ArchFacts.CfgAtControlLocal)
    (hS4 : IsaWitness.Std.Cycle.s4_fetchInstr_stmt)
    (hP : PrimNoSee) (hClean : CanonSeeClean canon)
    (hDraws : ∀ (f : Form) (W : FormWitness f), canon f = some W →
      ∀ (cs : Case W.spec.Fields), cs ∈ W.spec.cases → ∀ x, (cs.prog real x).DrawsSafe)
    (H : S3HypFullG canon inv s c acc) (reach : ReachExec s sF sX drawn w)
    (form : ExecForm real inv w sX sExec d cs) : projRegs sExec = projRegs s := by
  have pre := projRegs_of_reachExec hCL hS4 H reach
  rcases form.2.2 with ⟨_, rfl⟩ | ⟨d0, c0, e, _, hc, _, he, hs, _⟩
  · exact pre
  · exact (seeRaised_projection hP hClean hDraws H.toS3HypG hc he hs).1.trans pre

/-- An SVC cycle never enters `NoTargetRetryV2` (SVC does not raise `SEE`). -/
theorem svc_no_retry [IsaWitness.ModelIface.Step.UserSvc.Facts]
    {real : Type} [SailReal real] [SailReal.Laws real]
    {canon inv : InventoryWitnesses} {s t : State} {c : Translate.Cfg} {acc : AccessDescriptor}
    {svcW : FormWitness Form.svc_aarch64_instrs_system_exceptions_runtime_svc}
    (hSvcCanon : canon Form.svc_aarch64_instrs_system_exceptions_runtime_svc = some svcW)
    (hP : PrimNoSee)
    (hSvcNoSee : ∀ (cs : Case svcW.spec.Fields), cs ∈ svcW.spec.cases →
      ∀ x, IsaWitness.Cycle.Proof.S3V2.SeeRetryInv.Prog.NoSee (cs.prog real x))
    (hSvcDraws : ∀ (cs : Case svcW.spec.Fields), cs ∈ svcW.spec.cases →
      ∀ x, (cs.prog real x).DrawsSafe)
    (start : L1CycleStartPremises357S canon inv s c acc)
    (hw : Boundary.cycleSvcWord s ≠ none) : ¬ NoTargetRetryV2 real inv s t := by
  rintro ⟨sF, sX, drawn, w, d, cs, e, u, _, _, reach, cl, hc, _, hrun, see, _⟩
  have svc := svcWord_of_reachExec start.runState.aarch64 start.runState.hnoReset hw reach
  obtain ⟨hf, he⟩ := decoded_svc hSvcCanon start.word.invCanon svc cl
  clear cl
  obtain ⟨f, W, hi, x⟩ := d
  dsimp only at hf he cs hc hrun
  subst hf
  obtain rfl := eq_of_heq he
  have noSee := (hSvcNoSee cs hc x).run hP (hSvcDraws cs hc x) hrun
  rw [noSee] at see
  cases see

end CertiFFI.Card.Execution.Proof
