/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Execution.Release.Export.HostReceipt
public import CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbCt0Scope
public import CertiFFI.Card.Rules.Release.Export.SveV1Closed
public import CertiFFI.Card.Rules.Release.Export.EntryReadsView
/-!
# `Release.Export.D2049.SvebKit19`: D2049 witness for `EntryReadsView.psr_*_of_reads`

The three rows share one joint type: an `EntryQ.Reads` instance at an AArch64 state with
FEAT_AA64EL0. The instance is a real exception entry: an IRQ record (`pavalid = false`) taken
from lessThanBit CT0 user state `stK true` to the level `branchTargetEntry_ctx` routes to.
`takeException_el0_taken` runs `AArch64_TakeException` to `Error_ExceptionTaken`, and
`Iesb.takeException_observed` returns its receipt, whose first conjunct is `q.Reads`.
-/
@[expose] public noncomputable section
set_option autoImplicit false

namespace CertiFFI.Programs.Signer.Function.Evidence.Release.Export.D2049.SvebKit19
open CertiFFI.Card.Rules.Release.Export
open IsaWitness.Release IsaWitness.Release.Export
open IsaWitness.Std IsaWitness.Std.Exception IsaWitness.Std.UserView IsaWitness.ModelIface.Step
open IsaWitness.Std.Regime CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbCt0Witness
set_option maxRecDepth 20000
set_option maxHeartbeats 1000000

/-- D2049 joint witness of: EntryReadsView.psr_dit_of_reads, psr_btype_of_reads,
psr_ssbs_of_reads. -/
theorem w_psr_of_reads : IsaWitness.ModelIface.ModelFacts.ForArch ∧
    IsaWitness.ModelIface.ModelFacts.Model.EndOfDecode.Facts ∧
    ∃ s : State, s.regs.PSTATE.nRW = 0#1 ∧ featureAt s.regs .FEAT_AA64EL0 = true ∧
    ∃ (q : EntryQ) (el : BitVec 2) (rec : ArmFull.ExceptionRecord) (off : Int),
      q.Reads el rec off s := by
  haveI := CertiFFI.Card.Rules.Release.Export.SveV1Closed.modelFacts_ForArch
  haveI := CertiFFI.Card.Rules.Release.Export.SveV1Closed.modelFacts_Add_PairReads
  haveI := IsaWitness.Std.SveV1.stepSupplier
  haveI : IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchCongr.Open := inferInstance
  have same : Drive.Same (stK true) (stK true) := ⟨rfl, rfl, rfl, rfl⟩
  have ctx := Decode.branchTargetEntry_ctx _ _ same (user true) (off true)
    (by rw [regs_stK]; decide +kernel) (by rw [regs_stK]; exact noTme)
  have quiet := Decode.catchQuiet_of_off _ _ (off true) same
  have cfg : EntryLivenessConfig (stK true).regs := by
    rw [regs_stK]
    simp only [EntryLivenessConfig, noAArch32Above, ImplementationParametersWellFormed,
      ValidImplementedVectorLength]
    decide +kernel
  let er : ArmFull.ExceptionRecord := { (default : ArmFull.ExceptionRecord) with
    exceptype := .Exception_IRQ, pavalid := false }
  have record : EntryLivenessRecord (stK true).regs er :=
    ⟨.inr (.inl rfl), fun _ h => by
      rw [regs_stK] at h
      have := congrArg (fun e => match e with | ArmFull.__InstrEnc.__T16 => true | _ => false) h
      revert this; decide +kernel, rfl⟩
  obtain ⟨t, taken⟩ := IsaWitness.Std.Exception.takeException_el0_taken _ er 0 0 _ ctx quiet
    (by rw [regs_stK]; exact el) cfg record
  obtain ⟨q, -, hq, -⟩ :=
    ((IsaWitness.Std.Exception.Iesb.takeException_observed _ er _ _ _ ctx quiet).2 _ _ taken).2
  exact ⟨inferInstance, CertiFFI.Card.Rules.Release.Export.SveV1Closed.modelFacts_Model_EndOfDecode,
    stK true, by rw [regs_stK]; exact nRW, by rw [regs_stK]; decide +kernel, q, _, er, 0, hq⟩

end CertiFFI.Programs.Signer.Function.Evidence.Release.Export.D2049.SvebKit19
