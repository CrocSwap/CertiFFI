/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Evidence.Release.Export.D2049.IrqwDalKitDefs
public import CertiFFI.Card.Execution.Release.Export.L5CProjections
public import CertiFFI.Programs.Signer.Function.Evidence.Release.Export.S3HypFullGBundles
public import CertiFFI.Card.Rules.Release.Export.SvebSiteMem
public import CertiFFI.Programs.Signer.Function.Evidence.Release.Export.IscSealWitnessV2Sys
public import CertiFFI.Card.Rules.Release.Export.SveV1Closed
public import CertiFFI.Card.Rules.Release.Export.D2049.RatCarrier
public import CertiFFI.Card.Bridge.ModelIface.Step.Export.S3DataAbort
public import CertiFFI.Card.Bridge.ModelIface.Step.Export.S3Undef
public import CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LdpRes
import CertiFFI.Card.Bridge.ModelIface.Arch.Export.UserEntryFlags
@[expose] public noncomputable section
set_option autoImplicit false
/-!
# `Release.Export.D2049.IrqwDalKit`: the D2049 witness for `UserL5CProjections.dataAbort_level`

At `IscSealWitness.stS`'s execute state (the S3 start bundle's reach, SEE-set registers, the
`ExecW` of `SvebM1b.site_mem`): a stage-1 translation fault record of a GPR load
(`Fault_Translation`, level 3, stage 1, no GPC fault, not LS64) and its actual `AArch64_Abort`
run from that state (`S3DataAbort.dataAbort_take`).
-/
namespace CertiFFI.Programs.Signer.Function.Evidence.Release.Export.D2049.IrqwDalKit
open CertiFFI.Card.Rules.Release.Export
open IsaWitness.Release IsaWitness.Release.Export
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof
open CertiFFI.Programs.Signer.Function.Evidence.Release.Export.IscSealWitness IsaWitness.Export
open CertiFFI.Programs.Signer.Function.Evidence.Release.Export.S3HypFullGBundles Sail ArmFull
open CertiFFI.Card.Rules.Release.Export.SveV1Closed

attribute [local instance] modelFacts_ForArch modelFacts_Add_PairReads step_S3Undef step_StepFacts

theorem shape0 : IsaWitness.Std.Exception.TranslationFaultShape fault0 :=
  ⟨Or.inl rfl, by decide, by decide, rfl, rfl, rfl⟩

/-- D2049 joint witness of: UserL5CProjections.dataAbort_level. -/
theorem w_dataAbort_level :
    And IsaWitness.ModelIface.ModelFacts.ForArch
      (And IsaWitness.ModelIface.Step.StepFacts
        (And IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchCongr.Open
          (And IsaWitness.ModelIface.Arch.UserEntryVlow.Facts
            (And IsaWitness.ModelIface.Arch.UserEntryFlags.Facts
              (Exists fun {sX} =>
                Exists fun {u} =>
                  And (IsaWitness.Std.Cycle.Proof.ExecW sX u)
                    (Exists fun va =>
                      Exists fun acc =>
                        And (Eq (ArmFull.instBEqAccessType.beq acc.acctype
                      ArmFull.AccessType.AccessType_IFETCH) Bool.false)
                          (Exists fun fault =>
                            Exists fun before =>
                              Exists fun t =>
                                And (IsaWitness.Std.Exception.TranslationFaultShape fault)
                                  (And (Eq fault.access acc)
                                    (And (Eq before.regs u.regs)
                                      (Eq (ArmFull.Functions.AArch64_Abort va fault before)
                                        (EStateM.Result.error
                                          (Sail.Error.User
                                        (ArmFull.exception.Error_ExceptionTaken Unit.unit))
                                      t))))))))))) := by
  letI := CertiFFI.Card.Rules.Release.Export.D2049.RatCarrier.ratReal
  haveI := CertiFFI.Card.Rules.Release.Export.D2049.RatCarrier.ratLaws
  obtain ⟨c, acc, sF, t, sF', sX, drawn, B, hcyc, -, r⟩ := stSBundle Rat
  have H := B.H
  rw [seeReset_stS] at H r
  obtain ⟨-, -, eS, -, -⟩ := CertiFFI.Card.Rules.Release.Export.SvebM1b.site_mem 0 H r
  have hEW := eS.1.1
  have frame := hEW.2.1
  have not16 : (Register.SEE.set 0 sX.regs).«__ThisInstrEnc» ≠ .__T16 := by
    rw [frame.2]; intro e; cases e
  obtain ⟨el, rec, entry, tE, -, -, -, -, -, -, -, -, hab, -⟩ :=
    IsaWitness.ModelIface.Step.S3DataAbort.Facts.dataAbort_take
      { sX with regs := Register.SEE.set 0 sX.regs } { sX with regs := Register.SEE.set 0 sX.regs }
      0#64 fault0 hEW.1 frame.1.1 frame.1.2.1 frame.1.2.2 not16 rfl shape0 rfl
  exact ⟨inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, _, _, hEW,
    0#64, acc0, rfl, fault0, _, tE, shape0, rfl, rfl, hab⟩

end CertiFFI.Programs.Signer.Function.Evidence.Release.Export.D2049.IrqwDalKit
