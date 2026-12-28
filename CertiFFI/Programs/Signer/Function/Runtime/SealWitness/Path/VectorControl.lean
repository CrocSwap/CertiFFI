/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Runtime.SealWitness.Path.JoinMem
public import CertiFFI.Programs.Signer.Function.Runtime.SealWitness.Path.LaunchView
public import CertiFFI.Programs.Signer.Function.Runtime.SealWitness.Path.VecForms
public import CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.Step.Sites2
public import CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.Step.Store
public import CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.Step.Load
public import CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.Step.PairCycle
public import CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Step.CycleHop
public import CertiFFI.Card.Rules.Release.Export.LineCert.LdpStp
public import CertiFFI.Card.Rules.Release.Export.LineCert.Rebuild

open IsaWitness.Release.Export.S3RebuildCfg (rebuildLocs rebuildLocs_reach)
open IsaWitness.Release.Export.CycleKeepsUser (agree_comp)
open IsaWitness.Release.Export.SvebM1b (reachFetchHyp)
open IsaWitness.Release.Export.Walk (AtExec)
@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Runtime.SealWitness.Path
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.UserView
open IsaWitness.ModelIface.Model IsaWitness.Std.Release IsaWitness.Std.Translate
open CertiFFI.Card.Rules.Release.Export
open CertiFFI.Card.Rules.Release.Export.SvebM1b
open CertiFFI.Card.Rules.Release.Export.CycleKeepsUserSplitPT
open CertiFFI.Card.Rules.Release.Export.CycleKeepsUserSplitPL
open CertiFFI.Card.Rules.Release.Export.S3RebuildCfg
open CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary
open Sail ArmFull ArmFull.Functions
open IsaWitness.Forms.Impl
open IsaWitness.Release.Export.FormInventory (fullInventory)
open OSWitness.Machine
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 3500000
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.missingSysValid IsaWitness.Release.Export.SveV1Closed.step_StepFacts
attribute [local instance] IsaWitness.Release.Export.FormInventory.formsOpen
local notation "I₀" => (IsaWitness.Forms.Export.instance (Q := @CensusEncQV2)
  (V := IsaWitness.Release.Export.FormInventory.quiet))

attribute [local instance] IsaWitness.Release.Export.SveV1Closed.s3V2Top_Facts
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.modelFacts_ForArch
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.modelFacts_Kit_Memory_Security
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Translate
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Translate_PropsWalk
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Fetch_FetchWord
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.step_S3ExecSet
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.step_S3ExecChain
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.step_S3MemHelpers
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_S3Fetch
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.modelFacts_Add_PairReads
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Translate_L2_TopAddr
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Translate_L2_TopFull
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Translate_L2_TopFrame
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Translate_WpDet
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Translate_L2_Loop
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Translate_L2_Pre
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Translate_L2_AFDB
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Translate_L2_Igp
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Translate_L2_S1Top
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Translate_L2_Tail
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Fetch_FetchTransport
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Fetch_FetchControl
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.s3V2Top_Leaves
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Exception_RestoreAlg
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Exception_RestoreCompose
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Exception_RestoreComposeMono
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.modelFacts_Model_EndOfDecode
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Debug_Off_Pmu
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.step_UserEndFrame
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.modelFacts_Model_LocFrame_Restore
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.step_S3Undef
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_S3ProfileOff
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_S3Interrupt
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.step_S3SyncEnd
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Open_Translate_IgpCongr
open S3Rebuild IsaWitness.Release.Export.S3RebuildCfg.CfgCarry CycleKeepsUser CycleKeepsUserOk
open IsaWitness.Std.SimdAccess IsaWitness.Std.SimdLength IsaWitness.Std.VectorEnable
open IsaWitness.Std.Cycle.InstrFrame
open CertiFFI.Card.Rules.Std.Cycle
open CertiFFI.Programs.Signer.Runtime.Seal.ArchWitness

private theorem fixed (r : Regs) (ag : Agree rebuildLocs (seeReset state).regs r)
    (cp : Register.CPTR_EL2.get r = Register.CPTR_EL2.get state.regs) : SimdOn r := by
  have feat (f : Feature) : featureAt r f = featureAt state.regs f :=
    (featureAt_of_agree ag (by decide +kernel) f).symm
  have hcr : Register.HCR_EL2.get r = Register.HCR_EL2.get state.regs :=
    (IsaWitness.Release.Export.TwoRunRegAgree.agree_bank64 ag (reg := .HCR_EL2) (by decide +kernel)).symm
  have scr : Register.SCR_EL3.get r = Register.SCR_EL3.get state.regs :=
    (IsaWitness.Release.Export.TwoRunRegAgree.agree_bank64 ag (reg := .SCR_EL3) (by decide +kernel)).symm
  have cp3 : Register.CPTR_EL3.get r = Register.CPTR_EL3.get state.regs :=
    (IsaWitness.Release.Export.TwoRunRegAgree.agree_bank64 ag (reg := .CPTR_EL3) (by decide +kernel)).symm
  have mx : Register.__max_implemented_sveveclen.get r = 128 := by
    have h := congrArg Register.__max_implemented_sveveclen.get
      (ag (.bInt .__max_implemented_sveveclen) (by decide +kernel))
    have eq : Register.__max_implemented_sveveclen.get state.regs =
        Register.__max_implemented_sveveclen.get r := h
    rw [← eq]
    decide +kernel
  have host : hostAt r = true := by
    simp only [hostAt,el2At,hasEL2,hasEL3,IsaWitness.Std.SimdAccess.nonSecure,
      secureEL2,secureEL2Allowed,hostBits,feat,hcr,scr]
    decide +kernel
  have trap : el2TrapUsesFpen r = true := by
    simp only [el2TrapUsesFpen,feat,hcr]
    decide +kernel
  have sm : streaming r = false := by
    have no : featureAt r .FEAT_SME = false := by rw [feat]; decide +kernel
    rw [streaming,no,Bool.false_and]
  refine ⟨⟨by simp [host],?_,by simp [trap],?_⟩,sm,?_⟩
  · intro _
    unfold el2TrapFpenDisabled
    rw [cp,hcr]
    decide +kernel
  · unfold hasEL3 el3TrapEnabled
    rw [feat,cp3]
    decide +kernel
  · have no : featureAt r .FEAT_SME_FA64 = false := by rw [feat]; decide +kernel
    unfold vlQ
    split
    · simp only [lengthAt,lengthAtMode,sm,maximumNonStreamingVectorLength,no,mx,
        Bool.false_eq_true,↓reduceIte,roundedLength]
      repeat first | omega | split
    · rfl

theorem Visit.simd {L : Layout} {s : State} {p : Point} {m : Bytes}
    (h : Visit L state p m s) (a : State) (ha : AtExec s p.word a) : SimdOn a.regs := by
  obtain ⟨f,y,reach⟩ := ha
  obtain ⟨_,_,_,B⟩ := h.track.ready.start
  have ag := reachExec_agree rebuildLocs_reach IsaWitness.Export.S4.s4_fetchInstr
    (reachFetchHyp B.H) reach
  have cp : Agree [.bBitVec_64 .CPTR_EL2] (seeReset s).regs a.regs :=
    reachExec_agree (by decide +kernel) IsaWitness.Export.S4.s4_fetchInstr (reachFetchHyp B.H) reach
  exact fixed a.regs (agree_comp h.track.controls ag)
    ((IsaWitness.Release.Export.TwoRunRegAgree.agree_bank64 cp (reg := .CPTR_EL2) (by decide)).symm.trans (h.fp .CPTR_EL2 (by decide)))
end CertiFFI.Programs.Signer.Runtime.SealWitness.Path
end
