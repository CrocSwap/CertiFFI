/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Runtime.Link.Comparator
public import CertiFFI.Programs.Signer.Function.Runtime.Link.SingleEntry
public import CertiFFI.Programs.Signer.Function.Runtime.Link.Result
public import CertiFFI.Programs.Signer.Function.Card.LessThanBit.EntryTransferSail
public import CertiFFI.Programs.Signer.Function.Card.LessThanBit.EntryTransferFramed
public import CertiFFI.Programs.Signer.Function.Card.LessThanBit.EntryTransferResident
public import CertiFFI.Programs.Signer.Function.Card.LessThanBit.CT0Index
public import CertiFFI.Programs.Signer.Function.Card.LessThanBit.Progress
public import CertiFFI.Programs.Signer.Function.Runtime.SealWitness.Path.Advance
public import CertiFFI.Programs.Signer.Function.Runtime.Link.ExercisePath
public section
namespace CertiFFI.Programs.Signer.Runtime.Seal.Paths.Generated
open Sail OSWitness.Machine OSWitness.Contract OSWitness.Deploy OSWitness.Linux OSWitness.Standard
open OSWitness.Standard.SealStep OSWitness.Deploy.MemLink
open IsaWitness.Std IsaWitness.Std.MemModel.Bridge
open CertiFFI.Card.Rules.Release.Export
open CertiFFI.Programs.Signer.Runtime.SealWitness.Path
open CertiFFI.Card.OS.Standard.Call
set_option autoImplicit false
set_option maxRecDepth 1500
set_option maxHeartbeats 500000
open CertiFFI.Programs.Signer.Function.Card.LessThanBit
open OSWitness.Standard.V1ProcessFrame
open OSWitness.Standard.SealLink OSWitness.Standard.SealHardware
open IsaWitness.Std.UserView CertiFFI.Card.Rules.Std.UserView.Abi
open CertiFFI.Card.OS.Standard.V1Join
open LinkConsumers
attribute [local instance] CertiFFI.Card.Rules.Release.Export.SveV1Closed.missingSysValid
attribute [local instance] CertiFFI.Card.Rules.Release.Export.SveV1Closed.modelFacts_ForArch
attribute [local instance] CertiFFI.Card.Rules.Release.Export.SveV1Closed.modelFacts_Kit_Memory_Security
attribute [local instance] CertiFFI.Card.Rules.Release.Export.SveV1Closed.arch_ArchFacts_Translate
attribute [local instance] CertiFFI.Card.Rules.Release.Export.SveV1Closed.arch_ArchFacts_Translate_PropsWalk
attribute [local instance] CertiFFI.Card.Rules.Release.Export.SveV1Closed.arch_ArchFacts_Fetch_FetchWord
attribute [local instance] CertiFFI.Card.Rules.Release.Export.SveV1Closed.step_S3ExecSet
attribute [local instance] CertiFFI.Card.Rules.Release.Export.SveV1Closed.step_S3ExecChain
attribute [local instance] CertiFFI.Card.Rules.Release.Export.SveV1Closed.step_S3MemHelpers
attribute [local instance] CertiFFI.Card.Rules.Release.Export.SveV1Closed.arch_S3Fetch
attribute [local instance] CertiFFI.Card.Rules.Release.Export.SveV1Closed.modelFacts_Add_PairReads
attribute [local instance] CertiFFI.Card.Rules.Release.Export.SveV1Closed.arch_ArchFacts_Translate_L2_TopAddr
attribute [local instance] CertiFFI.Card.Rules.Release.Export.SveV1Closed.arch_ArchFacts_Translate_L2_TopFull
attribute [local instance] CertiFFI.Card.Rules.Release.Export.SveV1Closed.arch_ArchFacts_Translate_L2_TopFrame
attribute [local instance] CertiFFI.Card.Rules.Release.Export.SveV1Closed.arch_ArchFacts_Translate_WpDet
attribute [local instance] CertiFFI.Card.Rules.Release.Export.SveV1Closed.arch_ArchFacts_Translate_L2_Loop
attribute [local instance] CertiFFI.Card.Rules.Release.Export.SveV1Closed.arch_ArchFacts_Translate_L2_Pre
attribute [local instance] CertiFFI.Card.Rules.Release.Export.SveV1Closed.arch_ArchFacts_Translate_L2_AFDB
attribute [local instance] CertiFFI.Card.Rules.Release.Export.SveV1Closed.arch_ArchFacts_Translate_L2_Igp
attribute [local instance] CertiFFI.Card.Rules.Release.Export.SveV1Closed.arch_ArchFacts_Translate_L2_S1Top
attribute [local instance] CertiFFI.Card.Rules.Release.Export.SveV1Closed.arch_ArchFacts_Translate_L2_Tail
attribute [local instance] CertiFFI.Card.Rules.Release.Export.SveV1Closed.arch_ArchFacts_Fetch_FetchTransport
attribute [local instance] CertiFFI.Card.Rules.Release.Export.SveV1Closed.arch_ArchFacts_Fetch_FetchControl
attribute [local instance] CertiFFI.Card.Rules.Release.Export.SveV1Closed.s3V2Top_Facts
attribute [local instance] CertiFFI.Card.Rules.Release.Export.SveV1Closed.s3V2Top_Leaves
attribute [local instance] CertiFFI.Card.Rules.Release.Export.SveV1Closed.arch_ArchFacts_Exception_RestoreAlg
attribute [local instance] CertiFFI.Card.Rules.Release.Export.SveV1Closed.arch_ArchFacts_Exception_RestoreCompose
attribute [local instance] CertiFFI.Card.Rules.Release.Export.SveV1Closed.arch_ArchFacts_Exception_RestoreComposeMono
attribute [local instance] CertiFFI.Card.Rules.Release.Export.SveV1Closed.modelFacts_Model_EndOfDecode
attribute [local instance] CertiFFI.Card.Rules.Release.Export.SveV1Closed.arch_ArchFacts_Debug_Off_Pmu
attribute [local instance] CertiFFI.Card.Rules.Release.Export.SveV1Closed.step_UserEndFrame
attribute [local instance] CertiFFI.Card.Rules.Release.Export.SveV1Closed.modelFacts_Model_LocFrame_Restore
attribute [local instance] CertiFFI.Card.Rules.Release.Export.SveV1Closed.step_S3Undef
attribute [local instance] CertiFFI.Card.Rules.Release.Export.SveV1Closed.arch_S3ProfileOff
attribute [local instance] CertiFFI.Card.Rules.Release.Export.SveV1Closed.arch_S3Interrupt
attribute [local instance] CertiFFI.Card.Rules.Release.Export.SveV1Closed.step_S3SyncEnd
attribute [local instance] CertiFFI.Card.Rules.Release.Export.SveV1Closed.step_StepFacts
attribute [local instance] CertiFFI.Card.Rules.Release.Export.SveV1Closed.arch_ArchFacts_Debug_Config
attribute [local instance] CertiFFI.Card.Rules.Release.Export.SveV1Closed.arch_ArchFacts_Exception_AbortHandoff_Part1
attribute [local instance] CertiFFI.Card.Rules.Release.Export.SveV1Closed.arch_ArchFacts_Exception_EntryCatchRuns
attribute [local instance] CertiFFI.Card.Rules.Release.Export.SveV1Closed.arch_ArchFacts_Exception_EntryIesbObserved
attribute [local instance] CertiFFI.Card.Rules.Release.Export.SveV1Closed.arch_ArchFacts_Exception_EntryInterruptRoutes
attribute [local instance] CertiFFI.Card.Rules.Release.Export.SveV1Closed.arch_ArchFacts_Exception_IntHookEl0
attribute [local instance] CertiFFI.Card.Rules.Release.Export.SveV1Closed.arch_Fetch_Receipt_Lo32_Open
attribute [local instance high] CertiFFI.Card.Rules.Release.Export.SveV1Closed.modelFacts_Model_Regime
attribute [local instance high] CertiFFI.Card.Rules.Release.Export.SveV1Closed.modelFacts_Model_SimdAccess
attribute [local instance high] CertiFFI.Card.Rules.Release.Export.SveV1Closed.arch_ArchFacts_Open_Translate_IgpCongr
open CertiFFI.Card.Rules.Std.UserView.Abi CertiFFI.Card.OS.Standard.V1Join
open CertiFFI.Card.Rules.Release.Export.SveV1Closed
open IsaWitness.Std.UserView IsaWitness.Std.Cycle

open CertiFFI.Card.Rules.Std.Cycle
open IsaWitness.Std IsaWitness.ModelIface.Model IsaWitness.Std.Cycle IsaWitness.Std.UserView
open IsaWitness.Std.Cycle.Proof IsaWitness.Cycle.Proof.User IsaWitness.Cycle.Proof.S3V2.SeeRetryInv
open CertiFFI.Card.Rules.Release.Export.SvebM1b CertiFFI.Card.Rules.Release.Export.S3Rebuild
open CertiFFI.Card.Rules.Release.Export.CycleKeepsUserSplitPL CertiFFI.Card.Rules.Release.Export.CycleKeepsUserSplitPT
open IsaWitness.Release.Export.CodeFetchView IsaWitness.Release
open CertiFFI.Card.Rules.Release.Export.S3RebuildCfg CertiFFI.Card.Rules.Release.Export.S3RebuildStart
open IsaWitness.Std.Release IsaWitness.Std.TwoRun IsaWitness.Release.TwoRun
open IsaWitness.ModelIface.Arch.Export.QuietPoll (QuietPend)
open CertiFFI.Programs.Signer.Function.Card.LessThanBit.CT0Run

theorem jointAtEntry {g : Setup} {a : Input} (r : LaunchRecord) (D : DeploymentConstraints r.os) (img : Image)
    (k : LinuxK) {s xs e} (initial : s.regs.PSTATE.EL = 0#2)
    (preSteps : Steps s xs e)
    (el : e.regs.PSTATE.EL = 0#2)
    (a0 a1 a2 a3 b0 b1 b2 b3 pa pb ret : VA)
    (distinct : pa ≠ pb) (al : pa.toNat % 8 = 0) (bl : pb.toNat % 8 = 0)
    (ent : CardEntryU a0 a1 a2 a3 b0 b1 b2 b3 (addr r Facts.lessThanBitOff) pa pb ret r.base img (userSide e))
    (sealedAt : Sealed r.base Facts.sealOff (userSide e))
    (foot : ∀ x, InFc (addr r Facts.lessThanBitOff) pa pb x → SignerFootprint r x)
    (x : X g a r k s)
    (early : ∀ u ∈ xs, u.regs._PC ≠ addr r Facts.lessThanBitOff)
    (quiet : LinuxQuiet (r.tidOf r.main) (SignerFootprint r) k (userSide e))
    (isolated : RseqCsIsolated (r.tidOf r.main) k)
    (sys : CardEntryS (addr r Facts.lessThanBitOff) pa pb e)
    (pending : QuietPend e.regs) : Joint g a r D img := by
  have hx0 : (track e.regs.gpr).x0 = pa := ent.x0
  have hx1 : (track e.regs.gpr).x1 = pb := ent.x1
  have hret : (track e.regs.gpr).x30 = ret := ent.x30
  subst pa pb ret
  have resident := EntryTransfer.resident_of_entry ent
  have body := bodyXV_of_entry I0 hI0 Words.invNoLs64 (real := Rat)
    IsaWitness.Export.C2.cfgAtControlLocal IsaWitness.Export.S4.s4_fetchInstr
    ⟨IsaWitness.Export.CallNoSee.primNoSee_call IsaWitness.ModelIface.Step.Export.ModelCallsNoSee.modelCallsNoSee⟩
    (CanonDraws.canon_seeClean I0 hI0) (CanonDraws.canon_drawsSafe I0 hI0 Rat)
    _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ent sys el
    (fun _ f hf => Words.invNoLs64_ls64 f hf) Words.invNoLs64_sub Words.invNoLs64_of_full
  obtain ⟨⟨j,hj,pc,inv,xv⟩,_⟩ := body
  have atZero : e.regs._PC = addr r Facts.lessThanBitOff + BitVec.ofNat 64 (4*0) := by
    simpa using (SvebAbiView.abiView_pc e el).symm.trans ent.pc
  have eq := idx_inj hj (by decide : 0 < 35) (pc.symm.trans atZero)
  subst j
  obtain ⟨ys,z,run,_,returned,first,late,ok⟩ :=
    comparator a0 a1 a2 a3 b0 b1 b2 b3 _ _ ent.retLine ent.retLow 34 0 rfl e pc inv xv sys resident pending
  have fixed := singleEntry r img k preSteps run ent early late quiet isolated ok
  cases run with
  | cons cyc post log tail =>
    exact jointAtReturn r D img k initial preSteps cyc el post log tail a0 a1 a2 a3 b0 b1 b2 b3
      _ _ _ distinct al bl ent sealedAt foot first returned x fixed

end CertiFFI.Programs.Signer.Runtime.Seal.Paths.Generated
end
