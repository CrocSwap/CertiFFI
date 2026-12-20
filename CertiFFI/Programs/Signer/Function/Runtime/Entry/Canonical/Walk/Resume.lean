/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Runtime.Entry.Canonical.Walk.Platform
public import CertiFFI.Programs.Signer.Function.Runtime.EntryCard.Progress
public import CertiFFI.Programs.Signer.Function.Runtime.SealWitness.Path.Cursor
@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Runtime.EntryCard.Canonical.Walk
open CertiFFI.Programs.Signer.Runtime.SealWitness.Path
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
attribute [local instance] SveV1Closed.missingSysValid SveV1Closed.step_StepFacts
attribute [local instance] IsaWitness.Release.Export.FormInventory.formsOpen
local notation "I₀" => (IsaWitness.Forms.Export.instance (Q := @CensusEncQV2)
  (V := IsaWitness.Release.Export.FormInventory.quiet))

attribute [local instance] SveV1Closed.s3V2Top_Facts
attribute [local instance] SveV1Closed.modelFacts_ForArch
attribute [local instance] SveV1Closed.modelFacts_Kit_Memory_Security
attribute [local instance] SveV1Closed.arch_ArchFacts_Translate
attribute [local instance] SveV1Closed.arch_ArchFacts_Translate_PropsWalk
attribute [local instance] SveV1Closed.arch_ArchFacts_Fetch_FetchWord
attribute [local instance] SveV1Closed.step_S3ExecSet
attribute [local instance] SveV1Closed.step_S3ExecChain
attribute [local instance] SveV1Closed.step_S3MemHelpers
attribute [local instance] SveV1Closed.arch_S3Fetch
attribute [local instance] SveV1Closed.modelFacts_Add_PairReads
attribute [local instance] SveV1Closed.arch_ArchFacts_Translate_L2_TopAddr
attribute [local instance] SveV1Closed.arch_ArchFacts_Translate_L2_TopFull
attribute [local instance] SveV1Closed.arch_ArchFacts_Translate_L2_TopFrame
attribute [local instance] SveV1Closed.arch_ArchFacts_Translate_WpDet
attribute [local instance] SveV1Closed.arch_ArchFacts_Translate_L2_Loop
attribute [local instance] SveV1Closed.arch_ArchFacts_Translate_L2_Pre
attribute [local instance] SveV1Closed.arch_ArchFacts_Translate_L2_AFDB
attribute [local instance] SveV1Closed.arch_ArchFacts_Translate_L2_Igp
attribute [local instance] SveV1Closed.arch_ArchFacts_Translate_L2_S1Top
attribute [local instance] SveV1Closed.arch_ArchFacts_Translate_L2_Tail
attribute [local instance] SveV1Closed.arch_ArchFacts_Fetch_FetchTransport
attribute [local instance] SveV1Closed.arch_ArchFacts_Fetch_FetchControl
attribute [local instance] SveV1Closed.s3V2Top_Leaves
attribute [local instance] SveV1Closed.arch_ArchFacts_Exception_RestoreAlg
attribute [local instance] SveV1Closed.arch_ArchFacts_Exception_RestoreCompose
attribute [local instance] SveV1Closed.arch_ArchFacts_Exception_RestoreComposeMono
attribute [local instance] SveV1Closed.modelFacts_Model_EndOfDecode
attribute [local instance] SveV1Closed.arch_ArchFacts_Debug_Off_Pmu
attribute [local instance] SveV1Closed.step_UserEndFrame
attribute [local instance] SveV1Closed.modelFacts_Model_LocFrame_Restore
attribute [local instance] SveV1Closed.step_S3Undef
attribute [local instance] SveV1Closed.arch_S3ProfileOff
attribute [local instance] SveV1Closed.arch_S3Interrupt
attribute [local instance] SveV1Closed.step_S3SyncEnd
attribute [local instance] SveV1Closed.arch_ArchFacts_Open_Translate_IgpCongr
open S3Rebuild S3RebuildCfg.CfgCarry CycleKeepsUser CycleKeepsUserOk
open IsaWitness.Std.Cycle.InstrFrame IsaWitness.Std.Cycle.Proof.S3V2Surge
open IsaWitness.Release IsaWitness.Release.Export IsaWitness.Std.Regime
open CertiFFI.Card.Rules.Std.Cycle
open CertiFFI.Card.Execution.Assumptions
open IsaWitness.Release.Export.CodeFetchView (codeWord)
open IsaWitness.ModelIface.Arch.Export.QuietPoll (QuietPend)
open S3RebuildMem
local instance : IsaWitness.Cycle.Proof.S3V2Top.Facts fullInventory :=
  IsaWitness.Release.s3V2Facts_of_remaining IsaWitness.Release.Export.FormInventory.fullInstance rfl

open CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.Step (el0ReadByte_seeReset)

theorem resume {s t : State} {code : Text} {pc p : BitVec 64} {w v : BitVec 32}
    {inv : InventoryWitnesses} (cur : Cursor code s pc w)
    (lr : s.regs.gpr[30] = p) (site : code p v) (returned : t.regs._PC = s.regs.gpr[30])
    (bt : t.regs.PSTATE.BTYPE = 0#2) (quiet : QuietPend t.regs)
    (ls : featureAt (seeReset t).regs .FEAT_LS64 = false)
    (back : CalleeSummary.Resumes Rat inv s t) (walk : KeepsWalk s t)
    (frame : ∀ q b, code q b → ∀ i < 4,
      el0ReadByte? t (q + BitVec.ofNat 64 i) = el0ReadByte? s (q + BitVec.ofNat 64 i)) :
    Cursor code t p v := by
  have kept := walk (Step.Keeps (seeReset s)) (fun h hop => h.trans (.of_hop hop)) (.refl _)
  have image : ∀ q b, code q b → FetchAt t q b := by
    intro q b h
    obtain ⟨al,st,img,hi,eq⟩ := cur.image q b h
    refine ⟨al,st,img,Step.CodeImg.keepK kept ?_ hi,eq⟩
    intro i hi
    rw [el0ReadByte_seeReset,el0ReadByte_seeReset]
    exact frame q b h i hi
  obtain ⟨al,st,img,hi,eq⟩ := cur.image p v site
  have codeAt := hi.codeAt (k := 0) (by decide)
  simp only [BitVec.add_zero] at codeAt
  rw [← eq] at st
  obtain ⟨⟨_,_,_,start⟩,facts⟩ := back.2 _ _ _ _ st (by rw [lr]; exact codeAt)
    (by rw [lr]; exact fun j hj => hi.backed hj)
  obtain ⟨r,sm⟩ := (platform_of_start start).ready (returned.trans lr) quiet back.1 ls
    (image p v site) facts.hcfg
  exact ⟨r,sm,bt,walk _ (fun h hop => hop.rdd h) cur.sep,image⟩

end CertiFFI.Programs.Signer.Runtime.EntryCard.Canonical.Walk
end
