/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Runtime.SealWitness.Path.Advance
public import CertiFFI.Programs.Signer.Function.Runtime.SealWitness.Path.StpPre
public import CertiFFI.Programs.Signer.Function.Runtime.SealWitness.Path.LdpPost
public import CertiFFI.Programs.Signer.Function.Runtime.SealWitness.Path.Bl
public import CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.Step.Sites2
public import CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.Step.Store
public import CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.Step.Load
public import CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.Step.PairCycle
public import CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Step.CycleHop
public import CertiFFI.Card.Rules.Release.Export.LineCert.LdpStp
public import CertiFFI.Card.Rules.Release.Export.LineCert.Rebuild
public import CertiFFI.Card.Rules.Release.Export.CardBlArm
public import CertiFFI.Card.Rules.Release.Export.KitBranchFrame
public import CertiFFI.Card.Rules.Release.Export.LineCert.NextAt
public import CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Step.CodeImage
public import CertiFFI.Card.Rules.Release.Export.SvebLeafFlags
public import CertiFFI.Programs.Signer.Function.Runtime.Proofs.CloneNext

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
attribute [local instance] D2049.RatCarrier.ratReal D2049.RatCarrier.ratLaws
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
open Forms.LoadStore Forms.Branch
open CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.Step
open IsaWitness.Release.Export.ReadReadyView (NormalLeaf)

/-- 64-bit stack-pair source, with the model's handling of XZR. -/
def source (s : State) (r : BitVec 5) := IsaWitness.Forms.Impl.LdstKit.storeData 64 r s.regs

theorem stp_pair (lo hi : BitVec 64) : KitStp.stpLE lo hi = pair16 lo hi := by
  rfl

/-- Recover the entire load view from the store, without hypothesizing
anything about the contents of the intermediate memory. -/
theorem StpPrePost.loadView {s t : State} {pc : BitVec 64} {w : BitVec 32} {x : StpPre.Fields}
    (post : StpPrePost s t x) (r : Ready s pc w) (g : StpPreGuard s w x)
    (normal : ∀ i < 16, NormalLeaf (seeReset s) (pairAddr s x + BitVec.ofNat 64 i)) :
    LineCert.LdpView t.regs.SP_EL0 (source s x.Rt) (source s x.Rt2) (seeReset t) := by
  obtain ⟨_, _, _, B⟩ := r.start
  obtain ⟨_, h1, h2⟩ := Step.cycle_hops B g.av post.cycle
  rw [post.sp]
  refine ⟨h2.rdd (h1.rdd g.sep), ?_, ?_, g.low⟩
  · intro i hi
    rw [el0ReadByte_seeReset, post.bytes i hi, stp_pair]
    rfl
  · intro i hi
    exact SvebLeafFlags.normalLeaf_of_taken h2.1 h2.2
      (SvebLeafFlags.normalLeaf_of_taken h1.1 h1.2 (normal i hi))

theorem Ready.keepSep {s t : State} {pc : BitVec 64} {w : BitVec 32}
    (r : Ready s pc w) (av : FormAvoidsOkPL @scallPT userPcall fullInventory rebuildAvoid w)
    (cyc : UserCycle Rat fullInventory s t)
    (sep : IsaWitness.Cycle.Proof.User.Translation.ReadDescDisjoint (seeReset s)) :
    IsaWitness.Cycle.Proof.User.Translation.ReadDescDisjoint (seeReset t) := by
  obtain ⟨_, _, _, B⟩ := r.start
  obtain ⟨_, h1, h2⟩ := Step.cycle_hops B av cyc
  exact h2.rdd (h1.rdd sep)
end CertiFFI.Programs.Signer.Runtime.SealWitness.Path
end
