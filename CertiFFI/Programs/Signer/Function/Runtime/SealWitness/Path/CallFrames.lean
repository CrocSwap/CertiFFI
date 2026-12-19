/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Rules.Release.Export.SvebRetAvoid
import CertiFFI.Card.Bridge.Release.Export.UserSveReached
public import CertiFFI.Programs.Signer.Function.Runtime.SealWitness.Path.Checks
public import CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.Step.Sites2
public import CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.Step.Store
public import CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.Step.Load
public import CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.Step.PairCycle
public import CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Step.CycleHop
public import CertiFFI.Card.Rules.Release.Export.LineCert.LdpStp
public import CertiFFI.Card.Rules.Release.Export.LineCert.Rebuild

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
open CertiFFI.Card.Rules.Release.Export.GcsCallsPT
open CertiFFI.Card.Rules.Release.Export.ProfileCallOk
open CertiFFI.Card.Rules.Release.Export.MemReadCallOk
open CertiFFI.Card.Rules.Release.Export.MemWriteCallOk
open CertiFFI.Card.Rules.Release.Export.ExcCallOk
open IsaWitness.Std.Mem.CallFootprintOk
open IsaWitness.Std.Cycle.InstrFrame

def pathCalls : List CallKind :=
  [.branchTargetException,.spAlignmentFault,.fpAccessTrap,.takeException,.profile,
    .gcsPop,.gcsPush,.read,.readP,.write,.writeP,.writePO]

structure ChecksFor (ls : List Loc) (w : BitVec 32) : Prop where
  writes : writesOkL ls w = true
  calls : ((candidates w).all fun f =>
    match fullInventory f with
    | none => true
    | some W => W.effects.calls.all fun k => decide (k ∈ pathCalls)) = true

private theorem readSafe : ∀ y ∈ memReadOkWrites15, ∀ l ∈ rebuildAvoid ++ btLocs,
    y.overlaps l = false := by decide +kernel

private theorem profileSafe : ∀ y ∈ profileWs, ∀ l ∈ rebuildAvoid ++ btLocs,
    y.overlaps l = false := by decide +kernel

theorem ChecksFor.avoids {ls : List Loc} {ref w : BitVec 32} (c : ChecksFor ls ref)
    (eq : candidates w = candidates ref) (sub : ∀ l ∈ ls, l ∈ rebuildAvoid ++ btLocs) :
    FormAvoidsOkPL @scallPT userPcall fullInventory ls w := by
  refine formAvoidsOkPL_of_checkL ?_ ?_
  · unfold writesOkL
    unfold candidates at eq
    rw [eq]
    exact c.writes
  intro d hd k hk
  have hf : d.form ∈ candidates ref := eq ▸ (show d.form ∈ candidates w from form_mem_filter hd)
  have hc := List.all_eq_true.mp c.calls d.form hf
  rw [d.inInv] at hc
  have h : k ∈ pathCalls := of_decide_eq_true (List.all_eq_true.mp hc k hk)
  have ctx : ∀ s, userPcall s → ExcCtx s :=
    fun _ h => excCtx_of h.2.2.1 h.2.2.2.1 h.2.2.2.2.1
  have hr := fun y hy l hl => readSafe y hy l (sub l hl)
  simp only [pathCalls, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨[], .inr (callOkUnder_scallPT (hk_exc rfl) (excCallOk_bti _ _ ctx)), by simp⟩
  · exact ⟨[], .inr (callOkUnder_scallPT (hk_exc rfl) (excCallOk_spAlign _ _ ctx)), by simp⟩
  · exact ⟨[], .inr (callOkUnder_scallPT (hk_exc rfl) (excCallOk_fp _ _ ctx fun _ _ h => h)), by simp⟩
  · exact ⟨[], .inr (callOkUnder_scallPT (hk_exc rfl) (excCallOk_takeException _ _ ctx fun _ _ h => h)), by simp⟩
  · exact ⟨_, .inr profilePT_user, fun y hy l hl => profileSafe y hy l (sub l hl)⟩
  · exact ⟨[], .inr gcsPopPT_user, by simp⟩
  · exact ⟨[], .inr gcsPushPT_user, by simp⟩
  · exact ⟨_, .inr (memRead_callOkUnder_userPcall _), hr⟩
  · exact ⟨_, .inr (memReadP_callOkUnder_userPcall _), hr⟩
  · exact ⟨_, .inr (memWrite_callOkUnder_userPcall _), hr⟩
  · exact ⟨_, .inr (memWriteP_callOkUnder_userPcall _), hr⟩
  · exact ⟨_, .inr (memWritePO_callOkUnder_userPcall _), hr⟩

theorem ChecksFor.cont {ref w : BitVec 32} (c : ChecksFor (rebuildAvoid ++ btLocs) ref)
    (eq : candidates w = candidates ref) (ne : w.extractLsb' 12 20 ≠ eretTop) :
    Continues w := ⟨c.avoids eq (fun _ h => h), ne⟩

theorem ChecksFor.indirect {ref w : BitVec 32} (c : ChecksFor rebuildAvoid ref)
    (eq : candidates w = candidates ref) :
    FormAvoidsOkPL @scallPT userPcall fullInventory rebuildAvoid w :=
  c.avoids eq (fun _ h => List.mem_append_left _ h)

end CertiFFI.Programs.Signer.Runtime.SealWitness.Path
end
