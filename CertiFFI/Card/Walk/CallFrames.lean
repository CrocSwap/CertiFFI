/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.Walk.CallFrames
public import IsaWitness.Release.Export.SvebRetAvoid
import CertiFFI.Card.Bridge.Release.Export.UserSveReached
public import CertiFFI.Card.Walk.Checks
public import CertiFFI.Card.Walk.Site.Sites2
public import CertiFFI.Card.Walk.Site.Store
public import CertiFFI.Card.Walk.Site.Load
public import CertiFFI.Card.Walk.Site.PairCycle
public import CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Step.CycleHop
public import CertiFFI.Card.Rules.Release.Export.LineCert.LdpStp
public import CertiFFI.Card.Rules.Release.Export.LineCert.Rebuild

open IsaWitness.Release.Export.S3RebuildCfg (rebuildAvoid)
open IsaWitness.Release.Export.SvebM1b (btLocs eretTop formAvoidsOkPL_append_left)
open IsaWitness.Release.Export.CycleKeepsUserSplitPL (userPcall)
open IsaWitness.Release.Export.CycleKeepsUserSplitPT (callOkUnder_scallPT hk_exc scallPT)
open IsaWitness.Release.Export.ExcCallOk (ExcCtx excCallOk_bti excCallOk_fp excCallOk_spAlign excCallOk_takeException excCtx_of)
open IsaWitness.Release.Export.GcsCallsPT (gcsPopPT_user gcsPushPT_user profilePT_user)
open IsaWitness.Release.Export.MemReadCallOk (memReadP_callOkUnder_userPcall memRead_callOkUnder_userPcall)
open IsaWitness.Release.Export.MemWriteCallOk (memWritePO_callOkUnder_userPcall memWriteP_callOkUnder_userPcall memWrite_callOkUnder_userPcall)
open IsaWitness.Release.Export.ProfileCallOk (profileWs)
open IsaWitness.Release.Export.SvebM1b (formAvoidsOkPL_of_checkL form_mem_filter writesOkL)
open IsaWitness.Release.Export.Walk (candidates pathCalls)
@[expose] public noncomputable section
namespace CertiFFI.Card.Walk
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
open IsaWitness.Release.Export.GcsCallsPT
open IsaWitness.Release.Export.ProfileCallOk
open IsaWitness.Release.Export.MemReadCallOk
open IsaWitness.Release.Export.MemWriteCallOk
open IsaWitness.Release.Export.ExcCallOk
open IsaWitness.Std.Mem.CallFootprintOk
open IsaWitness.Std.Cycle.InstrFrame

structure ChecksFor (ls : List Loc) (w : BitVec 32) : Prop where
  writes : writesOkL ls w = true
  calls : ((candidates w).all fun f =>
    match fullInventory f with
    | none => true
    | some W => W.effects.calls.all fun k => decide (k ∈ pathCalls)) = true

/-- Keep the vector trap control and the two GB10 identity fields
through the concrete entry path. -/
def fpLocs : List Loc := [.bBitVec_64 .CPTR_EL2, .bBitVec_64 .MIDR_EL1, .bBitVec_64 .REVIDR_EL1]

def KeepsFP (w : BitVec 32) : Prop :=
  FormAvoidsOkPL @scallPT userPcall fullInventory (rebuildAvoid ++ fpLocs) w

private theorem readSafe : ∀ y ∈ memReadOkWrites15, ∀ l ∈ rebuildAvoid ++ fpLocs ++ btLocs,
    y.overlaps l = false := by decide +kernel

private theorem profileSafe : ∀ y ∈ profileWs, ∀ l ∈ rebuildAvoid ++ fpLocs ++ btLocs,
    y.overlaps l = false := by decide +kernel

theorem ChecksFor.avoids {ls : List Loc} {ref w : BitVec 32} (c : ChecksFor ls ref)
    (eq : candidates w = candidates ref) (sub : ∀ l ∈ ls, l ∈ rebuildAvoid ++ fpLocs ++ btLocs) :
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

theorem ChecksFor.keep {ref w : BitVec 32} (c : ChecksFor (rebuildAvoid ++ fpLocs ++ btLocs) ref)
    (eq : candidates w = candidates ref) : KeepsFP w :=
  formAvoidsOkPL_append_left (c.avoids eq (fun _ h => h))

theorem ChecksFor.cont {ref w : BitVec 32} (c : ChecksFor (rebuildAvoid ++ fpLocs ++ btLocs) ref)
    (eq : candidates w = candidates ref) (ne : w.extractLsb' 12 20 ≠ eretTop) :
    Continues w := by
  have av := c.avoids eq (fun _ h => h)
  have sub : ∀ l ∈ rebuildAvoid ++ btLocs, l ∈ rebuildAvoid ++ fpLocs ++ btLocs := by
    intro l h
    simp only [List.mem_append] at *
    exact h.imp_left Or.inl
  refine ⟨?_,ne⟩
  intro d hd
  obtain ⟨h1,h2⟩ := av d hd
  refine ⟨fun cs hcs real _ _ x => IsaWitness.Cycle.Proof.S3V2.CensusFp.ProgSetsSat.imp'
    (fun _ fp hfp y hy l hl => hfp y hy l (sub l hl)) (h1 cs hcs real x), fun k hk => ?_⟩
  obtain ⟨ws,hws,hav⟩ := h2 k hk
  exact ⟨ws,hws,fun y hy l hl => hav y hy l (sub l hl)⟩

theorem ChecksFor.indirectKeep {ref w : BitVec 32} (c : ChecksFor (rebuildAvoid ++ fpLocs) ref)
    (eq : candidates w = candidates ref) : KeepsFP w :=
  c.avoids eq (fun _ h => List.mem_append_left _ h)

theorem ChecksFor.indirect {ref w : BitVec 32} (c : ChecksFor (rebuildAvoid ++ fpLocs) ref)
    (eq : candidates w = candidates ref) :
    FormAvoidsOkPL @scallPT userPcall fullInventory rebuildAvoid w :=
  formAvoidsOkPL_append_left (c.indirectKeep eq)

end CertiFFI.Card.Walk
end
