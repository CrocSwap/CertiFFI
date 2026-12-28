/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Runtime.EntryCard.Interrupted.PageOne.Move
public import CertiFFI.Card.Walk.Table

/-! What the `mov` cycle leaves unchanged. -/

open IsaWitness.Release.Export.S3RebuildCfg (avoidLocs_sub rebuildAvoid rebuildLocs rebuildLocs_end rebuildLocs_reach rebuildLocs_sub)
open IsaWitness.Release.Export.SvebM1b (calls_of_btiL)
open IsaWitness.Release.Export.Walk (Ready)
open IsaWitness.Release.Export.CycleKeepsUserSplitPL (userPcall)
open IsaWitness.Release.Export.CycleKeepsUserSplitPT (scallPT)
open IsaWitness.Release.Export.SvebM1b (formAvoidsOkPL_of_checkL reachFetchHyp)
@[expose] public noncomputable section
open CertiFFI.Card.Interrupt.Entry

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
open CertiFFI.Programs.Signer.Runtime.Seal.ProgramWitness
open CertiFFI.Programs.Signer.Runtime.SealWitness.Path
namespace CertiFFI.Programs.Signer.Runtime.EntryCard.Interrupted.PageOne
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
open IsaWitness.Release.Export.CodeFetchView (codeWord)
open IsaWitness.ModelIface.Arch.Export.QuietPoll (QuietPend)
open S3Rebuild IsaWitness.Release.Export.S3RebuildCfg.CfgCarry

local instance : IsaWitness.Cycle.Proof.S3V2Top.Facts fullInventory :=
  IsaWitness.Release.s3V2Facts_of_remaining IsaWitness.Release.Export.FormInventory.fullInstance rfl
open Forms.LogicalShift S3RebuildStart CycleKeepsUserOk
open IsaWitness.Release.Export.CodeFetchView (CodeAtPC)

open CertiFFI.Programs.Signer.Runtime.Seal
open CertiFFI.Programs.Signer.Runtime.EntryCard
open CertiFFI.Card.Walk CertiFFI.Card.Interrupt
open OSWitness.Standard OSWitness.Linux
open IsaWitness.Std (State)
open IsaWitness.Chip
open IsaWitness.Forms.Impl.Forms
open CertiFFI.Card.Rules.Release.Export.KitMem (TagClosed)

def iLocs : List Loc := rebuildLocs ++ [.pstate .I]
def iAvoid : List Loc := rebuildAvoid ++ [.pstate .I]
theorem iSub : ∀ l ∈ iLocs, l ∈ iAvoid := by
  intro l hl
  rcases List.mem_append.mp hl with h | h
  · exact List.mem_append_left _ (rebuildLocs_sub l h)
  · exact List.mem_append_right _ h
theorem iReach : ∀ l ∈ iLocs,
    ∀ x ∈ IsaWitness.Std.Cycle.InstrFrame.prefixFp ++ IsaWitness.Std.Cycle.InstrFrame.fetchFp ++
    IsaWitness.ModelIface.Step.S3ExecChain.userMidFp, x.overlaps l = false := by
  intro l hl
  rcases List.mem_append.mp hl with h | h
  · exact rebuildLocs_reach l h
  · cases List.mem_singleton.mp h; decide +kernel
theorem iEnd : ∀ l ∈ iLocs, ∀ x ∈ IsaWitness.Std.Cycle.InstrFrame.endFp, x.overlaps l = false := by
  intro l hl
  rcases List.mem_append.mp hl with h | h
  · exact rebuildLocs_end l h
  · cases List.mem_singleton.mp h; decide +kernel

/-- A word whose forms never write `PSTATE.I` keeps it. -/
theorem keepsI {s t : State} {pc : BitVec 64} {w : BitVec 32} (r : Ready s pc w)
    (av : FormAvoidsOkPL @scallPT userPcall fullInventory iAvoid w)
    (cyc : UserCycle Rat fullInventory s t) : t.regs.PSTATE.I = s.regs.PSTATE.I := by
  obtain ⟨c, a, f, B⟩ := r.start
  have ag : Agree iLocs (seeReset s).regs t.regs :=
    IsaWitness.Release.Export.TwoRunCycleKeep.cycle_keeps_outside iReach iEnd B
      (fun l hl => List.mem_append_left _ (avoidLocs_sub l hl)) iSub av cyc
  exact (IsaWitness.Release.Export.TwoRunCycleKeep.agree_pstate ag .I
    (List.mem_append_right _ (by simp))).symm
theorem movAvoidsI : FormAvoidsOkPL @scallPT userPcall fullInventory iAvoid movWord :=
  formAvoidsOkPL_of_checkL (by decide +kernel) (calls_of_btiL (by decide +kernel))

theorem cycleCfg {s t : State} {pc : BitVec 64} {w : BitVec 32} (r : Ready s pc w)
    (av : FormAvoidsOkPL @scallPT userPcall fullInventory rebuildAvoid w)
    (cyc : UserCycle Rat fullInventory s t) (v : BitVec 64) : cfgAt t v = cfgAt s v := by
  obtain ⟨c, a, f, B⟩ := r.start
  obtain ⟨_, h1, h2⟩ := Step.cycle_hops B av cyc
  have h := (h2.2 v).trans (h1.2 v)
  rwa [IsaWitness.Std.Leak.AtEL.Irq.cfgAt_seeReset,
    IsaWitness.Std.Leak.AtEL.Irq.cfgAt_seeReset] at h

/-- The fetch translation at this PC never asks for a table update. -/
def NoUpdate (s : State) (pc : BitVec 64) : Prop := ∀ c pa u, cfgAt s pc = some c →
  okResult (translate c (memOf s) IsaWitness.Std.UserView.fetchAccess pc) = some (pa,u) → u = none
theorem reachMem {s f x : State} {pc : BitVec 64} {w : BitVec 32} {drawn} (r : Ready s pc w)
    (quiet : NoUpdate s pc) (reach : ReachExec (seeReset s) f x drawn w) : x.mem = s.mem := by
  obtain ⟨c, a, g, B⟩ := r.start
  have H := reachFetchHyp B.H
  obtain ⟨pa, u, tr, up⟩ := IsaWitness.Std.SveV1.reachUpdate H reach
  have cfg : cfgAt (seeReset s) (seeReset s).regs._PC = some c := by
    cases H.tr with
    | mapped h _ _ => exact h.cfg
    | fault _ _ h _ _ => exact h.cfg
  rw [IsaWitness.Std.Leak.AtEL.Irq.cfgAt_seeReset] at cfg
  have pcs : (seeReset s).regs._PC = pc := r.atPC
  rw [pcs] at cfg tr
  have none := quiet c pa u cfg tr
  subst none
  exact up
end CertiFFI.Programs.Signer.Runtime.EntryCard.Interrupted.PageOne
