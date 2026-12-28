/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Runtime.EntryCard.Interrupted.PageOne.Move
public import CertiFFI.Card.Walk.Ret
public import CertiFFI.Card.Walk.CallFrames
public import CertiFFI.Card.Walk.TerminalRet
public import CertiFFI.Card.Interrupt.Entry.ReplayResidue

/-! The cycle `ret` from any state that is ready for it. -/

open IsaWitness.Release.Export.S3RebuildCfg (rebuildAvoid)
open IsaWitness.Release.Export.CycleKeepsUserSplitPL (userPcall)
open IsaWitness.Release.Export.CycleKeepsUserSplitPT (scallPT)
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

theorem retNR : IsaWitness.Release.Export.CardNoRetry.NonRaiserWord retWord = true := by decide +kernel
theorem retAv : FormAvoidsOkPL @scallPT userPcall fullInventory rebuildAvoid retWord := by
  have chk : OpStep.wordRetAvoidsOk retWord = true := by decide +kernel
  simp only [OpStep.wordRetAvoidsOk,Bool.and_eq_true] at chk
  exact CertiFFI.Card.Walk.ChecksFor.avoids ⟨chk.1,chk.2⟩ rfl fun l hl =>
    List.mem_append_left _ (List.mem_append_left _ hl)
open CertiFFI.Programs.Signer.Runtime.Seal.ArchWitness (entry)

theorem retCycle {P : VA → Prop} {e t : State} {k : LinuxK} {tid : Nat}
    (h : At P e t k (pcA + 4#64) retWord) (facts : CoreFacts e.regs)
    (covers : ∀ j < 4, P (pcA + 4#64 + BitVec.ofNat 64 j)) (link : t.regs.gpr[30] = entry) :
    ∃ u, SailCycleV42 Rat t u ∧ u.regs.PSTATE.EL = 0#2 ∧ u.regs._PC = entry ∧
      u.regs.gpr = t.regs.gpr ∧ MachineProfile e u ∧ EntryY.AccessOK (TagClosed P) k u ∧
      CertiFFI.Card.Walk.RetPost t u ⟨30#5⟩ := by
  have guard : CertiFFI.Card.Walk.RetGuard t retWord ⟨30#5⟩ :=
    ⟨by decide +kernel, by decide +kernel, retNR, retAv, h.bt, h.sep, rfl,
      by rw [link]; decide +kernel⟩
  obtain ⟨u, cyc, el, post⟩ := CertiFFI.Card.Walk.ret h.ready guard
  let p : RunStep := ⟨0, false, .cycle, t, u⟩
  have edge : cycleEdge 0 k p .user k := ⟨rfl,rfl,rfl,rfl,rfl,cyc,h.ready.el,el⟩
  have ref : Reference P p retWord := Reference.ofReady h.ready edge (by decide +kernel) covers
  have clean : CertiFFI.Card.Interrupt.Replay.CleanSpan p p.pre.regs._PC 4 := fun j _ =>
    ((post.frame _).trans (byteReset t _)).symm
  have ev : RowEvidence P p retWord :=
    RowEvidence.ofReady ref h.ready clean h.bt (.inl retNR) (by decide +kernel)
  have row : BranchWord retWord := .ret (by decide +kernel)
  have form := liveForm (tid := tid) (k := k) (entry := e) ev (.inl (.inl row.residue)) facts
  have cfg : EntryY.Config (TagClosed P) tid (entryControls (MachineProfile e)) k t := by
    unfold EntryY.Config
    rw [ite_eq_left h.ready.el]
    exact ⟨⟨h.el0,h.profile⟩,h.access⟩
  have out := (form cfg k t cfg (.inl rfl) ⟨rfl, fun _ _ => .inl rfl⟩ h.ready.el).2 u cyc
  unfold CertiFFI.Card.Interrupt.Outcome at out
  rw [ite_eq_left el] at out
  have cfg' := out.2
  unfold EntryY.Config at cfg'
  rw [ite_eq_left el] at cfg'
  exact ⟨u, cyc, el, post.pc.trans link, post.gpr, cfg'.1.2, cfg'.2, post⟩
end CertiFFI.Programs.Signer.Runtime.EntryCard.Interrupted.PageOne
