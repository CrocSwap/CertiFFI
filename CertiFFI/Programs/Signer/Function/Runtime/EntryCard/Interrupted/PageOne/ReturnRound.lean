/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Runtime.EntryCard.Interrupted.PageOne.AfterMoveMemory
public import CertiFFI.Programs.Signer.Function.Runtime.EntryCard.Interrupted.PageOne.Again
public import CertiFFI.Card.Entry.CallSafety.Static

/-! What the state after the return offers, from the evaluated result alone. -/

@[expose] public noncomputable section
open CertiFFI.Card.Interrupt.Entry CertiFFI.Card.Interrupt.Entry.Interrupted

open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.UserView
open IsaWitness.ModelIface.Model IsaWitness.Std.Release IsaWitness.Std.Translate
open CertiFFI.Card.Rules.Release.Export
open CertiFFI.Card.Rules.Release.Export.SvebM1b
open CertiFFI.Card.Rules.Release.Export.CycleKeepsUserSplitPT
open CertiFFI.Card.Rules.Release.Export.CycleKeepsUserSplitPL
open CertiFFI.Card.Rules.Release.Export.S3RebuildCfg
open CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary
open OSWitness.Contract
open Sail ArmFull ArmFull.Functions
open IsaWitness.Forms.Impl
open IsaWitness.Release.Export.FormInventory (fullInventory)
open OSWitness.Machine
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 300000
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

open CertiFFI.Programs.Signer.Runtime.Seal.ProgramWitness
open CertiFFI.Programs.Signer.Runtime.Seal.ArchWitness
open CertiFFI.Programs.Signer.Runtime.EntryCard.Callees
open IsaWitness.Cycle.Proof.User.Translation (ReadDescDisjoint)

open CertiFFI.Programs.Signer.Runtime.Seal.Evidence.Join (kernel record)
open CertiFFI.Programs.Signer.Runtime (SignerFootprint)
open IsaWitness.Std.Regime IsaWitness.Release.Export.Assumptions

/-- What the evaluation of the ERET cycle has to deliver for page one: a kernel state whose ERET
leads to `t`, and `t` = the start registers with PC and general registers of `s`, plus the listed
writes. -/
structure Evaluated (s t : State) : Prop where
  mem : t.mem = sB.mem
  regs : ∃ elr spsr sp,
    t.regs = AfterReturn.written (evalRegs s) elr spsr sp (debugPipe (evalRegs s))
  resume : ∃ u, Resume Rat u t

theorem fixedRegs (m : ArchWitness.Memory) : (initial .seal m).regs = (initial .seal ∅).regs := rfl
theorem noPending : (initial .seal ∅).regs.bank_Option_InterruptID .__GIC_Pending = none := by
  decide +kernel
theorem startBank : sB.regs.bank_BitVec_64 = state.regs.bank_BitVec_64 := by rw [sB_regs]; rfl
theorem evalPending (s : State) : (evalRegs s).bank_Option_InterruptID .__GIC_Pending = none := by
  have h : (evalRegs s).bank_Option_InterruptID = state.regs.bank_Option_InterruptID := by
    show sB.regs.bank_Option_InterruptID = _
    rw [sB_regs]; rfl
  rw [h]
  exact (congrArg (fun r : Regs => r.bank_Option_InterruptID .__GIC_Pending)
    (fixedRegs (memoryOf .seal))).trans noPending
theorem o0 (v : BitVec 64) (r : Regs) :
    (AfterReturn.setElr v r).bank_Option_InterruptID = r.bank_Option_InterruptID := rfl
theorem o1 (v : BitVec 64) (r : Regs) :
    (Register.SPSR_EL2.set v r).bank_Option_InterruptID = r.bank_Option_InterruptID := rfl
theorem o2 (v : BitVec 64) (r : Regs) :
    (AfterReturn.setSp v r).bank_Option_InterruptID = r.bank_Option_InterruptID := rfl
theorem o3 (v : BitVec 32) (r : Regs) :
    (Register._EDSCR.set v r).bank_Option_InterruptID = r.bank_Option_InterruptID := rfl
theorem o4 (v : Bool) (r : Regs) :
    (Register.__BranchTaken.set v r).bank_Option_InterruptID = r.bank_Option_InterruptID := rfl
theorem o5 (v : BranchType) (r : Regs) :
    (Register.Branchtypetaken.set v r).bank_Option_InterruptID = r.bank_Option_InterruptID := rfl
theorem o6 (v : BitVec 1) (r : Regs) :
    (Register.EventRegister.set v r).bank_Option_InterruptID = r.bank_Option_InterruptID := rfl
theorem o7 (v : BitVec 32) (r : Regs) :
    (Register.__ThisInstr.set v r).bank_Option_InterruptID = r.bank_Option_InterruptID := rfl
theorem o8 (v : __InstrEnc) (r : Regs) :
    (Register.__ThisInstrEnc.set v r).bank_Option_InterruptID = r.bank_Option_InterruptID := rfl
theorem o9 (v : BitVec 4) (r : Regs) :
    (Register.__currentCond.set v r).bank_Option_InterruptID = r.bank_Option_InterruptID := rfl
theorem o10 (v : Int) (r : Regs) :
    (Register.SEE.set v r).bank_Option_InterruptID = r.bank_Option_InterruptID := rfl
theorem o11 (v : Bool) (r : Regs) :
    (Register.InGuardedPage.set v r).bank_Option_InterruptID = r.bank_Option_InterruptID := rfl
theorem o12 (v : Bool) (r : Regs) :
    (Register.__InstructionStep.set v r).bank_Option_InterruptID = r.bank_Option_InterruptID := rfl
theorem o13 (v : Bool) (r : Regs) :
    (Register.__ExclusiveMonitorSet.set v r).bank_Option_InterruptID = r.bank_Option_InterruptID :=
      rfl
theorem o14 (v : Bool) (r : Regs) :
    (Register.ShouldAdvanceIT.set v r).bank_Option_InterruptID = r.bank_Option_InterruptID := rfl
theorem o15 (v : Bool) (r : Regs) :
    (Register.ShouldAdvanceSS.set v r).bank_Option_InterruptID = r.bank_Option_InterruptID := rfl
theorem o16 (v : BitVec 2) (r : Regs) :
    (Register.BTypeNext.set v r).bank_Option_InterruptID = r.bank_Option_InterruptID := rfl
theorem writtenPending (r : Regs) (elr spsr sp : BitVec 64) (ed : BitVec 32) :
    (AfterReturn.written r elr spsr sp ed).bank_Option_InterruptID = r.bank_Option_InterruptID := by
  unfold AfterReturn.written
  rw [o16, o15, o14, o13, o12, o11, o10, o9, o8, o7, o6, o5, o4, o3, o2, o1, o0]
theorem pageReturn {s t : State} (cyc : SailCycleV42 Rat sB s) (e : Evaluated s t) :
    At (SignerFootprint record) sB t kernel (pcA + 4#64) retWord ∧
    entryConfig record (SignerFootprint record) (MachineProfile sB) kernel t ∧
    userSide t = userSide s ∧ pacKeysOf t = pacKeysOf state ∧ t.regs.PSTATE.I = 0#1 := by
  have a := afterMov.2 s cyc
  obtain ⟨elr, spsr, sp, regs⟩ := e.regs
  have mem : t.mem = s.mem := e.mem.trans a.mem.symm
  have base := baseMov s cyc
  obtain ⟨h, se⟩ := AfterReturn.Returned.ofList mem (Subsingleton.elim _ _) base regs
  have el := a.at1.el0.1
  have c : entryConfig record (SignerFootprint record) (MachineProfile sB) kernel s := by
    unfold entryConfig EntryY.Config
    rw [ite_eq_left el]
    exact ⟨⟨a.at1.el0, a.at1.profile⟩, a.at1.access⟩
  obtain ⟨c', side, keys, ps, pc, _⟩ :=
    AfterReturn.clauses el mem (Subsingleton.elim _ _) base regs c
  refine ⟨?_, c', side, keys.trans ?_, ?_⟩
  · refine At.again a.at1 retStatic ⟨h.rebuild, pc, mem, Subsingleton.elim _ _,
    ?_⟩ ?_ (h.el0 a.at1.el0)
      (h.profile a.at1.profile) (h.access a.at1.access)
    · change t.regs.bank_Option_InterruptID .__GIC_Pending = none
      rw [regs, writtenPending]; exact evalPending s
    · rw [ps]; exact startAt.bt
  · have k : (evalRegs s).bank_BitVec_64 = state.regs.bank_BitVec_64 := startBank
    unfold pacKeysOf
    simp only [k]
  · rw [ps]; exact (congrArg (fun r : Regs => r.PSTATE.I) sB_regs).trans spsrI
end CertiFFI.Programs.Signer.Runtime.EntryCard.Interrupted.PageOne
