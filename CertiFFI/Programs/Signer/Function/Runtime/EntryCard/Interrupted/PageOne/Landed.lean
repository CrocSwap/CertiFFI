/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Runtime.EntryCard.Interrupted.PageOne.ReturnRound
public import CertiFFI.Programs.Signer.Function.Runtime.EntryCard.Interrupted.PageOne.EndRegisters

/-! The evaluated return, given the fetch of the return instruction. -/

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

open CertiFFI.Programs.Signer.Runtime.EntryCard.Interrupted.PageOne.Kernel (ra kernelRegs u F
  fetched)
/-- The start registers with user registers `g`, `sp` at the return address. -/
def userStart (g : Vector (BitVec 64) 31) (sp : BitVec 64) : Regs :=
  { (initial .seal ∅).regs with _PC := ra, gpr := g, SP_EL0 := sp }
def sp2 : BitVec 64 := (initial .seal ∅).regs.SP_EL2
def listed (g : Vector (BitVec 64) 31) (sp : BitVec 64) : Regs :=
  AfterReturn.written (userStart g sp) ra 0x1000#64 sp2 (debugPipe (userStart g sp))
theorem wideEq (g : Vector (BitVec 64) 31) (sp : BitVec 64) :
    (PageOne.Kernel.back g sp).bank_BitVec_64 = (listed g sp).bank_BitVec_64 := by
  have old : (listed g sp).bank_BitVec_64 .MDCCSR_EL0 = 0#64 := by krfl
  have new : (PageOne.Kernel.back g sp).bank_BitVec_64 =
      RegMap.set (listed g sp).bank_BitVec_64 .MDCCSR_EL0 0#64 := by krfl
  rw [new, ← old]
  funext j
  by_cases h : j = .MDCCSR_EL0 <;> simp [RegMap.set, h]
theorem boolEq (g : Vector (BitVec 64) 31) (sp : BitVec 64) :
    (PageOne.Kernel.back g sp).bank_Bool = (listed g sp).bank_Bool := by
  funext k
  have a : (PageOne.Kernel.back g sp).bank_Bool k =
    ((((initial .seal ∅).regs.bank_Bool.set .InGuardedPage false).set
    .__ExclusiveMonitorSet false).set .__InstructionStep false).set .InGuardedPage false k :=
      by krfl
  have b : (listed g sp).bank_Bool k =
    (((initial .seal ∅).regs.bank_Bool.set .InGuardedPage false).set
    .__InstructionStep false).set .__ExclusiveMonitorSet false k := by krfl
  rw [a, b]
  simp only [RegMap.set]
  repeat' split
  all_goals simp_all
theorem backListed (g : Vector (BitVec 64) 31) (sp : BitVec 64) :
    PageOne.Kernel.back g sp = listed g sp := by
  have h : PageOne.Kernel.back g sp = { listed g sp with
    bank_BitVec_64 := (PageOne.Kernel.back g sp).bank_BitVec_64, bank_Bool :=
      (PageOne.Kernel.back g sp).bank_Bool } := by krfl
  rw [h, wideEq, boolEq]

section
open CertiFFI.Programs.Signer.Runtime.EntryCard.Interrupted.PageOne.Kernel
open IsaWitness.Release.Export.KernelReturn
/-- The fetch of the return instruction from memory `M`. -/
structure FetchOk (g : Vector (BitVec 64) 31) (sp : BitVec 64) (M : Mm) : Prop where
  eqn : ∃ f, __FetchInstr 0x510800#64 (IsaWitness.Release.Export.KernelReturn.atFetch
    (u g sp ra M)) = .ok (.__A64, IsaWitness.Std.Cycle.eretWord) f ∧
    f.regs = fetched g sp ra M ∧ f.mem = M

theorem stateOf_ok {α : Type} (r : EStateM.Result (Sail.Error exception) State α)
    (h : ran r = true) :
    ∃ a, r = .ok a (after r) := by
  cases r with
  | ok a t => exact ⟨a, rfl⟩
  | error e t => cases h

theorem returned {g : Vector (BitVec 64) 31} {sp : BitVec 64} {M : Mm} (h : FetchOk g sp M) :
    ∃ t, Resume Rat (u g sp ra M) t ∧ t.regs = listed g sp ∧ t.mem = M := by
  obtain ⟨f, got, fr, fm⟩ := h.eqn
  obtain ⟨drawn, pre⟩ := stateOf_ok _ (prefix_ok g sp ra M)
  rw [prefix_state] at pre
  have base : f.regs = F g sp ra := fr.trans (f_base g sp ra M ∅)
  have spe : ProfilingOff (beforeDecode f.regs) := by
    intro s hs
    rw [base] at hs
    have es : s = { s with regs := beforeDecode (F g sp ra) } := by rw [← hs]
    have ok := spe_ok g sp ra s
    have st := spe_state g sp ra s
    rw [← es] at ok st
    cases r : StatisticalProfilingEnabled () s with
    | error e t => rw [r] at ok; cases ok
    | ok b t =>
      rw [r] at ok st
      have hb : b = false := by simpa using ok
      subst hb
      have st' : t = _ := st
      exact ⟨t, rfl, by rw [st']; exact hs.symm, by rw [st'], by rw [st'], by rw [st']⟩
  have ret : IsaWitness.Release.Export.KernelReturn.Returns f (PageOne.Kernel.back g sp) :=
    returns_of_checks fun m hm => by
    have em : m = start g sp ra m := by unfold start; rw [← base, ← hm]
    rw [em]
    exact checked g sp m
  obtain ⟨t, res, tr, tm⟩ := assembled (real := Rat) pre (fetchAddr g sp ra M) got
    (by rw [fr]; exact f_el g sp ra M) (by rw [fr]; exact f_nrw g sp ra M)
    (by rw [fr]; exact f_bt g sp ra M) (by rw [fr]; exact f_aa64 g sp ra M)
    (by rw [fr, f_see]; decide) (by rw [fr]; exact f_emu g sp ra M)
    (by rw [fr]; exact f_counters g sp ra M) spe
    (by rw [fr]; exact f_awake g sp ra M) ret (by krfl)
  exact ⟨t, res, tr.trans (backListed g sp), tm.trans fm⟩

theorem evalStart {s : State} (cyc : SailCycleV42 Rat sB s) :
    evalRegs s = userStart s.regs.gpr (initial .seal ∅).regs.SP_EL0 := by
  have pc := (afterMov.2 s cyc).pc
  have e : evalRegs s = { sB.regs with _PC := s.regs._PC, gpr := s.regs.gpr } := rfl
  have r : ra = pcA + 4#64 := by decide +kernel
  have z : ∀ (p : BitVec 64) (g : Vector (BitVec 64) 31),
    ({ s0.regs with _PC := p, gpr := g } : Regs) =
      { (initial .seal ∅).regs with _PC := p, gpr := g, SP_EL0 := (initial .seal ∅).regs.SP_EL0 } :=
        by
    intro p g; krfl
  rw [e, sB_regs, pc, z, ← r]
  rfl

/-- The return exists as soon as the fetch equation holds for the memory of the example. -/
theorem landed {s : State} (cyc : SailCycleV42 Rat sB s)
    (h : FetchOk s.regs.gpr (initial .seal ∅).regs.SP_EL0 sB.mem) : ∃ t, Evaluated s t := by
  obtain ⟨t, res, tr, tm⟩ := returned h
  refine ⟨t, tm, ⟨ra, 0x1000#64, sp2, ?_⟩, _, res⟩
  rw [tr, evalStart cyc]; rfl
end
end CertiFFI.Programs.Signer.Runtime.EntryCard.Interrupted.PageOne
