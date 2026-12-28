/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Runtime.EntryCard.Interrupted.PageFault.Evicted
public import CertiFFI.Programs.Signer.Function.Runtime.EntryCard.Interrupted.PageFault.Load
public import CertiFFI.Programs.Signer.Function.Card.PublicInverseLoop.ComparatorEntry

/-! The state without the input page meets every condition of the fault theorem, so the comparator's
first instruction really faults there. -/

open IsaWitness.Release.Export.S3Rebuild (NextWordFacts)
open IsaWitness.Release.Export.SvebM1b (fetchScopeAt)
@[expose] public noncomputable section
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
set_option maxHeartbeats 300000
open CertiFFI.Programs.Signer.Runtime.Seal.ProgramWitness CertiFFI.Programs.Signer.Runtime.SealWitness.Path
namespace CertiFFI.Programs.Signer.Runtime.EntryCard.Interrupted.PageFault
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

open CertiFFI.Card.Interrupt.Entry
open CertiFFI.Programs.Signer.Runtime.EntryCard.Interrupted CertiFFI.Programs.Signer.Runtime.EntryCard
open CertiFFI.Programs.Signer.Runtime (LaunchRecord SignerFootprint)
open CertiFFI.Programs.Signer.Runtime.Seal CertiFFI.Programs.Signer.Runtime.Seal.ArchWitness
open CertiFFI.Programs.Signer.Runtime.Seal.Evidence CertiFFI.Programs.Signer.Runtime.Seal.Evidence.Join
open CertiFFI.Programs.Signer.Function.Card.LessThanBit (CardEntryU CardEntryS)
open CertiFFI.Card.Interrupt CertiFFI.Card.Walk
open OSWitness.Standard OSWitness.Linux OSWitness.Contract
open IsaWitness.Chip
open IsaWitness.Std (State)
set_option maxRecDepth 40000
set_option maxHeartbeats 2500000
open CertiFFI.Programs.Signer.Runtime.EntryCard.Interrupted.Comparator.Start
open CertiFFI.Programs.Signer.Function.Card.PublicInverseLoop
open CertiFFI.Programs.Signer.Function.Card.LessThanBit (words)
open CertiFFI.Card.Rules.Release.Export.KitMem (TagClosed)
open IsaWitness.Release.Export.FaultProjection

theorem memES : sE = initial .comparator (unmap memC) := rfl
theorem regsE : sE.regs = (initial .comparator ∅).regs := regsP _ _

theorem dataE : DataMemoryBacked sE := by
  have c := (chip (bt := .comparator) memC).chip
  rw [reset] at c
  have r := entryRun (bt := .comparator) memC
  exact cut.data ⟨r.el0,r.aarch64,c.noAArch32Above,c.aa64el0⟩ Comparator.Start.data

theorem chipE : IsaWitness.Release.Export.Assumptions.ChipPremises (seeReset sE) := (chip _).chip
theorem osE : OsMaintainedPremises (seeReset sE) := by rw [sE_reset]; exact maintained _ dataE
theorem runE : IsaWitness.Release.Export.S3RebuildStart.EntryRun (seeReset sE) := by rw [sE_reset]; exact entryRun _

theorem controlsE : MemModel.Bridge.EL0.EL0 sE ∧ MachineProfile sE sE := by
  have h : CertiFFI.Card.Interrupt.Entry.HostCfg (seeReset sE) := host _
  have f := (chip (bt := .comparator) (unmap memC)).feat
  have bti : featureAt (initial .comparator ∅).regs .FEAT_BTI = true := by decide +kernel
  exact MachineProfile.ofEntry (s := sE) chipE osE runE h.1 h.2.1 h.2.2 f.1 f.2
    (by rw [regsE]; exact bti)
    (by change Register.BTypeNext.get (seeReset sE).regs = 0#2; rw [sE_reset]; rfl)

theorem guardedE (v : VA) (b : Bool) (h : UserView.el0FetchGuarded? sE v = some b) :
    UserView.el0FetchGuarded? sC v = some b := by
  unfold UserView.el0FetchGuarded? at h ⊢
  rw [cut.cfg] at h
  cases e : cfgAt sC v with
  | none => rw [e] at h; simp at h
  | some c =>
    rw [e] at h
    by_cases g : Gone v
    · have z := cut.gone v c fetchAccess e g
      simp only [Option.bind_eq_bind, Option.bind_some, fetchAccess] at h z
      unfold UserView.okGuarded at h
      rw [z] at h
      simp at h
    · have z := cut.same v c fetchAccess e g
      simp only [Option.bind_eq_bind, Option.bind_some, fetchAccess] at h z ⊢
      rw [z] at h
      exact h

/-- The machine settings are those of the start state. -/
theorem profileE : MachineProfile sC sE := by
  obtain ⟨⟨tpl, guard, upper, host, tbi, next⟩, early, back, mem⟩ := controlsE.2
  refine ⟨⟨⟨?_, ?_⟩, ?_, upper, host, ?_, next⟩, early, back, mem⟩
  · rw [← sE_regs]; exact tpl.fields
  · rw [← sE_regs]; exact tpl.debug
  · intro v b h
    unfold UserView.fetchGuarded
    rw [guardedE v b h]; rfl
  · intro v c lo e
    rw [← cut.cfg v]; exact tbi v c lo e

theorem accessC : InitialAccess record kernel sC := by
  obtain ⟨_,_,_,a,_⟩ := Comparator.Start.ready; exact a

theorem tablesE : CertiFFI.Card.Interrupt.Tables sE := (cut.access rfl accessC).tables

theorem codeC (v : VA) : IsaWitness.Release.Export.CodeFetchView.FetchBacked sC v := by
  have old := fetchBacked (bt := .comparator) v
  rw [resetState] at old
  exact Comparator.Start.same.fetchBacked old

theorem scopeE : ∃ (c : Translate.Cfg) (acc : AccessDescriptor),
    ifetchAcc sE = some acc ∧ Translate.InScope sE sE.regs._PC acc c ∧ c.oaBits < 56 := by
  have early := controlsE.2.early
  have e : resetSeeV42 sE = sE := sE_reset
  rw [e] at early
  have h := chipE
  have o := osE
  have r := runE
  rw [sE_reset] at h o r
  have ce : CycleExecReady sE :=
    ⟨⟨o.debugOff, ⟨r.el0, r.aarch64, h.noAArch32Above, h.securityEncoding,
      h.aa64el0, h.census.pmuCounters⟩, o.cycleReady, early.noReset⟩, early.ns⟩
  obtain ⟨c, hc⟩ := Option.isSome_iff_exists.mp (dataE.cfg sE.regs._PC)
  obtain ⟨acc, ha, sc⟩ := fetchScopeAt ce hc (cut.fetchBacked (codeC _) c hc)
  refine ⟨c, acc, ha, sc, ?_⟩
  apply small (bt := .comparator) c
  rw [resetState, ← sC_regs, ← Comparator.Start.same.cfg, ← sE_regs, ← cut.cfg]
  exact hc

/-- The four bytes at the entry. -/
def byte0 (i : Nat) : BitVec 8 :=
  CertiFFI.Programs.Signer.Function.Card.LessThanBit.codeBytes.getD i 0
theorem word0 : codeWord (byte0 0) (byte0 1) (byte0 2) (byte0 3) = words 0 := by decide +kernel
theorem site0 : ∀ i : Fin 4, let v := compPC + BitVec.ofNat 64 i.val
    pageClass (page v) = some (false,true) ∧ far v = true ∧ ¬ Gone v := by decide +kernel
theorem pcE : sE.regs._PC = compPC := by
  rw [regsE]
  change pointer Facts.lessThanBitOff = addr record Facts.lessThanBitOff
  exact (pointer_eq (r := record) rfl Facts.lessThanBitOff).symm

theorem codeE : CodeAtPC sE sE.regs._PC (byte0 0) (byte0 1) (byte0 2) (byte0 3) := by
  have img : Step.CodeImg sE compPC 4 byte0 := by
    intro i hi
    obtain ⟨pg, fr, out⟩ := site0 ⟨i,hi⟩
    obtain ⟨_, fetch, _⟩ := codeImageOf (bt := .comparator) (p := compPC) (n := 4)
      (fun i hi => (site0 ⟨i,hi⟩).1) i hi
    rw [resetState] at fetch
    refine ⟨?_, ?_, cut.fetchBacked (codeC _)⟩
    · have len : i < CertiFFI.Programs.Signer.Function.Card.LessThanBit.codeBytes.length := by
        rw [CertiFFI.Programs.Signer.Function.Card.LessThanBit.codeBytes_length]; omega
      have value := compCodeBytes i (by omega)
      have b : virtualByte (compPC + BitVec.ofNat 64 i) = byte0 i := by
        refine (comparatorBytes i len).trans ?_
        unfold byte0
        simp [List.getD, List.getElem?_eq_getElem len]
      exact (cut.kept out).trans ((Comparator.Start.kept fr).trans (value.trans (congrArg some b)))
    · rw [cut.fetchOff out, Comparator.Start.same.fetchPA]; exact fetch
  have h := img.codeAt (k := 0) (by decide)
  simp only [BitVec.add_zero] at h
  rw [pcE]
  exact h

theorem startE : ∃ c acc sF, IsaWitness.Release.Export.S3Rebuild.Start Rat fullInventory sE c acc (words 0) sF := by
  obtain ⟨cls, l, i, e, k, retry⟩ := CertiFFI.Programs.Signer.Function.Card.LessThanBit.Words.word0_static
  have N : NextWordFacts fullInventory sE (byte0 0) (byte0 1) (byte0 2) (byte0 3) := by
    refine ⟨scopeE, ?_, codeE, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [regsE]; decide +kernel
    all_goals rw [word0]
    · exact cls
    · exact l
    · exact i
    · exact e
    · exact k
    · exact retry
  have scope : IsaWitness.Std.Cycle.Proof.CfgScope (initial .comparator ∅) := by
    unfold IsaWitness.Std.Cycle.Proof.CfgScope; decide +kernel
  rw [← word0]
  exact start_of_entry chipE osE runE
    (by
      rw [sE_reset]
      unfold IsaWitness.Std.Cycle.Proof.CfgScope at scope ⊢
      rw [regsE]; exact scope)
    (by rw [sE_reset]; exact emulator _) (by rw [sE_reset]; exact ArchWitness.user _)
    (by rw [sE_reset]; exact N)
    (fun h => by
      rw [sE_reset, regsE] at h
      exact absurd h (by decide +kernel)) (fun _ _ h => h)

theorem x1 : sE.regs.gpr[1] = comparatorArg1 := by rw [regsE]; decide +kernel

/-- The address the load at the entry reads first. -/
def hole : VA := sE.regs.gpr[1] + 8#64
theorem hole_eq : hole = comparatorArg1 + 8#64 := by unfold hole; rw [x1]
theorem hole_gone : Gone hole := by rw [hole_eq]; decide +kernel

/-- The first instruction of the comparator, a load, really faults in this state: a data abort at
the address of the second input. -/
theorem faults : ∃ t, EntryStep Rat sE t ∧ Faulted sE t hole := by
  obtain ⟨c, acc, sF, B⟩ := startE
  have f := (chip (bt := .comparator) (unmap memC)).feat
  have bti : featureAt (initial .comparator ∅).regs .FEAT_BTI = true := by decide +kernel
  have el : (initial .comparator ∅).regs.PSTATE.EL = 0#2 := by decide +kernel
  have bt : (initial .comparator ∅).regs.PSTATE.BTYPE = 0#2 := by decide +kernel
  have q : QuietPend (initial .comparator ∅).regs := by unfold QuietPend; decide +kernel
  refine comparator_faults B sE_reset ?_ ?_ controlsE.2.replay.2.2.2.1 ?_ ?_ ?_ ?_ ?_ ?_ tablesE
    ⟨fun c hc => noUpdate hc _, fun c hc => noUpdate hc _⟩ ?_ (cut.byteGone hole_gone)
  · rw [regsE]; decide +kernel
  · exact cut.sep (Comparator.Start.same.sep readDescDisjoint)
  · rw [regsE]; exact bt
  · rw [← word0]; exact IsaWitness.Release.Export.CodeFetchView.fetchWord_of_code codeE
  · rw [x1]; decide +kernel
  · rw [x1]; decide +kernel
  · rw [regsE]; exact q
  · exact ⟨by rw [regsE]; exact el, f.1, f.2, by rw [regsE]; exact bti,
      by rw [regsE]; exact bt⟩
  · rw [regsE]; exact ⟨_, ArchWitness.core⟩

/-- The fetch of that instruction has no open choice. -/
theorem fetchE : OSWitness.Deploy.NoResidual.AtFetch sE := by
  obtain ⟨c, acc, ha, sc, _⟩ := scopeE
  refine ⟨c, acc, sc.cfg, ha, ?_⟩
  rw [IsaWitness.ModelIface.Arch.S3Fetch.Facts.ifetchAcc_access ha]
  have hc := sc.cfg
  rw [pcE] at hc ⊢
  have out : ¬ Gone compPC := by decide +kernel
  have here : untag compPC < 2^31 := by decide +kernel
  have cls : pageClass (vpn compPC * 4096) = some (false,true) := by decide +kernel
  have hC := (cut.cfg compPC).symm.trans hc
  have h0 := (Comparator.Start.same.cfg compPC).symm.trans hC
  obtain ⟨d, hd, low, tb⟩ := lowConfig (bt := .comparator) here
  have e := Option.some.inj (h0.symm.trans hd)
  subst e
  rw [cut.same _ _ _ hC out, Comparator.Start.same.tr _ _ _ h0]
  exact (translations (bt := .comparator) low tb here cls _).2.1

end CertiFFI.Programs.Signer.Runtime.EntryCard.Interrupted.PageFault
end
