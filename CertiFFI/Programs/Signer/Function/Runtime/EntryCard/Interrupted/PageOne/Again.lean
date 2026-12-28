/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Runtime.EntryCard.Interrupted.PageOne.Move

/-! A state after the return starts the next round. -/

open IsaWitness.Release.Export.CycleKeepsUser (agree_emu)
open IsaWitness.Release.Export.S3Rebuild (NextWordFacts see_rebuildLocs)
open IsaWitness.Release.Export.S3RebuildCfg (cfgAt_of_agree cfgCarry_of_agree cfgCarry_of_hyp rLocs rLocs_sub rebuildLocs)
open IsaWitness.Release.Export.SvebM1b (fetchScopeAt)
open IsaWitness.Release.Export.CycleKeepsUser (agree_comp agree_seeReset)
open IsaWitness.Release.Export.CycleKeepsUserOk (userP_det)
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

open S3RebuildMem CycleKeepsUser IsaWitness.Release.Export.Assumptions
open IsaWitness.Std.Cycle.InstrFrame IsaWitness.Std.Cycle.Proof.S3V2Surge
open IsaWitness.Release IsaWitness.Release.Export IsaWitness.Std.Regime

/-- What the return has to leave as it was. -/
structure Alike (s t : State) : Prop where
  agree : Agree rebuildLocs s.regs t.regs
  pc : t.regs._PC = s.regs._PC
  mem : t.mem = s.mem
  tags : t.tags = s.tags
  idle : Register.__GIC_Pending.get t.regs = none

theorem scope_agree {a b : State} (h : Agree rebuildLocs a.regs b.regs)
    (kept : CycleReadyKept a) : CfgScope b ∧ ModelEmulatorOff b := by
  have hS : Agree IsaWitness.Release.Export.CycleKeepsUser.keepLocs a.regs b.regs :=
    fun l hl => h l (IsaWitness.Release.Export.S3RebuildCfg.keepLocs_sub l hl)
  have eF := featureAt_of_agree hS (by decide)
  obtain ⟨sa, sb, sc, sd, se⟩ := kept.scope
  refine ⟨⟨?_, ?_, (eF _).symm.trans sc, (eF _).symm.trans sd, ?_⟩, ?_⟩
  · exact (Atom.holds_of_agree hS _ (l := .bBitVec_64 .MDSCR_EL1) rfl (by decide)).symm.trans sa
  · exact (Atom.holds_of_agree hS _ (l := .bBitVec_64 .PMUSERENR_EL0) rfl (by decide)).symm.trans sb
  · exact (Atom.holds_of_agree hS _ (l := .bBitVec_64 .MDSCR_EL1) rfl (by decide)).symm.trans se
  · show b.regs.«__emulator_termination_opcode» = none
    rw [← agree_emu hS (by decide)]; exact kept.emuOff

theorem At.again {P : VA → Prop} {e s t : State} {k : LinuxK} {pc : BitVec 64} {w : BitVec 32}
    (h : At P e s k pc w) (static : LineCert.WordStatic w) (same : Alike s t)
      (bt : t.regs.PSTATE.BTYPE = 0#2)
    (el0 : MemModel.Bridge.EL0.EL0 t) (profile : MachineProfile e t)
    (access : EntryY.AccessOK (TagClosed P) k t) : At P e t k pc w := by
  obtain ⟨c, a, f, B⟩ := h.ready.start
  have ag : Agree rebuildLocs (seeReset s).regs (seeReset t).regs :=
    agree_comp (agree_comp (fun l hl =>
      IsaWitness.ModelIface.ModelFacts.Model.LocFrame.Alg.Facts.agree_symm (l := l) (fun x hx => by
        rw [List.mem_singleton] at hx; subst hx
        exact agree_seeReset see_rebuildLocs s x hl) l (.head _)) same.agree)
      (agree_seeReset see_rebuildLocs t)
  have cfgs : ∀ v, cfgAt (seeReset t) v = cfgAt (seeReset s) v := fun v => cfgAt_of_agree ag v
  have mem : (seeReset t).mem = (seeReset s).mem := same.mem
  have memo : memOf (seeReset t) = memOf (seeReset s) := by unfold memOf; rw [mem]
  have ti : TakenInv (seeReset s) (seeReset t) := by
    refine ⟨same.tags, fun q hq => (hq (congrArg (fun m => m.get? q) same.mem)).elim, ?_, ?_⟩
    · intro _ _ _ _ _ _
      exact ⟨fun _ _ _ => by
        rw [memo], fun x => memo ▸ x, fun _ => by rw [memo], .inr (by rw [memo])⟩
    · intro p hp
      rw [mem]
      exact hp
  have hop : Step.Hop (seeReset s) (seeReset t) := ⟨ti, cfgs⟩
  have bytes : ∀ v, el0ReadByte? (seeReset t) v = el0ReadByte? (seeReset s) v := by
    intro v
    simp only [el0ReadByte?, cfgs, memo, mem]
  have fetches : ∀ v, el0FetchPA? (seeReset t) v = el0FetchPA? (seeReset s) v := by
    intro v
    simp only [el0FetchPA?, cfgs, memo]
  have rdy := profile.early.ready
  have pcs : (seeReset t).regs._PC = (seeReset s).regs._PC := same.pc
  have at' : (seeReset t).regs._PC = pc := pcs.trans h.ready.atPC
  have hc := cfgCarry_of_agree ag (cfgCarry_of_hyp B.H)
  have feat := featureAt_of_agree ag (rLocs_sub (.field .FeatureImpl) (by simp [rLocs, cfgLocs]))
  have hin : InScope (seeReset s) (seeReset s).regs._PC a c := by cases B.H.tr <;> assumption
  have cfg' : cfgAt (seeReset t) (seeReset t).regs._PC = some c := by
    rw [pcs]; exact (cfgs _).trans hin.cfg
  have small : Small t := by
    intro d hd
    have hd' : cfgAt (seeReset t) (seeReset t).regs._PC = some d := hd
    rw [cfg'] at hd'
    cases hd'
    exact h.small c hin.cfg
  obtain ⟨b0, b1, b2, b3, word, code⟩ := h.ready.code
  have code' : CodeAtPC (seeReset t) pc b0 b1 b2 b3 := by
    simpa only [CodeAtPC, bytes, fetches] using code
  have back : ∀ i < 4, IsaWitness.Release.Export.CodeFetchView.FetchBacked (seeReset t) (pc + BitVec.ofNat 64 i) :=
    fun i hi => Step.FetchBacked.hop hop (h.ready.backed i hi)
  obtain ⟨sc, emu⟩ := scope_agree ag B.hK
  have ce : CycleExecReady (seeReset t) :=
    ⟨⟨rdy.cfg.debugOff,
      ⟨rdy.el0, rdy.aarch64, rdy.noAArch32Above, rdy.securityEncoding, rdy.aa64el0,
       rdy.census.pmuCounters⟩, rdy.cfg.cycleReady, profile.early.noReset⟩, hc.nonSecure⟩
  have back0 := back 0 (by decide)
  simp only [BitVec.add_zero] at back0
  obtain ⟨acc, ha, scope⟩ := fetchScopeAt ce cfg' (by rw [at'] at cfg' ⊢; exact back0 c cfg')
  have st := static
  rw [← word] at st
  obtain ⟨cls, l, i, e', k', retry, _, _⟩ := st
  have N : NextWordFacts fullInventory (seeReset t) b0 b1 b2 b3 :=
    ⟨⟨c, acc, ha, scope, h.small c hin.cfg⟩, by rw [at']; exact h.ready.aligned,
      by rw [at']; exact code', cls, l, i, e', k', retry⟩
  have hS : Agree IsaWitness.Release.Export.CycleKeepsUser.keepLocs (seeReset s).regs (seeReset t).regs :=
    fun l hl => ag l (IsaWitness.Release.Export.S3RebuildCfg.keepLocs_sub l hl)
  have start := S3RebuildStart.start_of_entry (real := Rat) (s := t)
    ⟨rdy.aa64el0, rdy.noAArch32Above, rdy.implementationParameters,
      rdy.securityEncoding, rdy.census, hc.intCfg, hc.nonSecure, hc.gcsEnRes0,
      hc.ls64Dep, hc.noMteStoreOnly, hc.mte4PAuth2, ⟨hc.esm, hc.pien⟩⟩
    ⟨rdy.cfg.software, rdy.cfg.debugOff, rdy.cfg.catchQuiet,
      rdy.cfg.cycleReady, hc.syncCfg, profile.memory, hc.pmuUserOff,
      profile.early.noStep, profile.backing⟩
    ⟨rdy.el0, rdy.aarch64, rdy.seeClean, rdy.noTx, profile.early.noReset, profile.early.legal⟩
    sc emu (userP_det _ _ hS B.hP) N (fun h => B.H.ls64Out (by rw [feat]; exact h)) B.H.invCanon
  rw [word] at start
  exact ⟨⟨same.pc.trans h.ready.atPC, rdy.el0, ⟨same.idle, .inl profile.early.tge⟩,
    profile.replay.2.2.2.2.2, h.ready.aligned, ⟨b0, b1, b2, b3, word, code'⟩, back, start⟩,
    small, hop.rdd h.sep, bt, el0, profile, access⟩
end CertiFFI.Programs.Signer.Runtime.EntryCard.Interrupted.PageOne
