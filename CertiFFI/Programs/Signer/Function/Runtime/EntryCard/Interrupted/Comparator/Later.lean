/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Runtime.EntryCard.Interrupted.Comparator.Start
public import CertiFFI.Card.Interrupt.Entry.Interrupted.ReturnList
public import CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Step.FrameQuiet

/-! The state after a return is a start state again. -/

open IsaWitness.Release.Export.S3RebuildCfg (cfgCarry_of_agree rLocs rLocs_sub)
open IsaWitness.Release.Export.SvebM1b (fetchScopeAt)
open IsaWitness.Release.Export.CycleKeepsUserOk (userP_det)
open IsaWitness.Release.Export.S3RebuildCfg (CfgCarry)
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
namespace CertiFFI.Programs.Signer.Runtime.EntryCard.Interrupted.Comparator.Later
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

open CertiFFI.Card.Interrupt.Entry CertiFFI.Card.Interrupt.Entry.Interrupted
open CertiFFI.Programs.Signer.Runtime.EntryCard.Interrupted CertiFFI.Card.Interrupt.Entry.Interrupted.AfterReturn CertiFFI.Programs.Signer.Runtime.EntryCard
open CertiFFI.Programs.Signer.Runtime (LaunchRecord SignerFootprint)
open CertiFFI.Programs.Signer.Function.Card.LessThanBit (CardEntryU CardEntryS)
open CertiFFI.Card.Interrupt CertiFFI.Card.Walk
open OSWitness.Standard OSWitness.Linux OSWitness.Contract
open IsaWitness.Chip IsaWitness.ModelIface.Arch.Export.QuietPoll
open IsaWitness.Std.Cycle.InstrFrame S3RebuildMem IsaWitness.Release.Export.Assumptions IsaWitness.Release.Export IsaWitness.Std.Regime
open IsaWitness.Std (State)
set_option maxRecDepth 40000
set_option maxHeartbeats 2500000
variable {r : LaunchRecord} {e : LArgs} {k : LinuxK} {entry s t : State}

/-- What the return leaves of the registers that only the entry conditions read. -/
structure Rest (s t : State) : Prop where
  pc : t.regs._PC = s.regs._PC
  idle : Register.__GIC_Pending.get t.regs = none
  tlb : Register.__tlb_enabled.get t.regs = false
  a64 : t.regs.«__ThisInstrEnc» = .__A64
  wide : ∀ b, b ≠ .ELR_EL2 → b ≠ .SPSR_EL2 → t.regs.bank_BitVec_64 b = s.regs.bank_BitVec_64 b

theorem core (h : Returned s t) (w : Rest s t) (c : OnCore s) : OnCore t := by
  obtain ⟨i,a,b,f⟩ := c
  have eF := featureAt_of_agree h.rebuild (rLocs_sub (.field .FeatureImpl) (by simp [rLocs, cfgLocs]))
  refine ⟨i,fun x hx => ?_,fun x hx => ?_,fun x v hx => (eF x).symm.trans (f x v hx)⟩
  · have := w.wide .MIDR_EL1 (by decide) (by decide)
    change x.holds (t.regs.bank_BitVec_64 .MIDR_EL1)
    rw [this]; exact a x hx
  · have := w.wide .REVIDR_EL1 (by decide) (by decide)
    change x.holds (t.regs.bank_BitVec_64 .REVIDR_EL1)
    rw [this]; exact b x hx

theorem sys {base pa pb : BitVec 64} (h : Returned s t) (w : Rest s t) (old : CardEntryS base pa pb s)
    (at_ : s.regs._PC = base) (p : MachineProfile entry t) : CardEntryS base pa pb t := by
  have H : Returned (seeReset s) (seeReset t) := h.reset
  have ag := H.rebuild
  have cf := H.cfg
  have mm := H.mem
  have mo := H.memo
  have hS : Agree IsaWitness.Release.Export.CycleKeepsUser.keepLocs (seeReset s).regs (seeReset t).regs :=
    fun l hl => ag l (IsaWitness.Release.Export.S3RebuildCfg.keepLocs_sub l hl)
  have eF := featureAt_of_agree h.rebuild (rLocs_sub (.field .FeatureImpl) (by simp [rLocs, cfgLocs]))
  have eS := featureAt_of_agree hS (by decide)
  have rdy := p.early.ready
  have o := old.os
  have q := old.chip
  have hc := cfgCarry_of_agree ag (⟨o.syncCfg,q.intCfg,q.nonSecure,q.gcsEnRes0,q.ls64Dep,
    q.noMteStoreOnly,q.mte4PAuth2,q.el3SysTrapRes0.2,q.el3SysTrapRes0.1,
    o.pmuUserOff,o.memCfg.lse2,o.memCfg.noMTE2⟩ : CfgCarry (seeReset s))
  obtain ⟨c,acc,_,sc0,small⟩ := old.cfg0
  have pcs : (seeReset t).regs._PC = (seeReset s).regs._PC := w.pc
  have cfgT : cfgAt (seeReset t) (seeReset t).regs._PC = some c := by rw [cf, pcs]; exact sc0.cfg
  obtain ⟨regime,_,_⟩ := IsaWitness.Release.Export.CardJoinKit.host_of_rebuildAgree sc0.cfg ag
  have hcr : Register.HCR_EL2.get (seeReset t).regs = Register.HCR_EL2.get (seeReset s).regs :=
    w.wide .HCR_EL2 (by decide) (by decide)
  have scr : Register.SCR_EL3.get (seeReset t).regs = Register.SCR_EL3.get (seeReset s).regs :=
    w.wide .SCR_EL3 (by decide) (by decide)
  have backs : ∀ v, IsaWitness.Release.Export.CodeFetchView.FetchBacked (seeReset s) v → IsaWitness.Release.Export.CodeFetchView.FetchBacked (seeReset t) v := by
    intro v b d hd
    rw [cf] at hd
    rw [mo, mm]
    exact b d hd
  have walks : ∀ j < 35, IsaWitness.Release.Export.CodeFetchView.FetchBacked (seeReset t) (base + BitVec.ofNat 64 (4 * j)) :=
    fun j hj => backs _ (old.walks j hj)
  have ce : CycleExecReady (seeReset t) :=
    ⟨⟨rdy.cfg.debugOff,
      ⟨rdy.el0, rdy.aarch64, rdy.noAArch32Above, rdy.securityEncoding, rdy.aa64el0,
       rdy.census.pmuCounters⟩, rdy.cfg.cycleReady, p.early.noReset⟩, hc.nonSecure⟩
  have first : IsaWitness.Release.Export.CodeFetchView.FetchBacked (seeReset t) (seeReset t).regs._PC := by
    have b := walks 0 (by decide)
    have z : base + BitVec.ofNat 64 (4 * 0) = (seeReset t).regs._PC := by
      rw [pcs]; exact (by simp : base + BitVec.ofNat 64 (4 * 0) = base).trans at_.symm
    rw [z] at b; exact b
  obtain ⟨acc',fetch,scope⟩ := fetchScopeAt ce cfgT (first c cfgT)
  have leaf : ∀ v, IsaWitness.Release.Export.ReadReadyView.NormalLeaf (seeReset s) v →
      IsaWitness.Release.Export.ReadReadyView.NormalLeaf (seeReset t) v := by
    intro v n d hd l a x y eq
    rw [cf] at hd
    rw [mo] at eq
    exact n d hd l a x y eq
  have byte : ∀ v, el0ReadByte? (seeReset t) v = el0ReadByte? (seeReset s) v := by
    intro v; simp only [el0ReadByte?, cf, mo, mm]
  obtain ⟨sa, sb, sc, sd, se⟩ := old.cfgScope
  refine ⟨?_, fun i hi x => leaf _ (old.leafA i hi (by rw [← byte]; exact x)),
    fun i hi x => leaf _ (old.leafB i hi (by rw [← byte]; exact x)), walks,
    ⟨regime.trans old.host.1, by rw [hcr]; exact old.host.2.1, by rw [scr]; exact old.host.2.2⟩,
    ⟨rdy.aa64el0, rdy.noAArch32Above, rdy.implementationParameters, rdy.securityEncoding, rdy.census,
      hc.intCfg, hc.nonSecure, hc.gcsEnRes0, hc.ls64Dep, hc.noMteStoreOnly, hc.mte4PAuth2,
      ⟨hc.esm, hc.pien⟩⟩,
    ⟨rdy.cfg.software, rdy.cfg.debugOff, rdy.cfg.catchQuiet, rdy.cfg.cycleReady, hc.syncCfg,
      p.memory, hc.pmuUserOff, p.early.noStep, p.backing⟩,
    ⟨rdy.el0, rdy.aarch64, rdy.seeClean, rdy.noTx, p.early.noReset, p.early.legal⟩,
    ⟨?_, ?_, (eS _).symm.trans sc, (eS _).symm.trans sd, ?_⟩, ?_, userP_det _ _ hS old.user,
    ⟨c, acc', fetch, scope, small⟩, H.next,
    ⟨(eF _).symm.trans old.feat.1, (eF _).symm.trans old.feat.2⟩,
    ⟨(eF _).symm.trans old.featOff.1, (eF _).symm.trans old.featOff.2.1,
      (eF _).symm.trans old.featOff.2.2⟩, w.tlb, by rw [w.a64]; exact fun x => __InstrEnc.noConfusion x⟩
  · intro x y d pa hd hx
    rw [cf] at hd
    have rx : el0ReadPA? (seeReset t) x = el0ReadPA? (seeReset s) x := by
      unfold el0ReadPA?; rw [cf, mo]
    rw [rx] at hx
    rw [mo]
    exact old.rdd x y d pa hd hx
  · exact (Atom.holds_of_agree hS _ (l := .bBitVec_64 .MDSCR_EL1) rfl (by decide)).symm.trans sa
  · exact (Atom.holds_of_agree hS _ (l := .bBitVec_64 .PMUSERENR_EL0) rfl (by decide)).symm.trans sb
  · exact (Atom.holds_of_agree hS _ (l := .bBitVec_64 .MDSCR_EL1) rfl (by decide)).symm.trans se
  · show (seeReset t).regs.«__emulator_termination_opcode» = none
    rw [← IsaWitness.Release.Export.CycleKeepsUser.agree_emu hS (by decide)]; exact old.emu

/-- The comparator's entry conditions hold again after the return. -/
theorem ready (h : Returned s t) (w : Rest s t) (p : MachineProfile entry s) (x : XL r e k s)
    (on : OnCore s) (access : InitialAccess r k s) :
    XL r e k t ∧ OnCore t ∧ InitialAccess r k t := by
  have p' := h.profile p
  have v := x.env
  have side := h.side
  have at_ : s.regs._PC = r.base + CertiFFI.Programs.Signer.Runtime.ltbOff :=
    (IsaWitness.Release.Export.SvebAbiView.abiView_pc s v.level).symm.trans x.entry.pc
  have ent := x.entry
  rw [← side] at ent
  have m : userMem t = userMem s := congrArg UserSide.mem side
  refine ⟨⟨⟨h.el.trans v.level, ⟨w.idle, .inl p'.early.tge⟩, v.threads, v.signals, v.filter,
      v.mode, by rw [side]; exact v.quiet, v.isolated, v.registered,
      by rw [m]; exact v.flags, v.tagged⟩, x.footprint, x.left, x.right, x.link,
      by rw [side]; exact x.stack, ent, sys h w x.system at_ p',
      CertiFFI.Programs.Signer.Function.Card.LessThanBit.EntryTransfer.resident_of_entry ent⟩,
    core h w on, h.access access⟩

end CertiFFI.Programs.Signer.Runtime.EntryCard.Interrupted.Comparator.Later
