/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Runtime.EntryCard.Interrupted.Comparator.Later
public import CertiFFI.Programs.Signer.Function.Card.CTKernel.EntryCard

/-! The signing kernel's entry conditions hold again after the kernel's return. -/

open IsaWitness.Release.Export.OS.Standard (Soft)
open IsaWitness.Release.Export.S3RebuildCfg (cfgCarry_of_agree rLocs rLocs_sub)
open IsaWitness.Release.Export.SvebM1b (fetchScopeAt)
open IsaWitness.Release.Export.CycleKeepsUserOk (userP_det)
open IsaWitness.Release.Export.S3RebuildCfg (CfgCarry)
@[expose] public noncomputable section

open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.UserView
open IsaWitness.ModelIface.Model IsaWitness.Std.Release IsaWitness.Std.Translate
open CertiFFI.Card.Rules.Release.Export
open CertiFFI.Card.Rules.Release.Export.SvebM1b
open CertiFFI.Card.Rules.Release.Export.S3RebuildCfg
open CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary
open Sail ArmFull ArmFull.Functions
open IsaWitness.Forms.Impl
open OSWitness.Machine
set_option autoImplicit false
namespace CertiFFI.Programs.Signer.Runtime.EntryCard.Interrupted.CtSign
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.missingSysValid IsaWitness.Release.Export.SveV1Closed.step_StepFacts

open Forms.LogicalShift S3RebuildStart CycleKeepsUserOk

open CertiFFI.Card.Interrupt.Entry CertiFFI.Card.Interrupt.Entry.Interrupted
open CertiFFI.Programs.Signer.Runtime.EntryCard.Interrupted
open CertiFFI.Card.Interrupt.Entry.Interrupted.AfterReturn
open CertiFFI.Programs.Signer.Runtime.EntryCard
open CertiFFI.Card.Interrupt CertiFFI.Card.Walk
open OSWitness.Standard OSWitness.Linux OSWitness.Contract
open IsaWitness.Std.Cycle.InstrFrame S3RebuildMem IsaWitness.Release.Export.Assumptions
open IsaWitness.Release.Export IsaWitness.Std.Regime
open CertiFFI.Programs.Signer.Function.Card.CTKernel
open CertiFFI.Programs.Signer.Function.Card.EcdsaSign (Bytes)
open CertiFFI.Programs.Signer.Runtime.EntryCard.Interrupted.Comparator.Later (Rest)
open IsaWitness.Release.Export.OS.Standard (Soft)

variable {L : CtKernelLayout} {a : CtSignArgs} {img : CtKernelImage}
  {F₀ : ArmFull.Feature → Bool} {sk msg : Bytes 32} {nd : Option (Bytes 32)}
  {r : LaunchRecord} {k : LinuxK} {entry s t : State}

theorem user (h : Returned s t) (see : Sees s.regs t.regs) (x : CtSignEntryU L a img sk msg nd s) :
    CtSignEntryU L a img sk msg nd t := by
  have byte : ∀ v, el0ReadByte? t v = el0ReadByte? s v := by
    intro v; simp only [el0ReadByte?, h.cfg, h.memo, h.mem]
  have g : t.regs.gpr = s.regs.gpr := see.gpr
  refine ⟨see.pc.trans x.pc, by rw [g]; exact x.x0, by rw [g]; exact x.x1, by rw [g]; exact x.x2,
    by rw [g]; exact x.x3, by rw [g]; exact x.x4, see.sp.trans x.sp, by rw [g]; exact x.link,
    by rw [see.ps]; exact x.el, by rw [see.ps]; exact x.ssbs, x.hasNdata_iff, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; rw [byte]; exact x.skBytes i
  · intro i; rw [byte]; exact x.msgBytes i
  · intro n hn i; rw [byte]; exact x.ndBytes n hn i
  · intro i hi; rw [byte]; exact x.codeBytes i hi
  · intro i hi; rw [byte]; exact x.rodataBytes i hi

theorem resident (h : Returned s t) (x : CtSignResident L a s) : CtSignResident L a t := by
  have byte : ∀ v, el0ReadByte? t v = el0ReadByte? s v := by
    intro v; simp only [el0ReadByte?, h.cfg, h.memo, h.mem]
  have fe : ∀ v, el0FetchPA? t v = el0FetchPA? s v := by
    intro v; simp only [el0FetchPA?, h.cfg, h.memo]
  have wr : ∀ v, IsaWitness.Std.Leak.el0WritePA? t v = IsaWitness.Std.Leak.el0WritePA? s v := by
    intro v; simp only [IsaWitness.Std.Leak.el0WritePA?, el0Write?, h.cfg, h.memo]
  exact ⟨fun v hv => by rw [byte]; exact x.read v hv, fun v hv => by rw [fe]; exact x.fetch v hv,
    fun v hv => by rw [wr]; exact x.write v hv⟩

theorem system (h : Returned s t) (w : Rest s t) (see : Sees s.regs t.regs)
    (old : CtSignEntryMemOS L a F₀ s) (pc : s.regs._PC = L.textBase + BitVec.ofNat 64 L.envOff)
    (p : MachineProfile entry t) : CtSignEntryMemOS L a F₀ t := by
  have H : Returned (seeReset s) (seeReset t) := h.reset
  have ag := H.rebuild
  have cf := H.cfg
  have mm := H.mem
  have mo := H.memo
  have hS : Agree IsaWitness.Release.Export.CycleKeepsUser.keepLocs (seeReset s).regs (seeReset t).regs :=
    fun l hl => ag l (IsaWitness.Release.Export.S3RebuildCfg.keepLocs_sub l hl)
  have eF := featureAt_of_agree h.rebuild (rLocs_sub (.field .FeatureImpl) (by simp [rLocs, cfgLocs]))
  have eS := featureAt_of_agree hS (by decide)
  have wide : ∀ b, b ≠ .ELR_EL2 → b ≠ .SPSR_EL2 →
      (seeReset t).regs.bank_BitVec_64 b = (seeReset s).regs.bank_BitVec_64 b := w.wide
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
    wide .HCR_EL2 (by decide) (by decide)
  have scr : Register.SCR_EL3.get (seeReset t).regs = Register.SCR_EL3.get (seeReset s).regs :=
    wide .SCR_EL3 (by decide) (by decide)
  have walks : IsaWitness.Release.Export.Bridge.Cycle.FetchBackedScope (ctCodeScope L) (seeReset t) := by
    intro v hv d hd
    rw [cf] at hd
    rw [mo, mm]
    exact old.walks v hv d hd
  have ce : CycleExecReady (seeReset t) :=
    ⟨⟨rdy.cfg.debugOff,
      ⟨rdy.el0, rdy.aarch64, rdy.noAArch32Above, rdy.securityEncoding, rdy.aa64el0,
       rdy.census.pmuCounters⟩, rdy.cfg.cycleReady, p.early.noReset⟩, hc.nonSecure⟩
  have first : IsaWitness.Release.Export.CodeFetchView.FetchBacked (seeReset t) (seeReset t).regs._PC := by
    have e : (seeReset t).regs._PC = L.textBase + BitVec.ofNat 64 L.envOff := w.pc.trans pc
    rw [e]
    exact walks _ ⟨L.envOff, by have := L.env_in; omega, rfl⟩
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
  have os' : OsMaintainedPremises (seeReset t) :=
    ⟨rdy.cfg.software, rdy.cfg.debugOff, rdy.cfg.catchQuiet, rdy.cfg.cycleReady, hc.syncCfg,
      p.memory, hc.pmuUserOff, p.early.noStep, p.backing⟩
  refine ⟨old.disjoint, ?_, walks, fun v hv hr => leaf v (old.normalData v hv (by rw [← byte]; exact hr)),
    os', ⟨regime.trans old.host.1, by rw [hcr]; exact old.host.2.1, by rw [scr]; exact old.host.2.2⟩,
    ⟨rdy.aa64el0, rdy.noAArch32Above, rdy.implementationParameters, rdy.securityEncoding, rdy.census,
      hc.intCfg, hc.nonSecure, hc.gcsEnRes0, hc.ls64Dep, hc.noMteStoreOnly, hc.mte4PAuth2,
      ⟨hc.esm, hc.pien⟩⟩,
    ⟨IsaWitness.Release.Export.OS.Standard.Soft.ofMaintained os'.software, ?_⟩,
    ⟨rdy.el0, rdy.aarch64, rdy.seeClean, rdy.noTx, p.early.noReset, p.early.legal⟩,
    ⟨?_, ?_, (eS _).symm.trans sc, (eS _).symm.trans sd, ?_⟩, ?_, userP_det _ _ hS old.user,
    ⟨c, acc', fetch, scope, small⟩, ?_, ?_, ?_, ?_, H.next,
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
  · have f : featureAt (seeReset t).regs = featureAt (seeReset s).regs := funext fun x => (eS x).symm
    refine Eq.trans ?_ old.controls.id
    unfold OSWitness.Chip.idViewOf
    rw [wide .CTR_EL0 (by decide) (by decide), wide .DCZID_EL0 (by decide) (by decide),
      wide .CNTFRQ_EL0 (by decide) (by decide), f]
  · exact (Atom.holds_of_agree hS _ (l := .bBitVec_64 .MDSCR_EL1) rfl (by decide)).symm.trans sa
  · exact (Atom.holds_of_agree hS _ (l := .bBitVec_64 .PMUSERENR_EL0) rfl (by decide)).symm.trans sb
  · exact (Atom.holds_of_agree hS _ (l := .bBitVec_64 .MDSCR_EL1) rfl (by decide)).symm.trans se
  · show (seeReset t).regs.«__emulator_termination_opcode» = none
    rw [← IsaWitness.Release.Export.CycleKeepsUser.agree_emu hS (by decide)]; exact old.emu
  · have f : featureAt (seeReset t).regs = featureAt (seeReset s).regs := funext fun x => (eS x).symm
    refine Eq.trans ?_ old.hostVhe
    simp only [IsaWitness.Std.SimdAccess.hostAt, IsaWitness.Std.SimdAccess.el2At,
      IsaWitness.Std.SimdAccess.hostBits, IsaWitness.Std.SimdAccess.hasEL2,
      IsaWitness.Std.SimdAccess.hasEL3, IsaWitness.Std.SimdAccess.nonSecure,
      IsaWitness.Std.SimdAccess.secureEL2, IsaWitness.Std.SimdAccess.secureEL2Allowed, f, hcr, scr]
  · have e := wide .SCTLR_EL2 (by decide) (by decide)
    change _get_SCTLRType_E0E ((seeReset t).regs.bank_BitVec_64 .SCTLR_EL2) = 0#1
    rw [e]; exact old.e0eZero
  · rw [cf]; exact old.cfgUpper
  · have e : (seeReset t).regs.PSTATE = (seeReset s).regs.PSTATE := see.ps
    rw [e]; exact old.btype

/-- `CtSignX` holds again after the return. -/
theorem ready (h : Returned s t) (w : Rest s t) (see : Sees s.regs t.regs)
    (p : MachineProfile entry s) (x : CtSignX L a img F₀ sk msg nd r k s) (on : OnCore s)
    (access : EntryY.AccessOK (ctFullScope L a) k s) :
    CtSignX L a img F₀ sk msg nd r k t ∧ OnCore t ∧ EntryY.AccessOK (ctFullScope L a) k t := by
  have p' := h.profile p
  have v := x.env
  have side := h.side
  have m : userMem t = userMem s := congrArg UserSide.mem side
  exact ⟨⟨⟨h.el.trans v.level, ⟨w.idle, .inl p'.early.tge⟩, v.threads, v.signals, v.filter,
      v.mode, by rw [side]; exact v.quiet, v.isolated, v.registered,
      by rw [m]; exact v.flags, v.tagged⟩, user h see x.user, system h w see x.system x.user.pc p',
      resident h x.resident⟩,
    Comparator.Later.core h w on, h.access access⟩

end CertiFFI.Programs.Signer.Runtime.EntryCard.Interrupted.CtSign
