/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Runtime.EntryCard.Interrupted.Comparator.Later
public import CertiFFI.Programs.Signer.Function.Card.CTKernel.SharedFacts

/-! The start of the example: the signer's entry for either test key, with the kernel's return
instruction in memory. The four bytes lie outside everything that the signer reads or writes, so its
entry conditions hold as before. -/

open IsaWitness.Release.Export.OS.Standard (Soft)
open IsaWitness.Release.Export.S3RebuildCfg (rebuildLocs)
open IsaWitness.Release.Export.SvebM1b (fetchScopeAt)
open IsaWitness.Release.Export.Assumptions (ChipPremises)
open IsaWitness.Release.Export.CycleKeepsUserOk (userP)
open IsaWitness.Release.Export.S3RebuildStart (EntryRun)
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
open CertiFFI.Programs.Signer.Runtime.Seal.ProgramWitness
open CertiFFI.Programs.Signer.Runtime.SealWitness.Path
namespace CertiFFI.Programs.Signer.Runtime.EntryCard.Interrupted.CtSign
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.missingSysValid IsaWitness.Release.Export.SveV1Closed.step_StepFacts

open Forms.LogicalShift S3RebuildStart CycleKeepsUserOk

open CertiFFI.Card.Interrupt.Entry CertiFFI.Card.Interrupt.Entry.Interrupted
open CertiFFI.Card.Interrupt CertiFFI.Card.Walk
open OSWitness.Standard OSWitness.Linux OSWitness.Contract
open IsaWitness.Chip IsaWitness.ModelIface.Arch.Export.QuietPoll
open IsaWitness.Std.Cycle.InstrFrame S3RebuildMem IsaWitness.Release.Export.Assumptions
open IsaWitness.Release.Export IsaWitness.Std.Regime
open CertiFFI.Programs.Signer.Function.Card.CTKernel
open IsaWitness.Release.Export.OS.Standard (Soft)
open CertiFFI.Programs.Signer.Runtime.Seal CertiFFI.Programs.Signer.Runtime.Seal.ArchWitness
open CertiFFI.Programs.Signer.Runtime.Seal.Evidence.Join
open CertiFFI.Programs.Signer.Runtime.Seal.Evidence

/-- Platform facts over another memory with the same registers. -/
theorem facts {s t : State} (h : CertiFFI.Card.Entry.Facts s) (m : Interrupted.Same s t)
    (back : IsaWitness.Release.Export.CodeFetchView.FetchBacked s s.regs._PC) : CertiFFI.Card.Entry.Facts t := by
  have ag : Agree rebuildLocs s.regs t.regs := by
    rw [m.regs]; exact fun l _ => LocAlg.copy_self l _
  have be : IsaWitness.Std.LdstKit.BigEnd.bigEndPre s.regs :=
    ⟨h.run.el0, h.run.aarch64, h.chip.noAArch32Above, h.chip.aa64el0⟩
  have be' : IsaWitness.Std.LdstKit.BigEnd.bigEndPre t.regs := by rw [m.regs]; exact be
  have chip : ChipPremises t := by
    have c := h.chip
    exact ⟨(by have z := c.aa64el0; unfold CycleData.aa64el0 at z ⊢; rw [m.regs]; exact z),
      (by have z := c.noAArch32Above; unfold CycleData.noAArch32Above at z ⊢; rw [m.regs]; exact z),
      by rw [m.regs]; exact c.implementationParameters, by rw [m.regs]; exact c.securityEncoding,
      by rw [m.regs]; exact c.census, by rw [m.regs]; exact c.intCfg, by rw [m.regs]; exact c.nonSecure,
      by rw [m.regs]; exact c.gcsEnRes0,
      (by have z := c.ls64Dep; unfold CycleData.ls64Dep at z ⊢; rw [m.regs]; exact z),
      (by have z := c.noMteStoreOnly; unfold CycleData.noMteStoreOnly at z ⊢; rw [m.regs]; exact z),
      (by have z := c.mte4PAuth2; unfold CycleData.mte4PAuth2 at z ⊢; rw [m.regs]; exact z),
      by rw [m.regs]; exact c.el3SysTrapRes0⟩
  have run : EntryRun t := by
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h.run
    exact ⟨by rw [m.regs]; exact h1, by rw [m.regs]; exact h2, by rw [m.regs]; exact h3,
      by rw [m.regs]; exact h4, by unfold BttNotReset at *; rw [m.regs]; exact h5, by rw [m.regs]; exact h6⟩
  have soft : KernelMaintainedCfg t.regs := by rw [m.regs]; exact h.os.software
  have user : Debug.UserCtx t :=
    ⟨run.el0, run.aarch64, chip.noAArch32Above, chip.securityEncoding, chip.aa64el0, chip.census.pmuCounters⟩
  have off : Debug.Off t := by
    obtain ⟨wv, hw, hde, tda, st⟩ := h.os.debugOff.noHalt.edscr
    have ew := IsaWitness.Release.Export.CycleKeepsUser.answers_unique hw
      (IsaWitness.Std.Debug.edscr_answers s)
    have eB : Exception.edscrB t.regs = Exception.edscrB s.regs := by rw [m.regs]
    have e0 := IsaWitness.Release.Export.CycleKeepsUser.answers_unique h.os.debugOff.noHalt.edeccr
      (IsaWitness.Std.Debug.edeccr_answers s)
    have hecc := IsaWitness.Std.Debug.edeccr_answers t
    rw [m.regs, show BitVec.slice (Register.OSECCR_EL1.get s.regs) 0 32 = 0#32 from e0.symm] at hecc
    refine ⟨by rw [m.regs]; exact h.os.debugOff.mdscr, ⟨⟨Exception.edscrB t.regs,
      IsaWitness.Std.Debug.edscr_answers t, ?_, ?_, ?_⟩, hecc,
      by rw [m.regs]; exact h.os.debugOff.noHalt.edecr⟩,
      IsaWitness.ModelIface.Step.Export.UserDebugRegisters.speOff_of_regs user chip.nonSecure soft,
      by rw [m.regs]; exact h.os.debugOff.speIdle,
      IsaWitness.ModelIface.Step.Export.UserDebugRegisters.brbeOff_of_regs user chip.nonSecure soft⟩
    · rw [eB, ← ew]; exact hde
    · rw [eB, ← ew]; exact tda
    · rw [eB, ← ew]; exact st
  have data : DataMemoryBacked t := m.data be h.os.dataBacked
  have os : OsMaintainedPremises t :=
    ⟨soft, off, (by have z := h.os.catchQuiet; unfold Exception.CatchQuiet at z ⊢; rw [m.regs]; exact z),
      ⟨by rw [m.regs]; exact h.os.cycleReady.emulatorOff, by rw [m.regs]; exact h.os.cycleReady.edesrZero⟩,
      by rw [m.regs]; exact h.os.syncCfg,
      ⟨by rw [m.regs]; exact h.os.memCfg.lse2, by rw [m.regs]; exact h.os.memCfg.noMTE2,
        IsaWitness.Release.Export.S3RebuildCfg.noAlignCheck_of_agree ag be.1 be.2.2.1 ⟨0, h.os.dataBacked.cfg 0⟩
          h.os.memCfg.noAlignCheck⟩,
      (by have z := h.os.pmuUserOff; unfold PerfUserAccessOff at z ⊢; rw [m.regs]; exact z),
      by rw [m.regs]; exact h.os.noStep, data⟩
  obtain ⟨c,acc,_,sc0,small⟩ := h.cfg0
  have cfgT : cfgAt t t.regs._PC = some c := by rw [m.cfg, m.regs]; exact sc0.cfg
  obtain ⟨regime,_,_⟩ := IsaWitness.Release.Export.CardJoinKit.host_of_rebuildAgree sc0.cfg ag
  have ce : CycleExecReady t :=
    ⟨⟨off, user, os.cycleReady, run.hnoReset⟩, chip.nonSecure⟩
  have first : IsaWitness.Release.Export.CodeFetchView.FetchBacked t t.regs._PC := by rw [m.regs]; exact m.fetchBacked back
  obtain ⟨acc',fetch,scope⟩ := fetchScopeAt ce cfgT (first c cfgT)
  exact ⟨⟨regime.trans h.host.1, by rw [m.regs]; exact h.host.2.1, by rw [m.regs]; exact h.host.2.2⟩,
    chip, os, run, by unfold IsaWitness.Std.Cycle.Proof.CfgScope; rw [m.regs]; exact h.cfgScope,
    by unfold ModelEmulatorOff; rw [m.regs]; exact h.emu,
    by unfold userP; rw [m.regs]; exact h.user, ⟨c, acc', fetch, scope, small⟩⟩

variable (i : Fin 2)

/-- The signer's entry for key `i`, with the kernel's return instruction in memory. -/
def start : State := { Shared.state i with mem := patch (Shared.state i).mem }
theorem start_mem : (start i).mem = patch (Shared.state i).mem := rfl
theorem start_regs : (start i).regs = (Shared.state i).regs := rfl
theorem start_reset : seeReset (start i) = start i := by
  have h : (start i).regs.bank_Int .SEE = -1 := rfl
  have e : Register.SEE.set (-1) (start i).regs = (start i).regs := by
    simp only [Register.SEE, Regs.ref_Int_set]
    rw [← h, LocAlg.regmap_set_self]
  unfold seeReset
  rw [e]

theorem quiet0 (v : VA) (c : Cfg) (p : Nat) (u : Option LeafUpdate) (a : Access)
    (hc : cfgAt cs v = some c)
    (o : okResult (translate c (memOf cs) a v) = some (p,u)) : u = none := by
  have here : Present v := by
    apply Classical.byContradiction
    intro no
    have bad := fault (bt := .ctKernel) hc no a
    unfold okResult at o
    unfold okAttrs UserTranslation.okAttrs at bad
    split at o
    · rename_i e; rw [e] at bad; cases bad
    · cases o
  obtain ⟨d, hd, low, tb⟩ := lowConfig (bt := .ctKernel) here.1
  have e := Option.some.inj (hc.symm.trans hd)
  subst e
  obtain ⟨⟨w,x⟩, pc⟩ := Option.isSome_iff_exists.mp here.2
  rw [result (bt := .ctKernel) low tb here.1 pc a] at o
  split at o
  · exact (congrArg Prod.snd (Option.some.inj o)).symm
  · cases o

theorem views0 {v : VA} {p : Nat} (tr : EntryY.translated cs v p) :
    el0ReadPA? cs v = some p := by
  have acc : EntryY.AccessOK (fun _ => True) kernel cs :=
    accessOfResetWalk (bt := .ctKernel) (.refl _)
  obtain ⟨_, _, m, mm, rfl, _⟩ := acc.ram v p trivial tr
  obtain ⟨pa, _, pc, _⟩ := mapping (bt := .ctKernel) mm
  rw [pa]
  exact (views (bt := .ctKernel) (present mm).1 pc).1

theorem same : Interrupted.Same (Shared.state i) (start i) := by
  refine ⟨rfl, ?_, fun p h => patch_present _ p h, ?_, ?_⟩
  · intro v c a hc
    apply IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.PropsWalk.Facts.readSetLocal
      (hMF := inferInstance)
    intro d read j hj
    rw [Shared.cfg i] at hc
    rw [Shared.translation i hc] at read
    have bound := reads (bt := .ctKernel) hc a d read
    have byte : (start i).mem.get? (d + j) = (Shared.state i).mem.get? (d + j) :=
      patch_other _ _ (.inr (by unfold root at bound; omega))
    simp only [Std.ExtHashMap.get?_eq_getElem?] at byte
    simp only [memOf, Std.ExtHashMap.getD_eq_getD_getElem?, byte]
  · intro v c p u hc o
    rw [Shared.cfg i] at hc
    rw [Shared.translation i hc] at o
    exact quiet0 v c p u _ hc o
  · intro v p tr
    rw [Shared.readPA]
    apply views0
    unfold EntryY.translated at tr ⊢
    have w : Leak.el0WritePA? (Shared.state i) v = Leak.el0WritePA? cs v := by
      unfold Leak.el0WritePA?; rw [Shared.write]
    rw [Shared.readPA, Shared.fetchPA, w] at tr
    exact tr

/-- The four bytes are not at this address. -/
def off (v : VA) : Prop := mapped v ∧ (v.toNat < 0x510800 ∨ 0x510804 ≤ v.toNat)

theorem kept {v : VA} (h : off v) : el0ReadByte? (start i) v = el0ReadByte? (Shared.state i) v := by
  obtain ⟨m, o⟩ := h
  have rd := (Shared.accessOK i (scope := fun _ => True))
  obtain ⟨⟨w,x⟩,p⟩ := Option.isSome_iff_exists.mp m
  have l := mapped_low m
  have eq : untag v = v.toNat := Nat.mod_eq_of_lt (by omega)
  have hv : untag v < 2^31 := by omega
  have ep : vpn v * 4096 = page v := by rw [vpn,eq]; rfl
  have r := (views (bt := .ctKernel) hv (ep.symm ▸ p : pageClass (vpn v * 4096) = some (w,x))).1
  rw [physAt,eq] at r
  have r' : el0ReadPA? (Shared.state i) v = some (0x400000000 + v.toNat) := (Shared.readPA i v).trans r
  have io := (rd.ram v _ trivial (.inl r')).1.2
  obtain ⟨new, was⟩ := (same i).byte r' io
  rw [new, was]
  exact patch_other _ _ (by omega)

/-- The four bytes lie outside code, tables, stack and buffers. -/
theorem outside {v : VA}
    (h : ctCodeScope Shared.layout v ∨ ctDataScope Shared.layout Shared.args v) : off v := by
  have code : 0x510804 ≤ Shared.layout.textBase.toNat ∨
      Shared.layout.textBase.toNat + Shared.layout.textLen ≤ 0x510800 := by
    decide +kernel
  have cb : Shared.layout.textBase.toNat + Shared.layout.textLen < 2^64 := by decide +kernel
  have ro : 0x510804 ≤ Shared.layout.rodataBase.toNat ∨
      Shared.layout.rodataBase.toNat + Shared.layout.rodataLen ≤ 0x510800 := by
    decide +kernel
  have rb : Shared.layout.rodataBase.toNat + Shared.layout.rodataLen < 2^64 := by decide +kernel
  have go : ∀ (b : VA) (n : Nat), b.toNat + n < 2^64 → (0x510804 ≤ b.toNat ∨ b.toNat + n ≤ 0x510800) →
      ∀ v, inRange b n v → v.toNat < 0x510800 ∨ 0x510804 ≤ v.toNat := by
    rintro b n fit o v ⟨j, hj, rfl⟩
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  have sk : (Shared.args.sk).toNat = 0x20010000 := by decide +kernel
  have mg : (Shared.args.msg).toNat = 0x20020000 := by decide +kernel
  have sg : (Shared.args.sig65).toNat = 0x20000000 := by decide +kernel
  have st : (Shared.args.sp0 - 4128#64).toNat = 0x7000dfe0 := by decide +kernel
  refine ⟨h.elim (fun c => mapped_of_page (witness_code_mapped c)) witness_data_mapped, ?_⟩
  rcases h with h | h | h | h | h
  · exact go _ _ cb code v h
  · exact go _ _ rb ro v h
  · exact go _ _ (by rw [st]; decide) (by rw [st]; decide) v h
  · rcases h with h | h | h
    · exact go _ _ (by rw [sk]; decide) (by rw [sk]; decide) v h
    · exact go _ _ (by rw [mg]; decide) (by rw [mg]; decide) v h
    · exact (h.1 rfl).elim
  · exact go _ _ (by rw [sg]; decide) (by rw [sg]; decide) v h

theorem zeros (o n : Nat) (h : ∀ j : Fin n,
      let v := ProcessChecks.base + BitVec.ofNat 64 o + BitVec.ofNat 64 j.val
      mapped v ∧ virtualByte v = 0 ∧ ¬ Shared.descriptor.key.contains (Shared.pa v) ∧
        ¬ Shared.msgBuffer.contains (Shared.pa v) ∧ (v.toNat < 0x510800 ∨ 0x510804 ≤ v.toNat)) :
    ∀ j < n, userMem (start i) (ProcessChecks.base + BitVec.ofNat 64 o + BitVec.ofNat 64 j) = some 0 := by
  intro j hj
  obtain ⟨hm,hb,hk,hd,far⟩ := h ⟨j,hj⟩
  refine (kept i ⟨hm, far⟩).trans ?_
  refine (Shared.readOutside i hm hk hd).trans ?_
  rw [(readbackOf (bt := .ctKernel) _ hm).1]
  exact congrArg some hb

theorem critical : ∀ j < 8, userMem (start i) (ProcessChecks.base + 8 + BitVec.ofNat 64 j) = some 0 :=
  zeros i 8 8 (by unfold mapped Card.Entry.Buffer.contains; decide +kernel)

theorem env : Environment record (ctFullScope Shared.layout Shared.args) kernel (start i) := by
  have e := Shared.env i
  have q := e.quiet
  have z := quietAt (critical i)
  exact ⟨e.level,e.pending,e.threads,e.signals,e.filter,e.mode,
    ⟨q.handled,q.single,fun a ha => ⟨(z.rseq a ha).1,(q.rseq a ha).2⟩,q.low,q.lazy⟩,
    e.isolated,e.registered,
    ProcessChecks.zeroRead _ _ _ (zeros i 16 4 (by unfold mapped Card.Entry.Buffer.contains; decide +kernel)),
    e.tagged⟩

theorem userStart : CtSignEntryU Shared.layout Shared.args Shared.image (Shared.key i) Shared.msg none
    (start i) := by
  have x := Shared.user i
  refine ⟨x.pc,x.x0,x.x1,x.x2,x.x3,x.x4,x.sp,x.link,x.el,x.ssbs,x.hasNdata_iff,?_,?_,?_,?_,?_⟩
  · intro j; rw [kept i (outside (.inr (.inr (.inr (.inl (.inl ⟨j.val,j.isLt,rfl⟩))))))]; exact x.skBytes j
  · intro j; rw [kept i (outside (.inr (.inr (.inr (.inl (.inr (.inl ⟨j.val,j.isLt,rfl⟩)))))))]
    exact x.msgBytes j
  · intro n hn; cases hn
  · intro j hj; rw [kept i (outside (.inl ⟨j,hj,rfl⟩))]; exact x.codeBytes j hj
  · intro j hj; rw [kept i (outside (.inr (.inl ⟨j,hj,rfl⟩)))]; exact x.rodataBytes j hj

theorem residentStart : CtSignResident Shared.layout Shared.args (start i) := by
  have x := Shared.resident i
  exact ⟨fun v hv => by rw [kept i (outside hv)]; exact x.read v hv,
    fun v hv => by rw [(same i).fetchPA]; exact x.fetch v hv,
    fun v hv => by rw [(same i).writePA]; exact x.write v hv⟩

theorem platformStart : CertiFFI.Card.Entry.Facts (start i) := by
  have p := Shared.platform i
  rw [Shared.reset] at p
  have b := Shared.walks i _ ⟨Shared.layout.envOff,by have := Shared.layout.env_in; omega,rfl⟩
  rw [Shared.reset] at b
  exact facts p (same i) b

theorem systemStart : CtSignEntryMemOS Shared.layout Shared.args Shared.F (start i) := by
  have h := Shared.system i
  have p := platformStart i
  have n := h.normalData
  have w := h.walks
  have rd := h.rdd
  rw [Shared.reset] at n w rd
  refine ⟨h.disjoint, ?_, ?_, ?_, ?_, ?_, ?_,
    ⟨?_,?_⟩,?_,?_,?_,?_,?_,
    ?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals try rw [start_reset]
  · exact (same i).sep rd
  · exact fun v hv => (same i).fetchBacked (w v hv)
  · intro v hv hr c hc l a x y eq
    rw [kept i (outside (.inr hv))] at hr
    rw [(same i).cfg] at hc
    rw [(same i).tr v c _ hc] at eq
    exact n v hv hr c hc l a x y eq
  · exact p.os
  · exact p.host
  · exact p.chip
  · exact IsaWitness.Release.Export.OS.Standard.Soft.ofMaintained p.os.software
  · have e := h.controls.id
    rw [Shared.reset] at e
    refine Eq.trans ?_ e
    unfold OSWitness.Chip.idViewOf
    rw [start_regs]
  · exact p.run
  · exact p.cfgScope
  · exact p.emu
  · exact p.user
  · exact p.cfg0
  · have e := h.hostVhe; rw [Shared.reset] at e; rw [start_regs]; exact e
  · have e := h.e0eZero; rw [Shared.reset] at e; rw [start_regs]; exact e
  · rw [(same i).cfg]; have := h.cfgUpper; rw [Shared.reset] at this; exact this
  · have e := h.btype; rw [Shared.reset] at e; rw [start_regs]; exact e
  · have e := h.btypeNext; rw [Shared.reset] at e; rw [start_regs]; exact e
  · rw [start_regs]; exact h.feat
  · rw [start_regs]; exact h.featOff
  · rw [start_regs]; exact h.tlb
  · rw [start_regs]; exact h.a64

/-- `CtSignX` holds at the entry with the return instruction in memory. -/
theorem x : CtSignX Shared.layout Shared.args Shared.image Shared.F (Shared.key i) Shared.msg none
    record kernel (start i) := ⟨env i, userStart i, systemStart i, residentStart i⟩
theorem on : OnCore (start i) := by
  have c := Shared.core i
  unfold OnCore at c ⊢
  rw [start_regs]; exact c
theorem access : EntryY.AccessOK (ctFullScope Shared.layout Shared.args) kernel (start i) :=
  (same i).access (Shared.acc i)

theorem profile : MemModel.Bridge.EL0.EL0 (start i) ∧ MachineProfile (start i) (start i) := by
  have h := systemStart i
  have bti : featureAt (start i).regs .FEAT_BTI = true := (on i).facts.get (by simp [claimRows])
  exact MachineProfile.ofEntry (s := start i) h.chip h.os h.run h.host.1 h.host.2.1 h.host.2.2
    h.feat.1 h.feat.2 bti h.btypeNext

end CertiFFI.Programs.Signer.Runtime.EntryCard.Interrupted.CtSign
