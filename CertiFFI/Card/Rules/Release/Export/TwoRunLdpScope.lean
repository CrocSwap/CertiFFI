/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Arch.Export.InstructionFacts.Translate.Internal.PropsAddr
public import IsaWitness.ModelIface.Step.Export.InstructionFacts.Frame.Internal.BookScope
public import IsaWitness.Release.Export.TwoRunLdpDischarged
public import CertiFFI.Card.Rules.Release.Export.ReadReadyView
public import IsaWitness.Release.Export.InstructionFacts.TwoRun.CycleFetchPair
public import IsaWitness.Release.Export.InstructionFacts.TwoRun.LdpScope
public import IsaWitness.Release.Export.TwoRunPairHalves
public import CertiFFI.Card.Rules.Release.Export.S3Rebuild
public import IsaWitness.ModelIface.Step.Export.HalfA6
public import IsaWitness.ModelIface.Arch.Export.S3Straddle
/-!
# CertiFFI.Card.Rules.Release.Export.TwoRunLdpScope

`ldpScope_of_ready` (D2122, CT0 thin interface X4): at a state with fetch readiness on `pubMem`, the
S3 hypothesis bundle and a non-T16 encoding, every 8-aligned `va` with `va + 16 ≤ 2^55` has the LDP
scope `LdpScope pubMem va`. Generic in `pubMem`, the state and `va`.

`LdpScope` claims backing for the `.ok` translation alternatives only: `DataMemoryBacked` (from the
bundle) backs a data translation's whole 4 KiB page, and the page offset is kept, so a quantity
inside one page is backed byte by byte. At an unmapped `va` the backing clause is vacuous.
-/

open IsaWitness.Release.Export.ReadReadyView (AccScope MachineScope inScope_of_view)
@[expose] public section
namespace CertiFFI.Card.Rules.Release.Export.TwoRunLdpScope
open CertiFFI.Card.Rules.Release.Export
open CertiFFI.Card.Rules.Std.Cycle
open Sail ArmFull IsaWitness.Std IsaWitness.Std.Translate IsaWitness.ModelIface.Model
open IsaWitness.Std.Mem.Store IsaWitness.Std.Cycle IsaWitness.Release.TwoRun
open IsaWitness.Release.Export.ReadReadyView (MachineScope AccScope inScope_of_view)
set_option autoImplicit false

variable [IsaWitness.ModelIface.ModelFacts.ForArch]

omit [IsaWitness.ModelIface.ModelFacts.ForArch] in
/-- A leaf update only inserts bytes. -/
private theorem applyUpdate_isSome' (ee : Bool) (m : Std.ExtHashMap Nat (BitVec 8))
    (u : Option LeafUpdate) (a : Nat) (h : (m.get? a).isSome) :
    ((applyUpdate ee m u).get? a).isSome := by
  cases u with
  | none => exact h
  | some upd =>
    unfold applyUpdate
    have hfold : ∀ (is : List Nat) (m0 : Std.ExtHashMap Nat (BitVec 8)),
        (m0.get? a).isSome →
          ((is.foldl (fun m i =>
            let sh := 8 * if ee = true then 7 - i else i
            m.insert (upd.addr + i) (BitVec.ofNat 8 (upd.new.toNat >>> sh))) m0).get? a).isSome :=
              by
      intro is
      induction is with
      | nil => intro m0 hm0; exact hm0
      | cons i is ih =>
        intro m0 hm0
        refine ih _ ?_
        rw [Std.ExtHashMap.get?_eq_getElem?, Std.ExtHashMap.getElem?_insert]
        split
        · rfl
        · rwa [← Std.ExtHashMap.get?_eq_getElem?]
    exact hfold _ _ h

/-- **A quantity inside one page is backed**: every normal outcome of a data translation of `va`
puts `[pa, pa + n)` in backed RAM below `2 ^ 56`, before and after the walk's leaf update. -/
theorem quantity_backed {s : State} {va : BitVec 64} {n : Nat} {c : Cfg} {acc : Access}
    (hb : DataMemoryBacked s) (hc : cfgAt s va = some c) (hf : acc.fetch = false)
    (hoff : va.toNat % 4096 + n ≤ 4096) :
    ∀ alt ∈ (translate c (memOf s) acc va).alts, ∀ pa a g p, alt.outcome = .ok pa a g p →
      (∀ i < n, isMMIO (pa + i) = false) ∧ pa + n ≤ 2 ^ 56 ∧
      (∀ i < n, ((applyUpdate c.ee s.mem alt.update).get? (pa + i)).isSome) := by
  intro alt halt pa a g p hout
  obtain ⟨hpb, hback⟩ := hb.pageBacked va c hc acc hf alt halt pa a g p hout
  have hk := offsetKept c (memOf s) acc va alt pa a g p halt hout
  have hd : 4096 ∣ 2 ^ granuleBits c.tgx :=
    (Nat.pow_dvd_pow 2 (granuleBits_ge c.tgx) : 2 ^ 12 ∣ _)
  have h4 : pa % 4096 = va.toNat % 4096 := by
    rw [← Nat.mod_mod_of_dvd pa hd, hk, Nat.mod_mod_of_dvd _ hd]
  have hpi : ∀ i < n, pageBase pa + (pa % 4096 + i) = pa + i := by
    intro i _; unfold pageBase; omega
  refine ⟨fun i hi => ?_, ?_, fun i hi => ?_⟩
  · have := (hback (pa % 4096 + i) (by omega)).2; rwa [hpi i hi] at this
  · unfold pageBase at hpb; omega
  · have := (hback (pa % 4096 + i) (by omega)).1
    rw [hpi i hi] at this
    exact applyUpdate_isSome' _ _ _ _ this

/-- **One aligned quantity at `va`** for the EL0 GPR load of any descriptor and any `AccRegsOk`
registers: in scope, and backed through every normal outcome. -/
private theorem quantity_scope {s : State} {va : BitVec 64} {n : Nat} {tag : Bool}
    (hb : DataMemoryBacked s)
    (hms : ∀ (D : AccessDescriptor) (r : Regs), AccRegsOk r →
      MachineScope s (Mem.accGPR0 .MemOp_LOAD false false tag D r))
    (hoff : va.toNat % 4096 + n ≤ 4096) (hn : va.toNat + n ≤ 2 ^ 55) (hpos : 0 < n)
    (D : AccessDescriptor) (r : Regs) (hr : AccRegsOk r) :
    let acc := Mem.accGPR0 .MemOp_LOAD false false tag D r
    ∃ c, InScope s va acc c ∧
      ∀ alt ∈ (translate c (memOf s) (accessOf acc true) va).alts,
        ∀ pa a g p, alt.outcome = .ok pa a g p →
          (∀ i < n, isMMIO (pa + i) = false) ∧ pa + n ≤ 2 ^ 56 ∧
          (∀ i < n, ((applyUpdate c.ee s.mem alt.update).get? (pa + i)).isSome) := by
  intro acc
  obtain ⟨c, hc⟩ := Option.isSome_iff_exists.mp (hb.cfg va)
  have hA : DataLoadAcc acc := ⟨Or.inl rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hK : AccScope acc := ⟨rfl, hr.1, Or.inl rfl, hr.2, rfl, rfl, rfl, rfl, rfl⟩
  have hI := inScope_of_view hb hK (hms D r hr) hA hc hn 0 hpos
  simp only [BitVec.add_zero] at hI
  refine ⟨c, hI, quantity_backed hb hc ?_ hoff⟩
  simp [accessOf, acc, Mem.accGPR0, Mem.accGPR]
  decide

/-! ## `MachineScope` from the fetch's scope -/

omit [IsaWitness.ModelIface.ModelFacts.ForArch] in
/-- A register-map update read back at a key (by `rfl`, reviewer-2 C9). -/
private theorem setRead {κ α : Type} [DecidableEq κ] (f : κ → α) (k : κ) (v : α) (k' : κ) :
    Sail.ConcurrencyInterfaceV1.RegMap.set f k v k' = if k' = k then v else f k' := rfl

omit [IsaWitness.ModelIface.ModelFacts.ForArch] in
/-- Putting `s`'s bookkeeping fields back into the fetch-entry registers gives `s`
(`fetchInstrRegs` writes only bookkeeping fields). -/
private theorem book_back (s : State) :
    IsaWitness.Std.Kit.Closure.WKeep.W IsaWitness.Std.UserView.CycleExecuteFrames.bookkeepingReg
      s.regs ({ s with regs := IsaWitness.ModelIface.Step.TwoRun.fetchInstrRegs s.regs none } :
        State) = s := by
  rcases s with ⟨r, m, t, e, o, x⟩
  simp only [IsaWitness.Std.Kit.Closure.WKeep.W,
    IsaWitness.Std.UserView.CycleExecuteFrames.bookkeepingReg,
    IsaWitness.ModelIface.Step.TwoRun.fetchInstrRegs]
  congr 1
  cases r
  simp [Register.__InstructionStep, Register.BTypeCompatible]
  repeat' apply And.intro
  all_goals (funext k; simp only [setRead]; repeat' split)
  all_goals simp_all

/-- **`MachineScope` for the EL0 GPR load** at a fetch-ready state in the EL2&0 regime: the fetch's
`InScope` moves back from the fetch-entry registers (`BookScope.inScope_Book`), stage 1 of EL2&0
does not depend on the access type, and every configuration is in EL2&0. -/
private theorem machineScope_of_fetchReady [IsaWitness.ModelIface.Step.StepFacts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchCongr.Open] {pubMem : Nat → Prop}
    {s : State} (hF : FetchReady pubMem s)
    (hEL : runVal (ArmFull.Functions.TranslationRegime ArmFull.Functions.EL0) s =
      some .Regime_EL20)
    (tag : Bool) (D : AccessDescriptor) (r : Regs) (hr : AccRegsOk r) :
    MachineScope s (Mem.accGPR0 .MemOp_LOAD false false tag D r) := by
  obtain ⟨acc, c, pa, upd, -, -, hreg, hI0, -⟩ := hF.inScope
  have hI : InScope s s.regs._PC acc c := by
    have := IsaWitness.Std.UserView.BookScope.inScope_Book s.regs hI0
    rwa [book_back] at this
  refine ⟨fun va c' hc' => ?_, hI.execEL0, hI.aarch64, hI.aa64el0, hI.noA32, ?_, hI.noSPE,
    hI.debugQuiet⟩
  · have hr' : c'.regime = .Regime_EL20 := by
      obtain ⟨_, hfc⟩ := IsaWitness.Std.Translate.Proof.cfgAt_facts hc'
      have h1 := hfc.regime
      rw [hEL] at h1
      exact Option.some.inj h1.symm
    have h := hI.s1on
    rw [hreg] at h
    rw [hr']
    exact h
  · have hss : (Mem.accGPR0 .MemOp_LOAD false false tag D r).ss = acc.ss :=
      hr.1.trans hI.nonsecure.symm
    rw [hss]; exact hI.curSS

/-- **`AlignedInScopeAtP` for one in-page read** (the single-quantity input of btypenext's
`TwoRunPairHalves.pairAligned_of_aligned`): from page backing and the load's machine scope. -/
private theorem alignedInScopeAtP_of_backed {s : State} {va : BitVec 64} {n : Nat} {tag : Bool}
    (hb : DataMemoryBacked s)
    (hms : ∀ (D : AccessDescriptor) (r : Regs), AccRegsOk r →
      MachineScope s (Mem.accGPR0 .MemOp_LOAD false false tag D r))
    (hal : isAligned va n = true) (hoff : va.toNat % 4096 + n ≤ 4096)
    (hn : va.toNat + n ≤ 2 ^ 55) (hpos : 0 < n) : AlignedInScopeAtP va n tag s :=
  ⟨hal, fun D r hr => quantity_scope hb hms hoff hn hpos D r hr⟩

/-! ## The two branches of `PairAlignedInScopeAtP va 16 true` at one state -/

/-- **One quantity** (`inQuantity16 va 16`): the whole 16 bytes in one translation. -/
private theorem pair_inQ {s : State} {va : BitVec 64} (hb : DataMemoryBacked s)
    (hms : ∀ (D : AccessDescriptor) (r : Regs), AccRegsOk r →
      MachineScope s (Mem.accGPR0 .MemOp_LOAD false false true D r))
    (hn : va.toNat + 16 ≤ 2 ^ 55) (hq : inQuantity16 va 16)
    (D : AccessDescriptor) (r : Regs) (hr : AccRegsOk r) :
    let acc := Mem.accGPR0 .MemOp_LOAD false false true D r
    ∃ c, InScope s va acc c ∧
      ∀ alt ∈ (translate c (memOf s) (accessOf acc true) va).alts,
        ∀ pa a g p, alt.outcome = .ok pa a g p →
          (∀ i < 16, isMMIO (pa + i) = false) ∧ pa + 16 ≤ 2 ^ 56 ∧
          (∀ i < 16, ((applyUpdate c.ee s.mem alt.update).get? (pa + i)).isSome) := by
  have h16 :=
    IsaWitness.ModelIface.Arch.S3Straddle.Facts.inQuantity16_toNat (hMF := inferInstance) hq
      (by omega) (by omega)
  exact quantity_scope hb hms (by omega) hn (by omega) D r hr

/-- **One 8-aligned half** (`[va, va + 8)`, inside one page): in scope and backed. -/
private theorem pair_half {s : State} {va : BitVec 64} (hb : DataMemoryBacked s)
    (hms : ∀ (D : AccessDescriptor) (r : Regs), AccRegsOk r →
      MachineScope s (Mem.accGPR0 .MemOp_LOAD false false true D r))
    (hal : va.toNat % 8 = 0) (hn : va.toNat + 8 ≤ 2 ^ 55)
    (D : AccessDescriptor) (r : Regs) (hr : AccRegsOk r) :
    let acc := Mem.accGPR0 .MemOp_LOAD false false true D r
    ∃ c, InScope s va acc c ∧
      ∀ alt ∈ (translate c (memOf s) (accessOf acc true) va).alts,
        ∀ pa a g p, alt.outcome = .ok pa a g p →
          (∀ i < 16 / 2, isMMIO (pa + i) = false) ∧ pa + 16 / 2 ≤ 2 ^ 56 ∧
          (∀ i < 16 / 2, ((applyUpdate c.ee s.mem alt.update).get? (pa + i)).isSome) :=
  quantity_scope hb hms (by omega) hn (by omega) D r hr

/-- **EL2&0 from the fetch readiness**: the fetch's configuration is EL2&0, and every
configuration's regime is the state's EL0 translation regime. -/
private theorem el20_of_fetchReady [IsaWitness.ModelIface.Step.StepFacts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchCongr.Open] {pubMem : Nat → Prop}
    {s : State} (hF : FetchReady pubMem s) :
    runVal (ArmFull.Functions.TranslationRegime ArmFull.Functions.EL0) s = some .Regime_EL20 := by
  obtain ⟨acc, c, pa, upd, -, -, hreg, hI0, -⟩ := hF.inScope
  have hI : InScope s s.regs._PC acc c := by
    have := IsaWitness.Std.UserView.BookScope.inScope_Book s.regs hI0
    rwa [book_back] at this
  obtain ⟨_, hfc⟩ := IsaWitness.Std.Translate.Proof.cfgAt_facts hI.cfg
  rw [← hreg]; exact hfc.regime

/-- **The pair read scope of an 8-aligned 16-byte LDP** at one state, from page backing and the
load's machine scope: btypenext's `PairAlignedHalves.pairAligned_of_aligned` (which handles the
second half past the first half's leaf update) fed by `alignedInScopeAtP_of_backed`. -/
theorem pairAligned_of_backed {s : State} {va : BitVec 64} (hb : DataMemoryBacked s)
    (hms : ∀ (D : AccessDescriptor) (r : Regs), AccRegsOk r →
      MachineScope s (Mem.accGPR0 .MemOp_LOAD false false true D r))
    (hal : va.toNat % 8 = 0) (hn : va.toNat + 16 ≤ 2 ^ 55) :
    PairAlignedInScopeAtP va 16 true s := by
  refine IsaWitness.Release.TwoRun.PairAlignedHalves.pairAligned_of_aligned
    (by simp [isAligned]; omega) (fun hq => ?_) (fun _ => ⟨?_, ?_⟩)
  · have h16 :=
    IsaWitness.ModelIface.Arch.S3Straddle.Facts.inQuantity16_toNat (hMF := inferInstance) hq
      (by omega)
      (by omega)
    exact alignedInScopeAtP_of_backed hb hms (by simp [isAligned]; omega) (by omega) hn
      (by omega)
  · exact alignedInScopeAtP_of_backed hb hms (by simp [isAligned]; omega) (by omega) (by omega)
      (by omega)
  · have e : (Sail.BitVec.addInt va ((16 / 2 : Nat) : Int)).toNat = va.toNat + 8 := by
      show (va + BitVec.ofInt 64 ((16 / 2 : Nat) : Int)).toNat = va.toNat + 8
      rw [BitVec.toNat_add]
      have : (BitVec.ofInt 64 ((16 / 2 : Nat) : Int)).toNat = 8 := by decide
      rw [this]; omega
    exact alignedInScopeAtP_of_backed hb hms (by simp only [isAligned, e]; simp; omega)
      (by rw [e]; omega) (by rw [e]; omega) (by omega)

/-! ## `LoadReady ∧ AccRegsOk` (the non-pair part of `LdpScope`) -/

omit [IsaWitness.ModelIface.ModelFacts.ForArch] in
/-- **The load readiness of an LDP's state** from the fetch readiness and the cycle
configuration: the walk tables move back from the fetch-entry registers (`cfgAt_Book`,
`book_back`), the abort premises are the cycle's. -/
private theorem loadReady_of [IsaWitness.ModelIface.Step.StepFacts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchCongr.Open] {pubMem : Nat → Prop}
    {s : State} (hF : FetchReady pubMem s)
    (hEL : runVal (ArmFull.Functions.TranslationRegime ArmFull.Functions.EL0) s =
      some .Regime_EL20)
    (hmem : MemPremises s) (hstep : IsaWitness.Std.UserView.StepReady s)
    (hns : IsaWitness.Std.UserView.NonSecureCycle s.regs)
    (hsync : IsaWitness.Std.UserView.CycleSynchronousEntryConfig s.regs)
    (ht16 : s.regs.«__ThisInstrEnc» ≠ .__T16) :
    LoadReady pubMem s ∧ AccRegsOk s.regs := by
  refine ⟨⟨fun va c acc hc a ha i hi => ?_, hEL, hF.mdeOff, hF.hdeOff, hF.tlbOff, hF.rmeOff, hmem,
    ⟨⟨hstep, hns⟩, hsync.1, hsync.2.1, hsync.2.2, ht16⟩⟩, hF.nonSecure, ?_⟩
  · have hc' : cfgAt ({ s with regs :=
        IsaWitness.ModelIface.Step.TwoRun.fetchInstrRegs s.regs none } : State) va = some c := by
      rw [← IsaWitness.Std.UserView.BookScope.cfgAt_Book _ s.regs, book_back]; exact hc
    exact hF.tables va c acc hc' a ha i hi
  · unfold Mem.tmeFlag; simp [hsync.2.1]

omit [IsaWitness.ModelIface.ModelFacts.ForArch] in
/-- **X4: the LDP scope from readiness.** -/
theorem ldpScope_of_ready {pubMem : Nat → Prop} {canon inv : InventoryWitnesses} {s : State}
    {c : Translate.Cfg} {acc : AccessDescriptor}
    (hFR : IsaWitness.Release.TwoRun.FetchReady pubMem s)
    (H : IsaWitness.Std.Cycle.Proof.S3HypFullG canon inv s c acc)
    (hT16 : s.regs.«__ThisInstrEnc» ≠ .__T16) (va : BitVec 64) (hal : va.toNat % 8 = 0)
    (hn : va.toNat + 16 ≤ 2 ^ 55) :
    IsaWitness.Release.TwoRun.LdpScope.LdpScope pubMem va s := by
  haveI := IsaWitness.Std.SveV1.stepSupplier
  haveI := IsaWitness.Export.S4.fetchCongrOpen
  have hEL := el20_of_fetchReady hFR
  have hstep : IsaWitness.Std.UserView.StepReady s :=
    ⟨H.ready.cfg.debugOff, ⟨H.ready.el0, H.ready.aarch64, H.ready.noAArch32Above,
      H.ready.securityEncoding, H.ready.aa64el0, H.ready.census.pmuCounters⟩,
      H.ready.cfg.cycleReady, H.hnoReset⟩
  obtain ⟨hLR, hAcc⟩ := loadReady_of hFR hEL H.memCfg hstep H.nonSecure H.syncCfg hT16
  exact ⟨hLR, hAcc, pairAligned_of_backed H.hdataBacked
    (fun D r hr => machineScope_of_fetchReady hFR hEL true D r hr) hal hn⟩

omit [IsaWitness.ModelIface.ModelFacts.ForArch] in
/-- **X4b**: the LDP load's machine scope at a fetch-ready state, for every descriptor and every
access-ready register file (the EL2&0 regime comes from `FetchReady`). No class binders. -/
theorem machineScope_of_ready {pubMem : Nat → Prop} {s : State}
    (hF : IsaWitness.Release.TwoRun.FetchReady pubMem s) (tag : Bool) (D : AccessDescriptor)
    (r : Regs) (hr : IsaWitness.Release.TwoRun.AccRegsOk r) :
    MachineScope s (Mem.accGPR0 .MemOp_LOAD false false tag D r) := by
  haveI := IsaWitness.Std.SveV1.stepSupplier
  haveI := IsaWitness.Export.S4.fetchCongrOpen
  exact machineScope_of_fetchReady hF (el20_of_fetchReady hF) tag D r hr

end CertiFFI.Card.Rules.Release.Export.TwoRunLdpScope
