/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Generic.Card.LessThanBit.CT0SecKept
public import CertiFFI.Generic.Card.LessThanBit.EntryTrust
public import IsaWitness.Release.Export.CycleKeepsUser
public import IsaWitness.ModelIface.Step.Export.L6DebugRegisters

/-! # CT0EntryBridge (T6 condition (A)): CardEntryU ∧ CardEntryS ⇒ CardEntryC ∧ LtbScope 0

`card_mid_step` / `card_mid_start` with `SecKept` discharged by `CT0SecKept.secKept` (launch-1). -/

@[expose] public section
set_option autoImplicit false

open Sail ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.ModelIface.Model IsaWitness.Std.Cycle IsaWitness.Std.UserView
open IsaWitness.Std.Cycle.Proof IsaWitness.Cycle.Proof.L6 IsaWitness.Cycle.Proof.S3V2.SeeRetryInv
open IsaWitness.Release.Export.SvebM1b IsaWitness.Release.Export.S3Rebuild
open IsaWitness.Release.Export.CycleKeepsUserSplitPL IsaWitness.Release.Export.CycleKeepsUserSplitPT
open IsaWitness.Release.Export.CodeFetchView IsaWitness.Release
open IsaWitness.Release.Export.S3RebuildCfg IsaWitness.Release.Export.S3RebuildStart
open IsaWitness.Std.Release IsaWitness.Std.TwoRun IsaWitness.Release.TwoRun
open CertiFFI.Generic.Card.LessThanBit.CT0Step
namespace CertiFFI.Generic.Card.LessThanBit.CT0EntryBridge
open CertiFFI.Generic.Card.LessThanBit CT0Run CT0Scope CT0CenLocs
open CT0SecKept

section Mid
variable {Q : ∀ {α : Type}, State → Call α → Prop} {V : Prog → Prop}
  (I : IsaWitness.Forms.Api.Instance Q V) (hI : I.data = IsaWitness.Forms.Export.data)
  [IsaWitness.Forms.Export.Inventory.MissingSysValid Q V]
variable
  [IsaWitness.ModelIface.ModelFacts.ForArch]
  [IsaWitness.ModelIface.ModelFacts.Kit.Memory.Internal.Security.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.Facts.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.PropsWalk.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchWord.Facts]
  [IsaWitness.ModelIface.Step.S3ExecSet.Facts]
  [IsaWitness.ModelIface.Step.S3ExecChain.Facts]
  [IsaWitness.ModelIface.Step.S3MemHelpers.Facts]
  [hSF : IsaWitness.ModelIface.Arch.S3Fetch.Facts]
  [IsaWitness.ModelIface.ModelFacts.Add.PairReads.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.TopAddr.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.TopFull.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.TopFrame.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.WpDet.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.Loop.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.Pre.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.AFDB.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.Igp.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.S1Top.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.Tail.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchTransport.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchControl.Facts]
  [IsaWitness.Cycle.Proof.S3V2Top.Facts (IsaWitness.Forms.Export.Inventory.canon I hI)]
  [IsaWitness.Cycle.Proof.S3V2Top.Leaves]
  [IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.RestoreAlg.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.RestoreCompose.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.RestoreComposeMono.Facts]
  [IsaWitness.ModelIface.ModelFacts.Model.EndOfDecode.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Debug.Internal.Off.Pmu.Facts]
  [IsaWitness.ModelIface.Step.UserEndFrame.Facts]
  [IsaWitness.ModelIface.ModelFacts.Model.LocFrame.Restore.Facts]
  [IsaWitness.ModelIface.Step.S3Undef.Facts] [IsaWitness.ModelIface.Arch.S3ProfileOff.Facts]
  [IsaWitness.ModelIface.Arch.S3Interrupt.Facts] [IsaWitness.ModelIface.Step.S3SyncEnd.Facts]
  [IsaWitness.ModelIface.Step.StepFacts]
  {real : Type} [SailReal real] [SailReal.Laws real]

variable (hCL : IsaWitness.Std.ArchFacts.CfgAtControlLocal)
  (hS4 : IsaWitness.Std.Cycle.s4_fetchInstr_stmt)
  (hP : PrimNoSee) (hClean : CanonSeeClean (IsaWitness.Forms.Export.Inventory.canon I hI))
  (hDraws : ∀ (f : Form) (W : FormWitness f), (IsaWitness.Forms.Export.Inventory.canon I hI) f =
      some W → ∀ (cs : Case W.spec.Fields), cs ∈ W.spec.cases → ∀ x, (cs.prog real x).DrawsSafe)
include hCL hS4 hP hClean hDraws
set_option linter.unusedSectionVars false
open IsaWitness.Std.UserView.Abi OSWitness.Machine OSWitness.Contract OSWitness.Standard

/-! ## Condition (A), piece 1: the card invariant and the register facts at a card entry -/

omit hCL hS4 hP hClean hDraws in
theorem pc_eq {a0 a1 a2 a3 b0 b1 b2 b3 : BitVec 64} {base pa pb ret lb : BitVec 64} {img : Image}
    {s : State} (hU : CardEntryU a0 a1 a2 a3 b0 b1 b2 b3 base pa pb ret lb img (userSide s))
    (hEL : s.regs.PSTATE.EL = 0#2) : s.regs._PC = base :=
  (IsaWitness.Release.Export.SvebAbiView.abiView_pc s hEL).symm.trans hU.pc

/-- **`CardInv 0` at a card entry** (`bodyXV_of_entry`: `Inv` at word 0 with `g0 := track gpr`,
`XView`; `x0`/`x1`/`x30` from `CardEntryU`). -/
theorem entry_cardInv (a0 a1 a2 a3 b0 b1 b2 b3 : BitVec 64) (base pa pb ret lb : BitVec 64)
    (img : Image) (s : State)
    (hU : CardEntryU a0 a1 a2 a3 b0 b1 b2 b3 base pa pb ret lb img (userSide s))
    (hS : CardEntryS base pa pb s) (hEL : s.regs.PSTATE.EL = 0#2) :
    CardInv I hI (real := real) base pa pb 0 s := by
  obtain ⟨⟨k, hk, hpc, hInv, hX⟩, -⟩ := bodyXV_of_entry I hI Words.invNoLs64 hCL hS4 hP hClean
    hDraws a0 a1 a2 a3 b0 b1 b2 b3 base pa pb ret lb img s hU hS hEL
    (fun _ f hf => Words.invNoLs64_ls64 f hf) Words.invNoLs64_sub Words.invNoLs64_of_full
  have e : k = 0 := by
    have h0 : s.regs._PC = base + BitVec.ofNat 64 (4 * 0) := by
      rw [pc_eq hU hEL]; simp
    exact CT0Run.idx_inj hk (by decide) (hpc.symm.trans h0)
  subst e
  have hx0 : (track s.regs.gpr).x0 = pa := hU.x0
  have hx1 : (track s.regs.gpr).x1 = pb := hU.x1
  have hx30 : (track s.regs.gpr).x30 = ret := hU.x30
  rw [hx0, hx1] at hX
  exact ⟨a0, a1, a2, a3, b0, b1, b2, b3, track s.regs.gpr, hx0, hx1, by rw [hx30]; exact hU.retLine,
    by rw [hx30]; exact hU.retLow, hInv, hX⟩

omit hCL hS4 hP hClean hDraws in
theorem see_back (s : State) :
    Register.SEE.set (Register.SEE.get s.regs) (seeReset s).regs = s.regs := by
  rcases s with ⟨r, m, tg, e, o, x⟩
  simp only [seeReset, Register.SEE, Regs.ref_Int]
  have h : (r.bank_Int.set .SEE (-1)).set .SEE (r.bank_Int .SEE) = r.bank_Int := by
    funext y; by_cases hy : y = .SEE <;> simp [RegMap.set, hy]
  rw [h]

omit hCL hS4 hP hClean hDraws in
/-- Agreement back from the cycle start to the entry state (`seeReset` writes only `SEE`). -/
theorem agree_back [IsaWitness.ModelIface.ModelFacts.Model.LocFrame.Restore.Facts] {ls : List Loc}
    (hls : ∀ l ∈ ls, (Loc.bInt .SEE).overlaps l = false) (s : State) :
    Agree ls (seeReset s).regs s.regs := by
  have h : Agree ls (seeReset s).regs
      (Register.SEE.set (Register.SEE.get s.regs) (seeReset s).regs) := fun l hl =>
    IsaWitness.ModelIface.ModelFacts.Model.LocFrame.Restore.Facts.agree_of_restore
      (IsaWitness.Release.Export.CycleKeepsUser.seeSet_restore (Register.SEE.get s.regs)
        (seeReset s).regs) (fun x hx => by
        rw [List.mem_singleton] at hx; subst hx; exact hls l hl) l (List.mem_singleton_self l)
  rwa [see_back] at h

omit hCL hS4 hP hClean hDraws in
/-- The register facts of `LtbScope 0` from the card invariant's `S3HypFullG` at `seeReset s`
(`seeReset` writes only `SEE`, which none of them reads). -/
theorem entry_regs (base pa pb : BitVec 64) (s : State)
    (hC : CardInv I hI (real := real) base pa pb 0 s)
    (hK0 : KernelMaintainedCfg (seeReset s).regs) :
    Debug.Off s ∧ Debug.UserCtx s ∧ featureAt s.regs .FEAT_NMI = false ∧
      featureAt s.regs .FEAT_TME = false ∧ BttNotReset s.regs ∧ EdesrZero s.regs := by
  obtain ⟨a0, a1, a2, a3, b0, b1, b2, b3, g0, -, -, -, -, hI', -⟩ := hC
  obtain ⟨c0, acc, H, -⟩ := hI'.2
  obtain ⟨-, hnmi, htme, -⟩ := H.intCfg
  have hU : Debug.UserCtx s :=
    ⟨H.ready.el0, H.ready.aarch64, H.ready.noAArch32Above, H.ready.securityEncoding,
      H.ready.aa64el0, H.ready.census.pmuCounters⟩
  have hNS : IsaWitness.Std.UserView.NonSecureCycle s.regs := H.nonSecure
  have hK : KernelMaintainedCfg s.regs :=
    IsaWitness.Release.Export.CycleKeepsUser.kmc_of_agree (agree_back (by decide +kernel) s) rfl
      hK0 hK0.mair
  have hOff : Debug.Off s := by
    obtain ⟨m, ⟨⟨wv, hw, hde, tda, st⟩, hecc, edecr⟩, spe, speIdle, brbe⟩ := H.ready.cfg.debugOff
    have ew := IsaWitness.Release.Export.CycleKeepsUser.answers_unique hw (IsaWitness.Std.Debug.edscr_answers (seeReset s))
    have eB : Exception.edscrB (seeReset s).regs = Exception.edscrB s.regs := rfl
    have e0 := IsaWitness.Release.Export.CycleKeepsUser.answers_unique hecc
      (IsaWitness.Std.Debug.edeccr_answers (seeReset s))
    have hecc' := IsaWitness.Std.Debug.edeccr_answers s
    have e1 : BitVec.slice (Register.OSECCR_EL1.get (seeReset s).regs) 0 32 =
      BitVec.slice (Register.OSECCR_EL1.get s.regs) 0 32 := rfl
    rw [← e1, ← e0] at hecc'
    refine ⟨m, ⟨⟨Exception.edscrB s.regs, IsaWitness.Std.Debug.edscr_answers s, ?_, ?_, ?_⟩,
      hecc', edecr⟩,
      IsaWitness.ModelIface.Step.Export.L6DebugRegisters.speOff_of_regs hU hNS hK, speIdle,
      IsaWitness.ModelIface.Step.Export.L6DebugRegisters.brbeOff_of_regs hU hNS hK⟩
    · rw [← eB, ← ew]; exact hde
    · rw [← eB, ← ew]; exact tda
    · rw [← eB, ← ew]; exact st
  exact ⟨hOff, hU, hnmi, htme, H.hnoReset,
    H.ready.cfg.cycleReady.edesrZero⟩

omit hCL hS4 hP hClean hDraws in
private theorem okResult_eq_some_alts' {r : Translate.Result} {pa : Nat}
    {u : Option Translate.LeafUpdate} (h : Translate.okResult r = some (pa, u)) :
    ∃ attrs nG gp, r.alts = [{ outcome := .ok pa attrs nG gp, update := u }] := by
  unfold Translate.okResult at h
  rcases hA : r.alts with _ | ⟨a, rest⟩
  · simp [hA] at h
  · rcases rest with _ | ⟨b, rest'⟩
    · rcases a with ⟨out, upd⟩
      rcases out with ⟨pa', attrs, nG, gp⟩ | ⟨fk, lv⟩
      · simp [hA] at h
        obtain ⟨rfl, rfl⟩ := h
        exact ⟨attrs, nG, gp, rfl⟩
      · simp [hA] at h
    · simp [hA] at h

omit hCL hS4 hP hClean hDraws in
private theorem book_fwd' (s : State) :
    IsaWitness.Std.Kit.Closure.WKeep.W
      IsaWitness.Std.UserView.CycleExecuteFrames.bookkeepingReg
      (IsaWitness.ModelIface.Step.TwoRun.fetchInstrRegs s.regs none) s =
      { s with regs := IsaWitness.ModelIface.Step.TwoRun.fetchInstrRegs s.regs none } := by
  rcases s with ⟨r, m, t, e, o, x⟩
  simp only [IsaWitness.Std.Kit.Closure.WKeep.W,
    IsaWitness.Std.UserView.CycleExecuteFrames.bookkeepingReg,
    IsaWitness.ModelIface.Step.TwoRun.fetchInstrRegs]
  congr 1
  cases r
  simp [Register.__InstructionStep, Register.BTypeCompatible]
  repeat' apply And.intro
  all_goals (funext k; simp only [Sail.ConcurrencyInterfaceV1.RegMap.set_apply]; repeat' split)
  all_goals simp_all

omit hCL hS4 hP hClean hDraws in
/-- **`FetchReady (¬ sec)` at a card entry**, from the card invariant's `S3HypFullG` at
`seeReset s` (as `CT0SecKept` at `t`), the EL2&0 regime (`HostCfg`), and three named inputs:
the walk tables public (`hTab`, loader/allocator layout), the code PAs outside `sec` (`hCP`,
same layout), the model's TLB disabled (`htlb`, model constant `ModelTlbDisabled`). -/
theorem entry_fetchReady (base pa pb : BitVec 64) (sec : Nat → Prop) (s : State)
    (hC : CardInv I hI (real := real) base pa pb 0 s) (hpc : s.regs._PC = base)
    (hal : base.toNat % 4 = 0)
    (hreg : Translate.runVal (TranslationRegime EL0) (seeReset s) = some .Regime_EL20)
    (htlb : Register.__tlb_enabled.get s.regs = false)
    (hTab : TablesPublic (fun p => ¬ sec p)
      { s with regs := IsaWitness.ModelIface.Step.TwoRun.fetchInstrRegs s.regs none })
    (hCP : CodePAs base sec s) :
    FetchReady (fun p => ¬ sec p) s := by
  obtain ⟨a0, a1, a2, a3, b0, b1, b2, b3, g0, -, -, -, -, hI', hX⟩ := hC
  obtain ⟨c20, acc20, H2, -⟩ := hI'.2
  have hpt : s.regs._PC = base + BitVec.ofNat 64 (4 * 0) := by rw [hpc]; simp
  have hI_tr : Translate.InScope (seeReset s) (seeReset s).regs._PC acc20 c20 := by
    rcases H2.tr with ⟨hs, _, _⟩ | ⟨_, _, hs, _⟩ <;> exact hs
  have hI_t : Translate.InScope s s.regs._PC acc20 c20 := by
    have hsee : IsaWitness.ModelIface.Step.TwoRun.SeeIndep.SeeEq (seeReset s) s := by
      unfold IsaWitness.ModelIface.Step.TwoRun.SeeIndep.SeeEq
      rcases s with ⟨r, m, tg, e, o, x⟩
      simp only [seeReset, Register.SEE, Regs.ref_Int]
      congr 1; cases r
      simp only [Regs.mk.injEq, true_and, and_true]
      funext k; simp only [Sail.ConcurrencyInterfaceV1.RegMap.set_apply]; split <;> simp_all
    exact IsaWitness.ModelIface.Step.TwoRun.SeeIndep.inScope_seeEq hsee hI_tr
  refine {
    aligned := by rw [hpc]; exact hal
    a64 := H2.ready.aarch64
    legal := H2.hnoIllegal
    el0 := H2.ready.el0
    no32 := H2.ready.noAArch32Above
    secValid := H2.ready.securityEncoding
    nonSecure := by
      obtain ⟨hrme, hel3, hns1⟩ := H2.nonSecure
      have hrme' : featureAt s.regs .FEAT_RME = false := hrme
      have hel3' : Regime.haveEL s.regs EL3 = true := hel3
      have hns1' : _get_SCR_EL3_Type_NS (Register.SCR_EL3.get s.regs) = 1#1 := hns1
      simp [IsaWitness.Std.Mem.security0, hrme', hel3']; exact hns1'
    ssOff := H2.ready.cfg.debugOff.mdscr.1
    mdeOff := H2.ready.cfg.debugOff.mdscr.2
    hdeOff := by
      have h := IsaWitness.Release.TwoRun.edscr_hde_zero_of_debugOff_closed H2.ready.cfg.debugOff
      exact h
    tlbOff := htlb
    rmeOff := H2.nonSecure.1
    lse2On := H2.memCfg.lse2
    tables := hTab
    inScope := by
      have hacc_t : ifetchAcc s = some acc20 := by
        have := H2.hacc
        rwa [IsaWitness.Release.TwoRun.ifetchAcc_seeReset] at this
      have hacc_eq : Translate.accessOf acc20 true = fetchAccess :=
        hSF.ifetchAcc_access H2.hacc
      have hty : acc20.acctype = .AccessType_IFETCH := by
        have h := congrArg Translate.Access.fetch hacc_eq
        simp only [Translate.accessOf, fetchAccess] at h
        cases hacc_t2 : acc20.acctype <;> rw [hacc_t2] at h <;>
          first | rfl | exact absurd h (by decide)
      have hI_tN : Translate.InScope
          { s with regs := IsaWitness.ModelIface.Step.TwoRun.fetchInstrRegs s.regs none }
          s.regs._PC acc20 c20 := by
        have h := IsaWitness.Std.UserView.BookScope.inScope_Book
          (IsaWitness.ModelIface.Step.TwoRun.fetchInstrRegs s.regs none) hI_t
        rwa [book_fwd'] at h
      have hc20_sr : Translate.cfgAt (seeReset s) (seeReset s).regs._PC = some c20 := hI_tr.cfg
      have hreg20 : c20.regime = .Regime_EL20 := by
        obtain ⟨_, hfc⟩ := IsaWitness.Std.Translate.Proof.cfgAt_facts hc20_sr
        have h1 := hfc.regime
        rw [hreg] at h1
        exact Option.some.inj h1.symm
      have hfp_t : (Translate.el0FetchPA? (seeReset s) (seeReset s).regs._PC).isSome := by
        have := (hX.1 0 (by omega)).2.2.2.2.1
        rwa [← hpt] at this
      rcases hok : Translate.okResult (Translate.translate c20 (Translate.memOf s)
          fetchAccess s.regs._PC) with _ | ⟨pa2, upd2⟩
      · unfold Translate.el0FetchPA? at hfp_t
        simp [hc20_sr] at hfp_t
        change ((Translate.okResult (Translate.translate c20 (Translate.memOf s)
          fetchAccess s.regs._PC)).bind _).isSome = true at hfp_t
        rw [hok] at hfp_t; simp at hfp_t
      have hmapped : ∀ alt ∈ (Translate.translate c20 (Translate.memOf (seeReset s))
          (Translate.accessOf acc20 true) (seeReset s).regs._PC).alts,
          ∃ pa a g p, alt.outcome = .ok pa a g p ∧
            (∀ i < 4, Translate.isMMIO (pa + i) = false) ∧ pa + 4 < 2 ^ 56 ∧
            (∀ i < 4, ((Translate.applyUpdate c20.ee (seeReset s).mem alt.update).get?
              (pa + i)).isSome) := by
        rcases H2.tr with ⟨_, _, hAll⟩ | ⟨fk, lv, _, _, hFault⟩
        · exact hAll
        · exfalso
          obtain ⟨attrs, nG, gp, halts⟩ := okResult_eq_some_alts' hok
          have hm : { outcome := .ok pa2 attrs nG gp, update := upd2 } ∈
              (Translate.translate c20 (Translate.memOf (seeReset s))
                (Translate.accessOf acc20 true) (seeReset s).regs._PC).alts := by
            rw [hacc_eq]; show _ ∈ (Translate.translate c20 (Translate.memOf s)
              fetchAccess s.regs._PC).alts; rw [halts]; exact List.mem_cons_self
          have hf := hFault _ hm
          cases hf
      obtain ⟨attrs, nG, gp, halts⟩ := okResult_eq_some_alts' hok
      have hm : { outcome := .ok pa2 attrs nG gp, update := upd2 } ∈
          (Translate.translate c20 (Translate.memOf (seeReset s))
            (Translate.accessOf acc20 true) (seeReset s).regs._PC).alts := by
        rw [hacc_eq]; show _ ∈ (Translate.translate c20 (Translate.memOf s)
          fetchAccess s.regs._PC).alts; rw [halts]; exact List.mem_cons_self
      obtain ⟨pa2', _, _, _, hout2, hmmio, _, hback⟩ := hmapped _ hm
      cases hout2
      have hpub : ∀ i < 4, ¬ sec (pa2 + i) := by
        have hc20_t : Translate.cfgAt s (base + BitVec.ofNat 64 (4 * 0)) = some c20 := by
          rw [← hpt]; exact hI_t.cfg
        have hok' : Translate.okResult (Translate.translate c20 (Translate.memOf s)
            { fetch := true, read := false, write := false, aligned := true }
            (base + BitVec.ofNat 64 (4 * 0))) = some (pa2, upd2) := by
          rw [← hpt]; exact hok
        exact hCP 0 (by omega) c20 hc20_t pa2 upd2 hok'
      exact ⟨acc20, c20, pa2, upd2, hacc_t, hty, hreg20, hI_tN, hok, fun i hi =>
        ⟨hmmio i hi, hpub i hi, hback i hi⟩⟩
  }

end Mid

end CertiFFI.Generic.Card.LessThanBit.CT0EntryBridge
