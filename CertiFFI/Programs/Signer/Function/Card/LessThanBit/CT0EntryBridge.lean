/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Card.LessThanBit.EntryTransferPair
public import CertiFFI.Programs.Signer.Function.Card.LessThanBit.CT0SecKept
public import CertiFFI.Programs.Signer.Function.Card.LessThanBit.EntryTrust
public import CertiFFI.Card.Rules.Release.Export.CycleKeepsUser
public import CertiFFI.Card.Bridge.ModelIface.Step.Export.UserDebugRegisters

/-! # CT0EntryBridge (T6 condition (A)): CardEntryU ∧ CardEntryS ⇒ CardEntryC ∧ LtbScope 0

`card_mid_step` / `card_mid_start` with `SecKept` discharged by `CT0SecKept.secKept` (launch-1). -/

open IsaWitness.Std.UserView.Abi (CodeAt)
open IsaWitness.Std.UserView.Abi (Image)
@[expose] public section
set_option autoImplicit false

open Sail ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.ModelIface.Model IsaWitness.Std.Cycle IsaWitness.Std.UserView
open IsaWitness.Std.Cycle.Proof IsaWitness.Cycle.Proof.User IsaWitness.Cycle.Proof.S3V2.SeeRetryInv
open CertiFFI.Card.Rules.Release.Export.SvebM1b CertiFFI.Card.Rules.Release.Export.S3Rebuild
open CertiFFI.Card.Rules.Release.Export.CycleKeepsUserSplitPL CertiFFI.Card.Rules.Release.Export.CycleKeepsUserSplitPT
open IsaWitness.Release.Export.CodeFetchView IsaWitness.Release
open CertiFFI.Card.Rules.Release.Export.S3RebuildCfg CertiFFI.Card.Rules.Release.Export.S3RebuildStart
open IsaWitness.Std.Release IsaWitness.Std.TwoRun IsaWitness.Release.TwoRun
open CertiFFI.Programs.Signer.Function.Card.LessThanBit.CT0Step
namespace CertiFFI.Programs.Signer.Function.Card.LessThanBit.CT0EntryBridge
open CertiFFI.Programs.Signer.Function.Card.LessThanBit CT0Run CT0Scope CT0CenLocs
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
open IsaWitness.Std.UserView.Abi
open IsaWitness.Std.UserView.Abi OSWitness.Machine OSWitness.Contract OSWitness.Standard

/-! ## Condition (A), piece 1: the card invariant and the register facts at a card entry -/

omit hCL hS4 hP hClean hDraws in
theorem pc_eq {a0 a1 a2 a3 b0 b1 b2 b3 : BitVec 64} {base pa pb ret lb : BitVec 64} {img : Image}
    {s : State} (hU : CardEntryU a0 a1 a2 a3 b0 b1 b2 b3 base pa pb ret lb img (userSide s))
    (hEL : s.regs.PSTATE.EL = 0#2) : s.regs._PC = base :=
  (CertiFFI.Card.Rules.Release.Export.SvebAbiView.abiView_pc s hEL).symm.trans hU.pc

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
      IsaWitness.ModelIface.Step.Export.UserDebugRegisters.speOff_of_regs hU hNS hK, speIdle,
      IsaWitness.ModelIface.Step.Export.UserDebugRegisters.brbeOff_of_regs hU hNS hK⟩
    · rw [← eB, ← ew]; exact hde
    · rw [← eB, ← ew]; exact tda
    · rw [← eB, ← ew]; exact st
  exact ⟨hOff, hU, hnmi, htme, H.hnoReset,
    H.ready.cfg.cycleReady.edesrZero⟩

omit hCL hS4 hP hClean hDraws in
private theorem okResult_eq_some_alts' {r : Translate.Result} {pa : Nat}
    {u : Option Translate.LeafUpdate} (h : Translate.okResult r = some (pa, u)) :
    ∃ attrs nG gp, r.alts = [{ outcome := .ok pa attrs nG gp, update := u }] := by
  -- by definitional reduction of `okResult` on constructors (no match-equation lemma: C-card,
  -- sve-v 03:12Z / boss D2450)
  obtain ⟨rd, lf, alts, rs⟩ := r
  rcases alts with _ | ⟨⟨o, upd⟩, _ | ⟨b, rest⟩⟩
  · have h0 : (none : Option (Nat × Option Translate.LeafUpdate)) = some (pa, u) := h
    cases h0
  · rcases o with ⟨pa', a, n, g⟩ | ⟨k, l⟩
    · have h' : (some (pa', upd) : Option (Nat × Option Translate.LeafUpdate)) = some (pa, u) := h
      cases h'
      exact ⟨a, n, g, rfl⟩
    · have h0 : (none : Option (Nat × Option Translate.LeafUpdate)) = some (pa, u) := h
      cases h0
  · rcases o with ⟨pa', a, n, g⟩ | ⟨k, l⟩ <;>
    · have h0 : (none : Option (Nat × Option Translate.LeafUpdate)) = some (pa, u) := h
      cases h0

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
      have h := CertiFFI.Card.Rules.Release.TwoRun.edscr_hde_zero_of_debugOff_closed H2.ready.cfg.debugOff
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
        exact CertiFFI.Card.Rules.Release.Export.CT0FetchScope.inScope_fetchInstrRegs hI_t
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

omit hCL hS4 hP hClean hDraws in
/-- **`LimbPAs p sec` at a card entry**: readability and Normal leaves from `XView` at
`seeReset s` (moved back by `el0ReadByte?_seeReset` and `cfgAt_seeReset`), and the limb bytes'
PAs in `sec` (`hsec`, loader/allocator layout: `sec` holds the limb pages). -/
theorem entry_limbPAs {p : BitVec 64} {sec : Nat → Prop} {s : State}
    (hR : ∀ i, i < 32 → (Translate.el0ReadByte? (seeReset s) (p + 8 + BitVec.ofNat 64 i)).isSome ∧
      IsaWitness.Release.Export.ReadReadyView.NormalLeaf (seeReset s) (p + 8 + BitVec.ofNat 64 i))
    (hsec : ∀ i, i < 32 → ∀ c, Translate.cfgAt s (p + 8 + BitVec.ofNat 64 i) = some c →
      ∀ pa u, Translate.okResult (Translate.translate c (Translate.memOf s)
        { fetch := false, read := true, write := false, aligned := true }
        (p + 8 + BitVec.ofNat 64 i)) = some (pa, u) → sec pa.toNat) :
    LimbPAs p sec s := by
  have hm : Translate.memOf (seeReset s) = Translate.memOf s := rfl
  have hc := IsaWitness.Std.Leak.AtEL.Irq.cfgAt_seeReset s
  intro i hi
  obtain ⟨h1, h2⟩ := hR i hi
  refine ⟨?_, ?_, hsec i hi⟩
  · rw [IsaWitness.Release.Export.SeeResetView.el0ReadByte?_seeReset] at h1; exact h1
  · intro c hc'; rw [← hc] at hc'; have := h2 c hc'; rw [hm] at this; exact this

omit hCL hS4 hP hClean hDraws in
private theorem readLE_mem_congr' {v w : View} (h : ∀ va, v.mem va = w.mem va) :
    ∀ (n : Nat) (p : Abi.VA), readLE v p n = readLE w p n
  | 0, _ => rfl
  | n + 1, p => by simp only [readLE, h, readLE_mem_congr' h n]

omit hCL hS4 hP hClean hDraws in
/-- **`CodeImage base` at a card entry** (`CardEntryU.code`/`codeIs`/`start` through the ABI view,
as `EntryTrust`'s split). -/
theorem entry_codeImage {a0 a1 a2 a3 b0 b1 b2 b3 : BitVec 64} {base pa pb ret lb : BitVec 64}
    {img : Image} {s : State}
    (hU : CardEntryU a0 a1 a2 a3 b0 b1 b2 b3 base pa pb ret lb img (userSide s)) :
    CodeImage base s := by
  have hmem : ∀ va, (CertiFFI.Card.OS.Standard.abiView (userSide s)).mem va =
      (CertiFFI.Card.Rules.Release.Export.SvebAbiView.abiView s).mem va := fun _ => rfl
  have hr64 : ∀ p, read64 (CertiFFI.Card.OS.Standard.abiView (userSide s)) p =
      read64 (CertiFFI.Card.Rules.Release.Export.SvebAbiView.abiView s) p := fun p => by
    unfold read64; rw [readLE_mem_congr' hmem]
  have hcode : CodeAt (CertiFFI.Card.Rules.Release.Export.SvebAbiView.abiView s) lb img := by
    obtain ⟨hl, hb⟩ := hU.code
    exact ⟨hl, fun k hk => ⟨(hb k hk).1, CertiFFI.Card.OS.Standard.abiView_exec s _ (hb k hk).2⟩⟩
  have hA := fun i hi => (hr64 _).symm.trans (hU.objA i hi)
  have hB := fun i hi => (hr64 _).symm.trans (hU.objB i hi)
  obtain ⟨h, -⟩ := x_of_entry hcode hU.codeIs hA hB
  rwa [hU.start] at h

omit hCL hS4 hP hClean hDraws in
/-- The EL2&0 regime at the entry state itself (from `HostCfg` at `seeReset s`, through the
fetch configuration at the PC, which `seeReset` keeps). -/
theorem entry_regime (base pa pb : BitVec 64) (s : State)
    (hC : CardInv I hI (real := real) base pa pb 0 s)
    (hreg : Translate.runVal (TranslationRegime EL0) (seeReset s) = some .Regime_EL20) :
    Translate.runVal (TranslationRegime EL0) s = some .Regime_EL20 := by
  obtain ⟨a0, a1, a2, a3, b0, b1, b2, b3, g0, -, -, -, -, hI', -⟩ := hC
  obtain ⟨c20, acc20, H2, -⟩ := hI'.2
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
  obtain ⟨_, hfc0⟩ := IsaWitness.Std.Translate.Proof.cfgAt_facts hI_tr.cfg
  obtain ⟨_, hfc⟩ := IsaWitness.Std.Translate.Proof.cfgAt_facts hI_t.cfg
  rw [hfc.regime, ← hfc0.regime, hreg]

/-- **T6 condition (A) (review-ct, rev 6 → 6.4)**: at a post-seal card entry `s` (EL0; `TrustV`'s
`CardEntryU` on the user side and `CardEntryS` on the view state), the card's entry condition
`CardEntryC` and the entry scope `LtbScope 0` hold.

Derived from `CardEntryU`/`CardEntryS`: the card invariant at word 0 (`bodyXV_of_entry`, `x30`
facts from `retLine`/`retLow`), the PC, the code image, `x0`/`x1`, `Debug.Off`, `UserCtx`, NMI/TME
off, `BttNotReset`, `EdesrZero`, `BTYPE = 0`, the limb bytes readable at Normal leaves, the EL2&0
regime and the fetch facts of `FetchReady`.

From `CardEntryS`'s chip and model fields (Doug D2404 (a), the fold): `FEAT_NV2`, `FEAT_GCS`,
`FEAT_PMUv3_ICNTR` off (`featOff`), A64 at entry (`a64`), the model's TLB disabled (`tlb`).

Named inputs (none is a premise of the claim; each names its source):
* layout (D-CT0LAYOUT, D2404 (b)/D2417/D2421: `sec` is the read PAs of BOTH limb arrays; the code
  and walk-table pages are outside it): `hLimbA`, `hLimbB` (the limbs' read PAs in `sec`), `hCP`
  (`CodePAs`), `hTab` (the fetch walk's tables public);
* allocator alignment (D-CT0LIMBALIGN): `hpa`, `hpb` (the limb arrays 8-byte aligned);
* claim condition `CC-TR-IRQPUBLIC` (no interrupt pending at entry): `hQ`;
* the two-run join (one walk baseline `r0` for both runs: the same kernel configuration; not a
  single-entry fact): `hW`. -/
theorem condA (a0 a1 a2 a3 b0 b1 b2 b3 : BitVec 64) (base pa pb ret lb : BitVec 64) (img : Image)
    (sec : Nat → Prop) (r0 : Regs) (s : State)
    (hU : CardEntryU a0 a1 a2 a3 b0 b1 b2 b3 base pa pb ret lb img (userSide s))
    (hS : CardEntryS base pa pb s) (hEL : s.regs.PSTATE.EL = 0#2)
    (hLimbA : ∀ i, i < 32 → ∀ c, Translate.cfgAt s (pa + 8 + BitVec.ofNat 64 i) = some c →
      ∀ q u, Translate.okResult (Translate.translate c (Translate.memOf s)
        { fetch := false, read := true, write := false, aligned := true }
        (pa + 8 + BitVec.ofNat 64 i)) = some (q, u) → sec q.toNat)
    (hLimbB : ∀ i, i < 32 → ∀ c, Translate.cfgAt s (pb + 8 + BitVec.ofNat 64 i) = some c →
      ∀ q u, Translate.okResult (Translate.translate c (Translate.memOf s)
        { fetch := false, read := true, write := false, aligned := true }
        (pb + 8 + BitVec.ofNat 64 i)) = some (q, u) → sec q.toNat)
    (hCP : CodePAs base sec s)
    (hTab : TablesPublic (fun p => ¬ sec p)
      { s with regs := IsaWitness.ModelIface.Step.TwoRun.fetchInstrRegs s.regs none })
    (hpa : pa.toNat % 8 = 0) (hpb : pb.toNat % 8 = 0)
    (hQ : IsaWitness.ModelIface.Arch.Export.QuietPoll.QuietPend s.regs)
    (hW : WalkBase r0 s) :
    CardEntryC I hI (real := real) base pa pb sec s ∧ LtbScope base pa pb sec r0 0 s := by
  obtain ⟨hNV2, hGCS, hICNTR⟩ := hS.featOff
  have hA64 := hS.a64
  have htlb := hS.tlb
  have hC := entry_cardInv I hI hCL hS4 hP hClean hDraws a0 a1 a2 a3 b0 b1 b2 b3 base pa pb ret lb
    img s hU hS hEL
  have hpc := pc_eq hU hEL
  obtain ⟨hOff, hCtx, hnmi, htme, hbtt, hed⟩ := entry_regs I hI base pa pb s hC hS.os.software
  have hFR := entry_fetchReady I hI base pa pb sec s hC hpc hU.align hS.host.1 htlb hTab hCP
  have hX : ∃ a0 a1 a2 a3 b0 b1 b2 b3 : BitVec 64, XView base pa pb a0 a1 a2 a3 b0 b1 b2 b3 s := by
    obtain ⟨a0, a1, a2, a3, b0, b1, b2, b3, -, -, -, -, -, -, hX⟩ := hC
    exact ⟨a0, a1, a2, a3, b0, b1, b2, b3, hX⟩
  obtain ⟨c0, c1, c2, c3, d0, d1, d2, d3, hX⟩ := hX
  have hRA : ∀ i, i < 32 →
      (Translate.el0ReadByte? (seeReset s) (pa + 8 + BitVec.ofNat 64 i)).isSome ∧
      IsaWitness.Release.Export.ReadReadyView.NormalLeaf (seeReset s) (pa + 8 + BitVec.ofNat 64 i) :=
    fun i hi => by obtain ⟨e, hn⟩ := hX.2.2.1 i hi; exact ⟨by rw [e]; rfl, hn⟩
  have hRB : ∀ i, i < 32 →
      (Translate.el0ReadByte? (seeReset s) (pb + 8 + BitVec.ofNat 64 i)).isSome ∧
      IsaWitness.Release.Export.ReadReadyView.NormalLeaf (seeReset s) (pb + 8 + BitVec.ofNat 64 i) :=
    fun i hi => by obtain ⟨e, hn⟩ := hX.2.2.2.1 i hi; exact ⟨by rw [e]; rfl, hn⟩
  have hbt : s.regs.PSTATE.BTYPE = 0#2 := by
    have h := hU.btype
    simp only [userSide, OSWitness.Machine.userRegs, hEL] at h
    simpa using h
  have hreg := entry_regime I hI base pa pb s hC hS.host.1
  refine ⟨⟨hC, hCP, ⟨hreg, hNV2, hA64⟩, hpa, hpb⟩, ?_, entry_codeImage hU, hW, fun _ => ⟨hU.x0, hU.x1⟩,
    entry_limbPAs hRA hLimbA, entry_limbPAs hRB hLimbB, hOff, hCtx, hnmi, hQ, htme, hbtt, hed, hFR,
    ⟨hbt, hGCS⟩, hICNTR⟩
  rw [hpc]; simp

/-- The two operand read-PA sets determine the exact secret label at
one entry. With this label the descriptor condition follows from the
system fields. The client still has to establish physical code separation,
both alignments, quiet pending state, and a shared walk baseline. For two
runs, condA_pair below derives equality of the labels. -/
theorem condA_exact {a0 a1 a2 a3 b0 b1 b2 b3 base pa pb ret lb : BitVec 64}
    {img : Image} {r0 : Regs} {s : State}
    (hU : CardEntryU a0 a1 a2 a3 b0 b1 b2 b3 base pa pb ret lb img (userSide s))
    (hS : CardEntryS base pa pb s)
    (apart : ∀ j < 35, ∀ q, Translate.el0FetchPA? s (base + BitVec.ofNat 64 (4 * j)) = some q →
      ∀ n < 4, ∀ o, o = pa ∨ o = pb → ∀ i < 32,
        Translate.el0ReadPA? s (o + 8#64 + BitVec.ofNat 64 i) ≠ some (q + n))
    (hpa : pa.toNat % 8 = 0) (hpb : pb.toNat % 8 = 0)
    (hQ : IsaWitness.ModelIface.Arch.Export.QuietPoll.QuietPend s.regs)
    (hW : WalkBase r0 s) :
    CardEntryC I hI (real := real) base pa pb (EntryTransfer.operandPAs s pa pb) s ∧
      LtbScope base pa pb (EntryTransfer.operandPAs s pa pb) r0 0 s :=
  condA I hI hCL hS4 hP hClean hDraws _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hU hS hS.run.el0
    (EntryTransfer.operand_read (.inl rfl)) (EntryTransfer.operand_read (.inr rfl))
    ((EntryTransfer.code_exclusion s base pa pb).mpr apart)
    (EntryTransfer.operand_tables hS) hpa hpb hQ hW

/-- Construct both CT0 entries from ordinary card inputs. Only the first
entry needs a code/operand PA comparison. Public agreement and a common
walk baseline identify both labels and transport the comparison. -/
theorem condA_pair {a0 a1 a2 a3 b0 b1 b2 b3 a0' a1' a2' a3' b0' b1' b2' b3' : BitVec 64}
    {base pa pb ret ret' lb : BitVec 64} {img : Image} {r0 : Regs} {s t : State}
    (us : CardEntryU a0 a1 a2 a3 b0 b1 b2 b3 base pa pb ret lb img (userSide s))
    (ut : CardEntryU a0' a1' a2' a3' b0' b1' b2' b3' base pa pb ret' lb img (userSide t))
    (ss : CardEntryS base pa pb s) (st : CardEntryS base pa pb t)
    (code : CodePAs base (EntryTransfer.operandPAs s pa pb) s)
    (hpa : pa.toNat % 8 = 0) (hpb : pb.toNat % 8 = 0)
    (qs : IsaWitness.ModelIface.Arch.Export.QuietPoll.QuietPend s.regs)
    (qt : IsaWitness.ModelIface.Arch.Export.QuietPoll.QuietPend t.regs)
    (ws : WalkBase r0 s) (wt : WalkBase r0 t)
    (low : IsaWitness.Std.TwoRun.Low (ltbLab base pa pb (EntryTransfer.operandPAs s pa pb) r0 0).lab s t) :
    EntryTransfer.operandPAs t pa pb = EntryTransfer.operandPAs s pa pb ∧
    IsaWitness.Std.TwoRun.SLow (ltbLab base pa pb (EntryTransfer.operandPAs s pa pb) r0 0) s t ∧
    CardEntryC I hI (real := real) base pa pb (EntryTransfer.operandPAs s pa pb) s ∧
    CardEntryC I hI (real := real) base pa pb (EntryTransfer.operandPAs s pa pb) t := by
  obtain ⟨cs, scope⟩ := condA_exact I hI hCL hS4 hP hClean hDraws us ss
    ((EntryTransfer.code_exclusion _ _ _ _).mp code) hpa hpb qs ws
  have inv := entry_cardInv I hI hCL hS4 hP hClean hDraws _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    ut st st.run.el0
  have dt := (entry_regs I hI base pa pb t inv st.os.software).1
  obtain ⟨same, preserve⟩ := EntryTransfer.paired_layout ss ws wt scope.2.2.2.2.2.2.1 dt low
  have next := condA_exact I hI hCL hS4 hP hClean hDraws ut st
    ((EntryTransfer.code_exclusion _ _ _ _).mp (by rw [same]; exact preserve code)) hpa hpb qt wt
  rw [same] at next
  exact ⟨same, ⟨low, scope, next.2⟩, cs, next.1⟩

end Mid

end CertiFFI.Programs.Signer.Function.Card.LessThanBit.CT0EntryBridge
