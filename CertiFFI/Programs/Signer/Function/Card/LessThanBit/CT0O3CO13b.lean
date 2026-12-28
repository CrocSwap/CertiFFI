/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Card.LessThanBit.CT0Card
public import CertiFFI.Card.Rules.Release.TwoRun.CycleFetchPairHDE
public import CertiFFI.Card.Bridge.Release.Export.TwoRunSeeReset
public import CertiFFI.Card.Rules.Release.Export.CT0Frame
public import CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Step.CodeImage

/-!
# `LessThanBit.CT0O3CO13b`: discharges `O3CStmt` and `WalkRegsEqHDE` (`O13b`) for CT0 rev 6.5

* `o3c`: proves `O3CStmt` (`SLow (ltbM ... k) s s' → SLow (ltbS0 ... k) (seeReset s) (seeReset s')`).
* `walkRegsEqHDE_of_ltbCore`: `Agree (ltbPub k) s.regs s'.regs → WalkBaseM r0 s → WalkBaseM r0 s' →
  Debug.Off s → Debug.Off s' → WalkRegsEqHDE s.regs s'.regs`.
* `o13b_ltbS0`, `o13b_ltbS`, `o13b_ltbM`: `WalkRegsEqHDE` at `ltbS0`, `ltbS`, and `ltbM`.
-/

open IsaWitness.Release.TwoRun (edscr_hde_eq_of_debugOff_closed edscr_nonHalted_eq_of_debugOff_closed)
@[expose] public section
open CertiFFI.Card.Rules.Release.TwoRun
open Sail ArmFull IsaWitness.Std IsaWitness.ModelIface.Model IsaWitness.Std.Cycle
open IsaWitness.Std.UserView IsaWitness.Std.TwoRun IsaWitness.Release.TwoRun
open IsaWitness.ModelIface.Step.TwoRun.WalkCongr
namespace CertiFFI.Programs.Signer.Function.Card.LessThanBit
set_option autoImplicit false

/-! ## `WalkRegsEqHDE` from `Agree (ltbPub k)` + `WalkBaseM` + `Debug.Off` -/

private theorem mem_ltbPub_of_cyclePubE {k : Nat} {l : Loc}
    (hl : l ∈ cyclePubE) (hng : ∀ i, l ≠ .gpr i) : l ∈ ltbPub k :=
  List.mem_filter.mpr ⟨List.mem_append_left _ (IsaWitness.Release.TwoRun.cyclePub_sub_P _ hl),
    ltbKeep_of_ne hng⟩

private theorem mem_ltbPub_igp (k : Nat) : Loc.bBool .InGuardedPage ∈ ltbPub k :=
  List.mem_filter.mpr ⟨List.mem_append_right _ (List.mem_singleton_self _), by simp [ltbKeep]⟩

private theorem agree_pstate {pub : List Loc} {r₁ r₂ : Regs} (h : Agree pub r₁ r₂)
    {pf : PField} (hf : Loc.pstate pf ∈ pub) :
    pf.get r₁.PSTATE = pf.get r₂.PSTATE := by
  have hc := congrArg (fun r => pf.get r.PSTATE) (h _ hf)
  cases pf <;> simpa [Loc.copy, PField.get, PField.set] using hc

private theorem agree_b64 {pub : List Loc} {r₁ r₂ : Regs} (h : Agree pub r₁ r₂)
    {reg : Bank_BitVec_64} (hr : Loc.bBitVec_64 reg ∈ pub) :
    r₁.bank_BitVec_64 reg = r₂.bank_BitVec_64 reg := by
  have hc := congrArg (fun r => r.bank_BitVec_64 reg) (h _ hr)
  simpa [Loc.copy, RegMap.set] using hc

private theorem agree_b128 {pub : List Loc} {r₁ r₂ : Regs} (h : Agree pub r₁ r₂)
    {reg : Bank_BitVec_128} (hr : Loc.bBitVec_128 reg ∈ pub) :
    r₁.bank_BitVec_128 reg = r₂.bank_BitVec_128 reg := by
  have hc := congrArg (fun r => r.bank_BitVec_128 reg) (h _ hr)
  simpa [Loc.copy, RegMap.set] using hc

private theorem agree_b32 {pub : List Loc} {r₁ r₂ : Regs} (h : Agree pub r₁ r₂)
    {reg : Bank_BitVec_32} (hr : Loc.bBitVec_32 reg ∈ pub) :
    r₁.bank_BitVec_32 reg = r₂.bank_BitVec_32 reg := by
  have hc := congrArg (fun r => r.bank_BitVec_32 reg) (h _ hr)
  simpa [Loc.copy, RegMap.set] using hc

private theorem agree_b2 {pub : List Loc} {r₁ r₂ : Regs} (h : Agree pub r₁ r₂)
    {reg : Bank_BitVec_2} (hr : Loc.bBitVec_2 reg ∈ pub) :
    r₁.bank_BitVec_2 reg = r₂.bank_BitVec_2 reg := by
  have hc := congrArg (fun r => r.bank_BitVec_2 reg) (h _ hr)
  simpa [Loc.copy, RegMap.set] using hc

private theorem agree_bInt {pub : List Loc} {r₁ r₂ : Regs} (h : Agree pub r₁ r₂)
    {reg : Bank_Int} (hr : Loc.bInt reg ∈ pub) :
    r₁.bank_Int reg = r₂.bank_Int reg := by
  have hc := congrArg (fun r => r.bank_Int reg) (h _ hr)
  simpa [Loc.copy, RegMap.set] using hc

private theorem agree_bBool {pub : List Loc} {r₁ r₂ : Regs} (h : Agree pub r₁ r₂)
    {reg : Bank_Bool} (hr : Loc.bBool reg ∈ pub) :
    r₁.bank_Bool reg = r₂.bank_Bool reg := by
  have hc := congrArg (fun r => r.bank_Bool reg) (h _ hr)
  simpa [Loc.copy, RegMap.set] using hc

private theorem walkBank64_in_pub_or_off :
    ∀ reg : Bank_BitVec_64, inWalkBank64 reg = true →
      walkOff64 reg = true ∨ Loc.bBitVec_64 reg ∈ cyclePubE := by
  intro reg hreg
  cases reg <;> (try cases hreg) <;>
    first | exact Or.inl rfl | exact Or.inr (by decide)

private theorem publicPstate_eq_of_pinPS {p₁ p₂ : ProcState}
    (hpin : pinPS p₁ = pinPS p₂)
    (hbtype : p₁.BTYPE = p₂.BTYPE) (hel : p₁.EL = p₂.EL) (hit : p₁.IT = p₂.IT)
    (hss : p₁.SS = p₂.SS) (hnrw : p₁.nRW = p₂.nRW) :
    publicPstate p₁ = publicPstate p₂ := by
  cases p₁; cases p₂
  simp only [pinPS, ProcState.mk.injEq] at hpin
  simp only at hbtype hel hit hss hnrw
  simp only [publicPstate, ProcState.mk.injEq]
  simp_all

/-- Core `WalkRegsEqHDE` derivation from `Agree (ltbPub k)`, `WalkBaseM r0`, and `Debug.Off`. -/
theorem walkRegsEqHDE_of_ltbCore {r0 : Regs} {k : Nat} {s s' : State}
    (hAg : Agree (ltbPub k) s.regs s'.regs)
    (hW1 : WalkBaseM r0 s) (hW2 : WalkBaseM r0 s')
    (hD1 : Debug.Off s) (hD2 : Debug.Off s') :
    WalkRegsEqHDE s.regs s'.regs := by
  obtain ⟨hw64₁, hvt₁, hdp₁, hdo₁, hgic₁, hsp₁, hsv₁, hga₁, hgp₁, hd1, hs1, hr1, ht1, haes₁,
    hps₁⟩ := hW1
  obtain ⟨hw64₂, hvt₂, hdp₂, hdo₂, hgic₂, hsp₂, hsv₂, hga₂, hgp₂, hd2, hs2, hr2, ht2, haes₂,
    hps₂⟩ := hW2
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩,
    edscr_hde_eq_of_debugOff_closed hD1 hD2,
    edscr_nonHalted_eq_of_debugOff_closed hD1 hD2⟩
  · refine publicPstate_eq_of_pinPS (hps₁.trans hps₂.symm) ?_ ?_ ?_ ?_ ?_
    · exact agree_pstate (pf := .BTYPE) hAg
        (mem_ltbPub_of_cyclePubE (by decide) (fun _ h => by cases h))
    · exact agree_pstate (pf := .EL) hAg
        (mem_ltbPub_of_cyclePubE (by decide) (fun _ h => by cases h))
    · exact agree_pstate (pf := .IT) hAg
        (mem_ltbPub_of_cyclePubE (by decide) (fun _ h => by cases h))
    · exact agree_pstate (pf := .SS) hAg
        (mem_ltbPub_of_cyclePubE (by decide) (fun _ h => by cases h))
    · exact agree_pstate (pf := .nRW) hAg
        (mem_ltbPub_of_cyclePubE (by decide) (fun _ h => by cases h))
  · have hc := congrArg Regs.FeatureImpl
      (hAg (Loc.field .FeatureImpl) (mem_ltbPub_of_cyclePubE (by decide) (fun _ h => by cases h)))
    simpa [Loc.copy] using hc
  · have hc := congrArg Regs.VariantImplemented
      (hAg (Loc.field .VariantImplemented)
        (mem_ltbPub_of_cyclePubE (by decide) (fun _ h => by cases h)))
    simpa [Loc.copy] using hc
  · have hc := congrArg Regs.TSTATE
      (hAg (Loc.field .TSTATE) (mem_ltbPub_of_cyclePubE (by decide) (fun _ h => by cases h)))
    simpa [Loc.copy] using hc
  · intro reg hreg
    rcases walkBank64_in_pub_or_off reg hreg with hoff | hpub
    · exact (hw64₁ reg hoff).trans (hw64₂ reg hoff).symm
    · exact agree_b64 hAg (mem_ltbPub_of_cyclePubE hpub (fun _ h => by cases h))
  · intro reg hreg
    cases reg with
    | _VTTBR_EL2 => exact hvt₁.trans hvt₂.symm
    | _TTBR0_EL1 | _TTBR1_EL1 | _TTBR0_EL2 | TTBR1_EL2 =>
      exact agree_b128 hAg (mem_ltbPub_of_cyclePubE (by decide) (fun _ h => by cases h))
    | _ => cases hreg
  · intro reg hreg
    cases reg with
    | _EDSCR => simp [Register._EDSCR, Regs.ref_BitVec_32, RegMap.set]
    | _DBGPRCR =>
      simpa [Register._EDSCR, Regs.ref_BitVec_32, RegMap.set] using hdp₁.trans hdp₂.symm
    | _DBGOSDLR =>
      simpa [Register._EDSCR, Regs.ref_BitVec_32, RegMap.set] using hdo₁.trans hdo₂.symm
    | GICC_CTLR =>
      simpa [Register._EDSCR, Regs.ref_BitVec_32, RegMap.set] using hgic₁.trans hgic₂.symm
    | NSACR | _HCR | SCR =>
      simpa [Register._EDSCR, Regs.ref_BitVec_32, RegMap.set] using
        agree_b32 hAg (mem_ltbPub_of_cyclePubE (by decide) (fun _ h => by cases h))
    | _ => cases hreg
  · intro reg hreg
    cases reg with
    | __impdef_TG0 | __impdef_TG1 =>
      exact agree_b2 hAg (mem_ltbPub_of_cyclePubE (by decide) (fun _ h => by cases h))
    | _ => cases hreg
  · intro reg hreg
    cases reg with
    | __supported_pa_size | __block_bbm_implemented | SEE =>
      exact agree_bInt hAg (mem_ltbPub_of_cyclePubE (by decide) (fun _ h => by cases h))
    | _ => cases hreg
  · intro reg hreg
    cases reg with
    | __apply_effective_shareability => exact haes₁.trans haes₂.symm
    | InGuardedPage => exact agree_bBool hAg (mem_ltbPub_igp k)
    | __tlb_enabled | SPESampleInFlight =>
      exact agree_bBool hAg (mem_ltbPub_of_cyclePubE (by decide) (fun _ h => by cases h))
    | _ => cases hreg
  · intro reg hreg
    cases reg with
    | SPESampleCounterPending => exact hsp₁.trans hsp₂.symm
    | SPESampleCounterValid => exact hsv₁.trans hsv₂.symm
    | _ => cases hreg
  · intro reg hreg
    cases reg with
    | __GIC_Active => exact hga₁.trans hga₂.symm
    | __GIC_Pending => exact hgp₁.trans hgp₂.symm
  · intro reg hreg
    cases reg with
    | DBGEN => exact hd1.trans hd2.symm
    | SPIDEN => exact hs1.trans hs2.symm
    | RLPIDEN => exact hr1.trans hr2.symm
    | RTPIDEN => exact ht1.trans ht2.symm
    | _ => cases hreg

/-- `WalkRegsEqHDE` at `ltbS`. -/
theorem o13b_ltbS (base pa pb : BitVec 64) (sec : Nat → Prop) (r0 : Regs)
    {k : Nat} {s s' : State} (hs : SLow (ltbS base pa pb sec r0 k) s s') :
    WalkRegsEqHDE s.regs s'.regs :=
  walkRegsEqHDE_of_ltbCore hs.1.regs hs.2.1.1.1.2.1 hs.2.2.1.1.2.1
    hs.2.1.1.1.2.2.2.2.1 hs.2.2.1.1.2.2.2.2.1

/-- `WalkRegsEqHDE` at `ltbS0`. -/
theorem o13b_ltbS0 (base pa pb : BitVec 64) (sec : Nat → Prop) (r0 : Regs)
    {k : Nat} {s s' : State} (hs : SLow (ltbS0 base pa pb sec r0 k) s s') :
    WalkRegsEqHDE s.regs s'.regs :=
  walkRegsEqHDE_of_ltbCore hs.1.regs hs.2.1.1.1.1.2.1 hs.2.2.1.1.1.2.1
    hs.2.1.1.1.1.2.2.2.2.1 hs.2.2.1.1.1.2.2.2.2.1

/-! ## `O3CStmt`: `SLow (ltbM ... k) s s' → SLow (ltbS0 ... k) (seeReset s) (seeReset s')` -/

private theorem walkBaseM_of_walkBase {r0 : Regs} {s : State} (h : WalkBase r0 s) :
    WalkBaseM r0 s :=
  ⟨h.1, h.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.1,
   h.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.1,
   h.2.2.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
   h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩

private theorem run_x0_x1 (a0 a1 a2 a3 b0 b1 b2 b3 : BitVec 64) (g0 : Rs) :
    ∀ k < 33, (run a0 a1 a2 a3 b0 b1 b2 b3 g0 k).x0 = g0.x0 ∧
      (run a0 a1 a2 a3 b0 b1 b2 b3 g0 k).x1 = g0.x1
  | 0, _ => ⟨rfl, rfl⟩
  | k + 1, hk => by
    have ih := run_x0_x1 a0 a1 a2 a3 b0 b1 b2 b3 g0 k (by omega)
    have hstep : ∀ g : Rs,
        (step a0 a1 a2 a3 b0 b1 b2 b3 k g).x0 = g.x0 ∧
        (step a0 a1 a2 a3 b0 b1 b2 b3 k g).x1 = g.x1 := by
      intro g
      match k with
      | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9
      | 10 | 11 | 12 | 13 | 14 | 15 | 16 | 17 | 18 | 19
      | 20 | 21 | 22 | 23 | 24 | 25 | 26 | 27 | 28 | 29
      | 30 | 31 => exact ⟨rfl, rfl⟩
      | n + 32 => omega
    exact ⟨(hstep _).1.trans ih.1, (hstep _).2.trans ih.2⟩

private theorem withBankInt_eq (R : Regs) (B) (h : B = R.bank_Int) :
    { R with bank_Int := B } = R := by
  subst h; rfl

/-- `Agree` survives `seeReset` on both sides. Every case is closed by definitional reduction of
`Loc.copy` / `RegMap.set` (no `Loc.copy` equation lemma, no `RegMap` simp lemma: C-card, boss
D2450). -/
private theorem agree_seeReset {pub : List Loc} {s s' : State}
    (h : Agree pub s.regs s'.regs) : Agree pub (seeReset s).regs (seeReset s').regs := by
  intro l hl
  have h1 := h l hl
  have hc := congrArg (Register.SEE.set (-1)) h1
  cases l with
  | bInt k =>
    apply withBankInt_eq
    funext k'
    show (if k' = k then _ else _) = _
    by_cases hk' : k' = k
    · rw [ite_eq_left hk']
      subst hk'
      show (if k' = .SEE then _ else _) = (if k' = .SEE then _ else _)
      by_cases hk : k' = .SEE
      · rw [ite_eq_left hk, ite_eq_left hk]
      · rw [ite_eq_right hk, ite_eq_right hk]
        have h2 := congrArg (fun r : Regs => r.bank_Int k') h1
        change (if k' = k' then s.regs.bank_Int k' else _) = _ at h2
        rwa [ite_eq_left rfl] at h2
    · rw [ite_eq_right hk']
  | field f => cases f <;> exact hc
  | _ => exact hc

private theorem limbPAs_seeReset [IsaWitness.ModelIface.Step.StepFacts] {p : BitVec 64} {sec : Nat → Prop} {s : State}
    (h : LimbPAs p sec s) : LimbPAs p sec (seeReset s) := by
  intro i hi
  obtain ⟨hread, hnorm, hsec⟩ := h i hi
  have hcfgEq := cfgAt_seeReset s (p + 8 + BitVec.ofNat 64 i)
  refine ⟨?_, ?_, ?_⟩
  · rw [IsaWitness.Release.Export.SeeResetView.el0ReadByte?_seeReset]; exact hread
  · intro c hc
    exact hnorm c (hcfgEq.symm.trans hc)
  · intro c hc pa u hok
    exact hsec c (hcfgEq.symm.trans hc) pa u hok

private theorem ltbS0_of_ltbM
    {Q : ∀ {α : Type}, State → Call α → Prop} {V : Prog → Prop}
    (I : IsaWitness.Forms.Api.Instance Q V) (hI : I.data = IsaWitness.Forms.Export.data)
    [IsaWitness.Forms.Export.Inventory.MissingSysValid Q V]
    [IsaWitness.ModelIface.ModelFacts.ForArch]
    [IsaWitness.ModelIface.ModelFacts.Kit.Memory.Internal.Security.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.Facts.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.PropsWalk.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchWord.Facts]
    [IsaWitness.ModelIface.Step.StepFacts]
    [IsaWitness.ModelIface.Step.S3ExecSet.Facts]
    [IsaWitness.ModelIface.Step.S3ExecChain.Facts]
    [IsaWitness.ModelIface.Step.S3MemHelpers.Facts]
    [IsaWitness.ModelIface.Arch.S3Fetch.Facts]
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
    {real : Type} [SailReal real] [SailReal.Laws real]
    (base pa pb : BitVec 64) (sec : Nat → Prop) (r0 : Regs)
    {k : Nat} {s : State}
    (hs : (ltbM I hI (real := real) base pa pb sec r0 k).sinv s) :
    (ltbS0 base pa pb sec r0 k).sinv (seeReset s) := by
  by_cases hk0 : k = 0
  · subst hk0
    simp only [ltbM, ↓reduceIte] at hs
    obtain ⟨hScope, hEntry⟩ := hs
    obtain ⟨hPc, _, hWB, hG01, hLpa, hLpb, hDoff, hUctx, hNmi, hQpend, hTme, hBtt, hEdesr,
      hFR, hProf, hIcntr⟩ := hScope
    obtain ⟨⟨a0, a1, a2, a3, b0, b1, b2, b3, g0, _, _, _, _, ⟨_, ⟨c0, acc, H, _, _, _, _, _, _, _⟩⟩,
      hXV⟩, _, _, _, _⟩ := hEntry
    refine ⟨⟨⟨⟨hXV.1, walkBaseM_of_walkBase hWB, limbPAs_seeReset hLpa, limbPAs_seeReset hLpb,
      H.ready.cfg.debugOff, ⟨H.ready.el0, H.ready.aarch64, H.ready.noAArch32Above,
        H.ready.securityEncoding, H.ready.aa64el0, H.ready.census.pmuCounters⟩,
      hNmi, hQpend, hTme, hBtt, hEdesr, hProf, hIcntr, H.ready.cfg.cycleReady.emulatorOff⟩,
      fun _ => hG01 rfl⟩,
      ⟨hPc, rfl⟩⟩, fetchReady_seeSet (-1) hFR⟩
  · simp only [ltbM, hk0, ↓reduceIte] at hs
    obtain ⟨hPc, hCInv, hWBM, hQpend, hLpa, hLpb, hFR, _, hGcs, hIcntr, _⟩ := hs
    obtain ⟨a0, a1, a2, a3, b0, b1, b2, b3, g0, hx0, hx1, _, _,
      ⟨hTrk, ⟨c0, acc, H, _, _, _, _, _, _, hStartX⟩⟩, hXV⟩ := hCInv
    refine ⟨⟨⟨⟨hXV.1, hWBM, limbPAs_seeReset hLpa, limbPAs_seeReset hLpb,
      H.ready.cfg.debugOff, ⟨H.ready.el0, H.ready.aarch64, H.ready.noAArch32Above,
        H.ready.securityEncoding, H.ready.aa64el0, H.ready.census.pmuCounters⟩,
      H.intCfg.2.1, hQpend, H.syncCfg.2.1, H.hnoReset, H.ready.cfg.cycleReady.edesrZero,
      ⟨hStartX.2.2.2.2.2.2.2.2, hGcs⟩, hIcntr, H.ready.cfg.cycleReady.emulatorOff⟩,
      fun hk33 => ?_⟩,
      ⟨hPc, rfl⟩⟩, fetchReady_seeSet (-1) hFR⟩
    have h01 := run_x0_x1 a0 a1 a2 a3 b0 b1 b2 b3 g0 k hk33
    exact ⟨(congrArg Rs.x0 hTrk).trans (h01.1.trans hx0),
      (congrArg Rs.x1 hTrk).trans (h01.2.trans hx1)⟩

/-- Discharge of `O3CStmt` (`hsee` at the rev 6.5 chain labels `ltbM → ltbS0`). -/
theorem o3c
    {Q : ∀ {α : Type}, State → Call α → Prop} {V : Prog → Prop}
    (I : IsaWitness.Forms.Api.Instance Q V) (hI : I.data = IsaWitness.Forms.Export.data)
    [IsaWitness.Forms.Export.Inventory.MissingSysValid Q V]
    [IsaWitness.ModelIface.ModelFacts.ForArch]
    [IsaWitness.ModelIface.ModelFacts.Kit.Memory.Internal.Security.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.Facts.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.PropsWalk.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchWord.Facts]
    [IsaWitness.ModelIface.Step.StepFacts]
    [IsaWitness.ModelIface.Step.S3ExecSet.Facts]
    [IsaWitness.ModelIface.Step.S3ExecChain.Facts]
    [IsaWitness.ModelIface.Step.S3MemHelpers.Facts]
    [IsaWitness.ModelIface.Arch.S3Fetch.Facts]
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
    {real : Type} [SailReal real] [SailReal.Laws real]
    (base pa pb : BitVec 64) (sec : Nat → Prop) (r0 : Regs) :
    CT0Card.O3CStmt I hI (real := real) base pa pb sec r0 := by
  intro k _ s s' hs
  have hs1 := ltbS0_of_ltbM I hI base pa pb sec r0 hs.2.1
  have hs2 := ltbS0_of_ltbM I hI base pa pb sec r0 hs.2.2
  exact ⟨⟨agree_seeReset hs.1.regs, hs.1.choice, hs.1.occ, hs.1.mem,
    IsaWitness.Forms.TwoRun.profInv_noBti hs1.1.1.1.2.2.2.2.2.2.2.2.2.2.2.1,
    IsaWitness.Forms.TwoRun.profInv_noBti hs2.1.1.1.2.2.2.2.2.2.2.2.2.2.2.1⟩, hs1, hs2⟩

end CertiFFI.Programs.Signer.Function.Card.LessThanBit
