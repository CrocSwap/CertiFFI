/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Rules.Release.TwoRun.SecKeepDefs
public import IsaWitness.Release.Export.SvebCycleTaken
public import IsaWitness.Release.Export.SvebLeafFlags
public import IsaWitness.Release.Export.TwoRunSeeReset
public import CertiFFI.Card.Rules.Release.TwoRun.CycleFetchPairHDE
public import CertiFFI.Card.Rules.Release.Export.S3RebuildCfg
public import CertiFFI.Card.Rules.Release.Export.S3RebuildStart
public import IsaWitness.Release.Export.ReadReadyViewFacts

/-!
# `Release.TwoRun.SecKeep`: generic translation-PA, `IsaWitness.Release.TwoRun.FetchReady`, and `WalkRegsEqHDE` exports

Thin, card-independent exports for D2122 (`L-a`, `L-b`, `L-c`):
* **L-a** (`el0ReadPA_eq_of_taken2`, `el0FetchPA_eq_of_taken2`, `normalLeaf_of_taken2`,
  `el0ReadByte?_of_seeReset`): EL0 read/fetch PA and `NormalLeaf` preservation across two
  `TakenInv` hops keeping `cfgAt`.
* **L-b** (`fetchReady_of_s3Hyp_taken2`): `IsaWitness.Release.TwoRun.FetchReady pubMem` preservation across two `TakenInv`
  hops into a state carrying `S3HypFullG`, hiding `BookScope`, `SeeEq`, `cfgAt_fetchInstrRegs`,
  `security0`, `Debug.Off`/HDE, and `FetchTranslationOutcome`.
* **L-c** (`walkNonPub64`, `walkNonPubPS`, `WalkNonPubEq`, `walkRegsEqHDE_of_agree_debugOff`):
  generic `WalkRegsEqHDE` from `Agree pub` (covering non-GPR `cyclePubE` + `InGuardedPage`),
  `WalkNonPubEq`, and `Debug.Off`.
-/

open IsaWitness.Release.Export.S3RebuildCfg (rebuildLocs tc_sub)
open IsaWitness.Release.TwoRun (cfgAt_eq_of_walkRegsEqHDE_closed edscr_hde_eq_of_debugOff_closed edscr_hde_zero_of_debugOff_closed edscr_nonHalted_eq_of_debugOff_closed)
@[expose] public section
namespace CertiFFI.Card.Rules.Release.TwoRun
open IsaWitness.Release.TwoRun
open CertiFFI.Card.Rules.Std.Cycle
open Sail ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.ModelIface.Model IsaWitness.Std.Cycle IsaWitness.Std.UserView
open IsaWitness.Std.Cycle.Proof IsaWitness.Std.Release IsaWitness.Std.TwoRun
open IsaWitness.ModelIface.Step.TwoRun.WalkCongr
open CertiFFI.Card.Rules.Release.Export.S3RebuildCfg
set_option autoImplicit false

/-! ## L-a: PA and `NormalLeaf` preservation across two `TakenInv` hops -/

private theorem okResult_eq_some_alts {r : Translate.Result} {pa : Nat}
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

/-- Along two `TakenInv` hops keeping `cfgAt`, any `okResult` PA at the end equals any
`okResult` PA at the start. -/
theorem okResult_pa_eq_of_taken2
    {s1 s2 s3 : State} {va : BitVec 64} {c : Translate.Cfg} {acc : Translate.Access}
    {pa1 pa3 : Nat} {u1 u3 : Option Translate.LeafUpdate}
    (t1 : Cycle.TakenInv s1 s2) (t2 : Cycle.TakenInv s2 s3)
    (hc1 : Translate.cfgAt s1 va = some c) (hc2 : Translate.cfgAt s2 va = some c)
    (hok1 : Translate.okResult (Translate.translate c (Translate.memOf s1) acc va) =
      some (pa1, u1))
    (hok3 : Translate.okResult (Translate.translate c (Translate.memOf s3) acc va) =
      some (pa3, u3)) :
    pa3 = pa1 := by
  letI : IsaWitness.ModelIface.Step.StepFacts := IsaWitness.Std.SveV1.stepSupplier
  obtain ⟨attrs3, nG3, gp3, halts3⟩ := okResult_eq_some_alts hok3
  have hm3 : { outcome := .ok pa3 attrs3 nG3 gp3, update := u3 } ∈
      (Translate.translate c (Translate.memOf s3) acc va).alts := by
    rw [halts3]; exact List.mem_cons_self
  obtain ⟨alt2, hm2, hout2⟩ :=
    (IsaWitness.Std.Cycle.Proof.S3V2Surge.takenInv_translate' t2 hc2 acc).2
      _ hm3 pa3 attrs3 nG3 gp3 rfl
  obtain ⟨alt1, hm1, hout1⟩ :=
    (IsaWitness.Std.Cycle.Proof.S3V2Surge.takenInv_translate' t1 hc1 acc).2
      alt2 hm2 pa3 attrs3 nG3 gp3 hout2
  obtain ⟨attrs1, nG1, gp1, halts1⟩ := okResult_eq_some_alts hok1
  rw [halts1, List.mem_singleton] at hm1
  subst hm1
  cases hout1
  rfl

/-- An EL0-readable address at `s` keeps its exact read translation PA across two `TakenInv` hops
from `seeReset s` to `seeReset t` keeping `cfgAt`. -/
theorem el0ReadPA_eq_of_taken2
    {s sX t : State} {va : BitVec 64} {c : Translate.Cfg}
    {pa' : Nat} {u' : Option Translate.LeafUpdate}
    (t1 : Cycle.TakenInv (seeReset s) sX)
    (c1 : ∀ x, Translate.cfgAt sX x = Translate.cfgAt (seeReset s) x)
    (t2 : Cycle.TakenInv sX (seeReset t))
    (c2 : ∀ x, Translate.cfgAt (seeReset t) x = Translate.cfgAt (seeReset s) x)
    (hr : (Translate.el0ReadByte? s va).isSome)
    (hc : Translate.cfgAt t va = some c)
    (hok : Translate.okResult (Translate.translate c (Translate.memOf t)
      { fetch := false, read := true, write := false, aligned := true } va) = some (pa', u')) :
    ∃ u_s, Translate.cfgAt s va = some c ∧
      Translate.okResult (Translate.translate c (Translate.memOf s)
        { fetch := false, read := true, write := false, aligned := true } va) =
        some (pa', u_s) := by
  letI : IsaWitness.ModelIface.Step.StepFacts := IsaWitness.Std.SveV1.stepSupplier
  have hc_t0 : Translate.cfgAt (seeReset t) va = some c := by
    rwa [cfgAt_seeReset]
  have hc_s0 : Translate.cfgAt (seeReset s) va = some c := (c2 va).symm.trans hc_t0
  have hc_s : Translate.cfgAt s va = some c := by
    rwa [cfgAt_seeReset] at hc_s0
  have hc_x : Translate.cfgAt sX va = some c := (c1 va).trans hc_s0
  rcases hok_s : Translate.okResult (Translate.translate c (Translate.memOf (seeReset s))
      { fetch := false, read := true, write := false, aligned := true } va) with _ | ⟨pa_s, u_s⟩
  · unfold Translate.el0ReadByte? at hr
    have hok_s' : Translate.okResult (Translate.translate c (Translate.memOf s)
        { fetch := false, read := true, write := false, aligned := true } va) = none := hok_s
    simp [hc_s, hok_s'] at hr
  have hpa : pa' = pa_s := okResult_pa_eq_of_taken2 t1 t2 hc_s0 hc_x hok_s hok
  subst hpa
  exact ⟨u_s, hc_s, hok_s⟩

/-- An EL0-fetchable address at `seeReset s` keeps its exact fetch translation PA across two
`TakenInv` hops from `seeReset s` to `seeReset t` keeping `cfgAt`. -/
theorem el0FetchPA_eq_of_taken2
    {s sX t : State} {va : BitVec 64} {c : Translate.Cfg}
    {pa' : Nat} {u' : Option Translate.LeafUpdate}
    (t1 : Cycle.TakenInv (seeReset s) sX)
    (c1 : ∀ x, Translate.cfgAt sX x = Translate.cfgAt (seeReset s) x)
    (t2 : Cycle.TakenInv sX (seeReset t))
    (c2 : ∀ x, Translate.cfgAt (seeReset t) x = Translate.cfgAt (seeReset s) x)
    (hf : (Translate.el0FetchPA? (seeReset s) va).isSome)
    (hc : Translate.cfgAt t va = some c)
    (hok : Translate.okResult (Translate.translate c (Translate.memOf t)
      { fetch := true, read := false, write := false, aligned := true } va) = some (pa', u')) :
    ∃ u_s, Translate.cfgAt s va = some c ∧
      Translate.okResult (Translate.translate c (Translate.memOf s)
        { fetch := true, read := false, write := false, aligned := true } va) =
        some (pa', u_s) := by
  letI : IsaWitness.ModelIface.Step.StepFacts := IsaWitness.Std.SveV1.stepSupplier
  have hc_t0 : Translate.cfgAt (seeReset t) va = some c := by
    rwa [cfgAt_seeReset]
  have hc_s0 : Translate.cfgAt (seeReset s) va = some c := (c2 va).symm.trans hc_t0
  have hc_s : Translate.cfgAt s va = some c := by
    rwa [cfgAt_seeReset] at hc_s0
  have hc_x : Translate.cfgAt sX va = some c := (c1 va).trans hc_s0
  rcases hok_s : Translate.okResult (Translate.translate c (Translate.memOf (seeReset s))
      { fetch := true, read := false, write := false, aligned := true } va) with _ | ⟨pa_s, u_s⟩
  · unfold Translate.el0FetchPA? at hf
    simp [hc_s0, hok_s] at hf
  have hpa : pa' = pa_s := okResult_pa_eq_of_taken2 t1 t2 hc_s0 hc_x hok_s hok
  subst hpa
  exact ⟨u_s, hc_s, hok_s⟩

/-- `NormalLeaf` is preserved from `s` to `t` across two `TakenInv` hops from `seeReset s` to
`seeReset t` keeping `cfgAt`. -/
theorem normalLeaf_of_taken2
    {s sX t : State} {va : BitVec 64}
    (t1 : Cycle.TakenInv (seeReset s) sX)
    (c1 : ∀ x, Translate.cfgAt sX x = Translate.cfgAt (seeReset s) x)
    (t2 : Cycle.TakenInv sX (seeReset t))
    (c2 : ∀ x, Translate.cfgAt (seeReset t) x = Translate.cfgAt (seeReset s) x)
    (hn : IsaWitness.Release.Export.ReadReadyView.NormalLeaf s va) :
    IsaWitness.Release.Export.ReadReadyView.NormalLeaf t va := by
  letI : IsaWitness.ModelIface.Step.StepFacts := IsaWitness.Std.SveV1.stepSupplier
  have c2' : ∀ x, Translate.cfgAt (seeReset t) x = Translate.cfgAt sX x :=
    fun x => (c2 x).trans (c1 x).symm
  have hn0 : IsaWitness.Release.Export.ReadReadyView.NormalLeaf (seeReset s) va := by
    intro c hc level a d tp hlf
    have hc' : Translate.cfgAt s va = some c := by
      rwa [cfgAt_seeReset] at hc
    exact hn c hc' level a d tp hlf
  have hn_t0 := IsaWitness.Release.Export.SvebLeafFlags.normalLeaf_of_taken t2 c2'
    (IsaWitness.Release.Export.SvebLeafFlags.normalLeaf_of_taken t1 c1 hn0)
  intro c hc level a d tp hlf
  have hc' : Translate.cfgAt (seeReset t) va = some c := by
    rwa [cfgAt_seeReset]
  exact hn_t0 c hc' level a d tp hlf

/-- Drop `seeReset` on `(el0ReadByte? (seeReset t) va).isSome`. -/
theorem el0ReadByte?_of_seeReset
    {t : State} {va : BitVec 64}
    (h : (Translate.el0ReadByte? (seeReset t) va).isSome) :
    (Translate.el0ReadByte? t va).isSome := by
  letI : IsaWitness.ModelIface.Step.StepFacts := IsaWitness.Std.SveV1.stepSupplier
  unfold Translate.el0ReadByte? at h ⊢
  rwa [cfgAt_seeReset] at h

/-! ## L-b: `IsaWitness.Release.TwoRun.FetchReady pubMem` across two `TakenInv` hops + `S3HypFullG` -/

private theorem walkRegsEq_fetchInstrRegs_none (r : Regs) :
    WalkRegsEq r (IsaWitness.ModelIface.Step.TwoRun.fetchInstrRegs r none) := by
  refine ⟨rfl, rfl, rfl, rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl,
    fun _ _ => rfl, ?_, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩
  intro reg hreg
  have hne : reg ≠ .__InstructionStep := by
    intro h; subst h; exact absurd hreg (by decide)
  simp [IsaWitness.ModelIface.Step.TwoRun.fetchInstrRegs, Register.__InstructionStep,
    Register.BTypeCompatible, Regs.ref_Bool, hne]

private theorem cfgAt_fetchInstrRegs [IsaWitness.ModelIface.Step.StepFacts]
    (s : State) (va : BitVec 64) :
    Translate.cfgAt { s with regs := IsaWitness.ModelIface.Step.TwoRun.fetchInstrRegs s.regs none }
      va = Translate.cfgAt s va :=
  (cfgAt_eq_of_walkRegsEqHDE_closed
    (walkRegsEqHDE_of_walkRegsEq (walkRegsEq_fetchInstrRegs_none s.regs)) va).symm

private theorem inScope_fetchInstrRegs_none [IsaWitness.ModelIface.Step.StepFacts]
    {s : State} {va : BitVec 64} {acc : AccessDescriptor} {c : Translate.Cfg}
    (hI : Translate.InScope s va acc c) :
    Translate.InScope
      { s with regs := IsaWitness.ModelIface.Step.TwoRun.fetchInstrRegs s.regs none } va acc c := by
  have hs : SamePub (fun _ => True) s
      { s with regs := IsaWitness.ModelIface.Step.TwoRun.fetchInstrRegs s.regs none } :=
    samePub_of_sameNonReg ⟨walkRegsEq_fetchInstrRegs_none s.regs, rfl⟩
  have hrv := fun {α : Type} {m : SailM α} (hm : WalkCongr m) => runVal_eq_of_walkCongr hm hs
  refine {
    cfg := (cfgAt_fetchInstrRegs s va).trans hI.cfg
    el0 := hI.el0
    nonsecure := hI.nonsecure
    kind := hI.kind
    plain := hI.plain
    s1on := (hrv (WalkCongrLeaf.ArmFull.Functions.AArch64_S1Enabled c.regime
      acc.acctype)).symm.trans hI.s1on
    execEL0 := hI.execEL0
    aarch64 := hI.aarch64
    aa64el0 := hI.aa64el0
    noA32 := hI.noA32
    curSS := (hrv (WalkCongrLeaf.ArmFull.Functions.CurrentSecurityState ())).symm.trans hI.curSS
    noSPE := hI.noSPE
    debugQuiet := by
      have hg := hrv (WalkCongrLeaf.ArmFull.Functions.AArch64_GenerateDebugExceptions ())
      have hh := hrv (WalkCongrLeaf.ArmFull.Functions.HaltOnBreakpointOrWatchpoint ())
      rw [← hg, ← hh]; exact hI.debugQuiet
    descMem := hI.descMem
  }

/-- `IsaWitness.Release.TwoRun.FetchReady pubMem` is preserved from `s` to `t` across two `TakenInv` hops keeping `cfgAt`,
given `S3HypFullG` at `seeReset t`, `rebuildLocs` agreement, feature/regime preservation, PC
alignment, fetchability at `t._PC`, and publicity of the fetched PA bytes. -/
theorem fetchReady_of_s3Hyp_taken2
    {canon inv : InventoryWitnesses} {pubMem : Nat → Prop}
    {s sX t : State} {c20 : Translate.Cfg} {acc20 : AccessDescriptor}
    (hFR : IsaWitness.Release.TwoRun.FetchReady pubMem s)
    (t1 : Cycle.TakenInv (seeReset s) sX)
    (c1 : ∀ x, Translate.cfgAt sX x = Translate.cfgAt (seeReset s) x)
    (t2 : Cycle.TakenInv sX (seeReset t))
    (c2 : ∀ x, Translate.cfgAt (seeReset t) x = Translate.cfgAt (seeReset s) x)
    (hAg : Agree rebuildLocs (seeReset s).regs (seeReset t).regs)
    (hfeat : ∀ f, featureAt t.regs f = featureAt s.regs f)
    (hreg : Translate.runVal (TranslationRegime EL0) t =
      Translate.runVal (TranslationRegime EL0) s)
    (hAl : t.regs._PC.toNat % 4 = 0)
    (H2 : S3HypFullG canon inv (seeReset t) c20 acc20)
    (hfp : (Translate.el0FetchPA? (seeReset t) (seeReset t).regs._PC).isSome)
    (hpub : ∀ c, Translate.cfgAt t t.regs._PC = some c →
      ∀ pa u, Translate.okResult (Translate.translate c (Translate.memOf t)
        fetchAccess t.regs._PC) = some (pa, u) →
      ∀ i < 4, pubMem (pa + i)) :
    IsaWitness.Release.TwoRun.FetchReady pubMem t := by
  letI : IsaWitness.ModelIface.Step.StepFacts := IsaWitness.Std.SveV1.stepSupplier
  have htlb : Register.__tlb_enabled.get t.regs = false := by
    have h := congrArg (fun q : Regs => Register.__tlb_enabled.get q)
      (hAg (.bBool .__tlb_enabled) (tc_sub (.bBool .__tlb_enabled) (by decide +kernel)))
    simp only [Loc.copy, Register.__tlb_enabled, Regs.ref_Bool, seeReset] at h
    exact h.symm.trans hFR.tlbOff
  have hI_tr : Translate.InScope (seeReset t) (seeReset t).regs._PC acc20 c20 := by
    rcases H2.tr with ⟨hs, _, _⟩ | ⟨_, _, hs, _⟩ <;> exact hs
  have hI_t : Translate.InScope t t.regs._PC acc20 c20 :=
    IsaWitness.ModelIface.Step.TwoRun.SeeIndep.inScope_seeEq
      (IsaWitness.ModelIface.Step.TwoRun.SeeIndep.seeEq_symm
        (IsaWitness.ModelIface.Step.TwoRun.SeeIndep.seeEq_seeReset t)) hI_tr
  refine {
    aligned := hAl
    a64 := H2.ready.aarch64
    legal := H2.hnoIllegal
    el0 := H2.ready.el0
    no32 := H2.ready.noAArch32Above
    secValid := H2.ready.securityEncoding
    nonSecure := by
      obtain ⟨hrme, hel3, hns1⟩ := H2.nonSecure
      have hrme' : featureAt t.regs .FEAT_RME = false := hrme
      have hel3' : Regime.haveEL t.regs EL3 = true := hel3
      have hns1' : _get_SCR_EL3_Type_NS (Register.SCR_EL3.get t.regs) = 1#1 := hns1
      simp [IsaWitness.Std.Mem.security0, hrme', hel3']; exact hns1'
    ssOff := H2.ready.cfg.debugOff.mdscr.1
    mdeOff := H2.ready.cfg.debugOff.mdscr.2
    hdeOff := by
      have h := edscr_hde_zero_of_debugOff_closed H2.ready.cfg.debugOff
      exact h
    tlbOff := htlb
    rmeOff := by rw [hfeat]; exact hFR.rmeOff
    lse2On := by rw [hfeat]; exact hFR.lse2On
    tables := by
      intro va c acc hc_t a ha i hi
      have hc_t1 : Translate.cfgAt t va = some c := by
        rwa [cfgAt_fetchInstrRegs] at hc_t
      have hc_t0 : Translate.cfgAt (seeReset t) va = some c := by
        rwa [cfgAt_seeReset]
      have hc_s0 : Translate.cfgAt (seeReset s) va = some c := (c2 va).symm.trans hc_t0
      have hc_x : Translate.cfgAt sX va = some c := (c1 va).trans hc_s0
      have hc_s : Translate.cfgAt s va = some c := by
        rwa [cfgAt_seeReset] at hc_s0
      have hc_sN : Translate.cfgAt
          { s with regs := IsaWitness.ModelIface.Step.TwoRun.fetchInstrRegs s.regs none } va =
          some c := (cfgAt_fetchInstrRegs s va).trans hc_s
      have ha' : a ∈ (Translate.translate c (Translate.memOf (seeReset t)) acc va).reads := ha
      rw [IsaWitness.Release.Export.SvebCycleTaken.reads_of_taken t2 hc_x acc,
          IsaWitness.Release.Export.SvebCycleTaken.reads_of_taken t1 hc_s0 acc] at ha'
      exact hFR.tables va c acc hc_sN a ha' i hi
    inScope := by
      have hacc_t : ifetchAcc t = some acc20 := by
        have := H2.hacc
        rwa [ifetchAcc_seeReset] at this
      have hacc_eq : Translate.accessOf acc20 true = fetchAccess :=
        IsaWitness.ModelIface.Arch.S3Fetch.Facts.ifetchAcc_access H2.hacc
      have hty : acc20.acctype = .AccessType_IFETCH := by
        have h := congrArg Translate.Access.fetch hacc_eq
        simp only [Translate.accessOf, fetchAccess] at h
        cases hacc_t2 : acc20.acctype <;> rw [hacc_t2] at h <;>
          first | rfl | exact absurd h (by decide)
      have hI_tN : Translate.InScope
          { t with regs := IsaWitness.ModelIface.Step.TwoRun.fetchInstrRegs t.regs none }
          t.regs._PC acc20 c20 := inScope_fetchInstrRegs_none hI_t
      have hreg20 : c20.regime = .Regime_EL20 := by
        have hEL_s : Translate.runVal (TranslationRegime EL0) s = some .Regime_EL20 := by
          obtain ⟨_, cS0, _, _, _, _, hrg, hIS0, _, _⟩ := hFR.inScope
          have hcs0 : Translate.cfgAt s s.regs._PC = some cS0 := by
            have := hIS0.cfg; rwa [cfgAt_fetchInstrRegs] at this
          obtain ⟨_, hfc⟩ := IsaWitness.Std.Translate.Proof.cfgAt_facts hcs0
          rw [← hrg, hfc.regime]
        have hEL_t : Translate.runVal (TranslationRegime EL0) t = some .Regime_EL20 :=
          hreg.trans hEL_s
        have hc_t0 : Translate.cfgAt t t.regs._PC = some c20 := hI_t.cfg
        obtain ⟨_, hfc⟩ := IsaWitness.Std.Translate.Proof.cfgAt_facts hc_t0
        have h1 := hfc.regime
        rw [hEL_t] at h1
        exact Option.some.inj h1.symm
      have hc20_sr : Translate.cfgAt (seeReset t) (seeReset t).regs._PC = some c20 := hI_tr.cfg
      rcases hok : Translate.okResult (Translate.translate c20 (Translate.memOf t)
          fetchAccess t.regs._PC) with _ | ⟨pa2, upd2⟩
      · unfold Translate.el0FetchPA? at hfp
        simp [hc20_sr] at hfp
        change ((Translate.okResult (Translate.translate c20 (Translate.memOf t)
          fetchAccess t.regs._PC)).bind _).isSome = true at hfp
        rw [hok] at hfp; simp at hfp
      have hmapped : ∀ alt ∈ (Translate.translate c20 (Translate.memOf (seeReset t))
          (Translate.accessOf acc20 true) (seeReset t).regs._PC).alts,
          ∃ pa a g p, alt.outcome = .ok pa a g p ∧
            (∀ i < 4, Translate.isMMIO (pa + i) = false) ∧ pa + 4 < 2 ^ 56 ∧
            (∀ i < 4, ((Translate.applyUpdate c20.ee (seeReset t).mem alt.update).get?
              (pa + i)).isSome) := by
        rcases H2.tr with ⟨_, _, hAll⟩ | ⟨fk, lv, _, _, hFault⟩
        · exact hAll
        · exfalso
          obtain ⟨attrs, nG, gp, halts⟩ := okResult_eq_some_alts hok
          have hm : { outcome := .ok pa2 attrs nG gp, update := upd2 } ∈
              (Translate.translate c20 (Translate.memOf (seeReset t))
                (Translate.accessOf acc20 true) (seeReset t).regs._PC).alts := by
            rw [hacc_eq]; show _ ∈ (Translate.translate c20 (Translate.memOf t)
              fetchAccess t.regs._PC).alts; rw [halts]; exact List.mem_cons_self
          have hf := hFault _ hm
          cases hf
      obtain ⟨attrs, nG, gp, halts⟩ := okResult_eq_some_alts hok
      have hm : { outcome := .ok pa2 attrs nG gp, update := upd2 } ∈
          (Translate.translate c20 (Translate.memOf (seeReset t))
            (Translate.accessOf acc20 true) (seeReset t).regs._PC).alts := by
        rw [hacc_eq]; show _ ∈ (Translate.translate c20 (Translate.memOf t)
          fetchAccess t.regs._PC).alts; rw [halts]; exact List.mem_cons_self
      obtain ⟨pa2', _, _, _, hout2, hmmio, _, hback⟩ := hmapped _ hm
      cases hout2
      have hpub2 : ∀ i < 4, pubMem (pa2 + i) := hpub c20 hI_t.cfg pa2 upd2 hok
      exact ⟨acc20, c20, pa2, upd2, hacc_t, hty, hreg20, hI_tN, hok, fun i hi =>
        ⟨hmmio i hi, hpub2 i hi, hback i hi⟩⟩
  }

/-! ## L-c: generic `WalkRegsEqHDE` from `Agree pub` + `WalkNonPubEq` + `Debug.Off` -/

private theorem walkBank64_in_pub_or_nonPub :
    ∀ reg : Bank_BitVec_64, inWalkBank64 reg = true →
      walkNonPub64 reg = true ∨ Loc.bBitVec_64 reg ∈ cyclePubE := by
  intro reg hreg
  cases reg <;> (try cases hreg) <;>
    first | exact Or.inl rfl | exact Or.inr (by decide)

theorem WalkNonPubEq.symm {r₁ r₂ : Regs} (h : WalkNonPubEq r₁ r₂) : WalkNonPubEq r₂ r₁ :=
  ⟨fun reg hr => (h.b64 reg hr).symm, h.vttbr.symm, h.dbgprcr.symm, h.dbgosdlr.symm, h.gicc.symm,
   h.spePend.symm, h.speVal.symm, h.gicAct.symm, h.gicPend.symm, h.dbgen.symm, h.spiden.symm,
   h.rlpiden.symm, h.rtpiden.symm, h.aes.symm, h.ps.symm⟩

theorem WalkNonPubEq.trans {r₁ r₂ r₃ : Regs} (h₁ : WalkNonPubEq r₁ r₂)
    (h₂ : WalkNonPubEq r₂ r₃) : WalkNonPubEq r₁ r₃ :=
  ⟨fun reg hr => (h₁.b64 reg hr).trans (h₂.b64 reg hr), h₁.vttbr.trans h₂.vttbr,
   h₁.dbgprcr.trans h₂.dbgprcr, h₁.dbgosdlr.trans h₂.dbgosdlr, h₁.gicc.trans h₂.gicc,
   h₁.spePend.trans h₂.spePend, h₁.speVal.trans h₂.speVal, h₁.gicAct.trans h₂.gicAct,
   h₁.gicPend.trans h₂.gicPend, h₁.dbgen.trans h₂.dbgen, h₁.spiden.trans h₂.spiden,
   h₁.rlpiden.trans h₂.rlpiden, h₁.rtpiden.trans h₂.rtpiden, h₁.aes.trans h₂.aes,
   h₁.ps.trans h₂.ps⟩

theorem WalkNonPubEq.of_base {r0 r₁ r₂ : Regs} (h₁ : WalkNonPubEq r0 r₁)
    (h₂ : WalkNonPubEq r0 r₂) : WalkNonPubEq r₁ r₂ :=
  h₁.symm.trans h₂

private theorem agree_pstate' {pub : List Loc} {r₁ r₂ : Regs} (h : Agree pub r₁ r₂)
    {pf : PField} (hf : Loc.pstate pf ∈ pub) :
    pf.get r₁.PSTATE = pf.get r₂.PSTATE := by
  have hc := congrArg (fun r => pf.get r.PSTATE) (h _ hf)
  cases pf <;> simpa [Loc.copy, PField.get, PField.set] using hc

private theorem agree_b64' {pub : List Loc} {r₁ r₂ : Regs} (h : Agree pub r₁ r₂)
    {reg : Bank_BitVec_64} (hr : Loc.bBitVec_64 reg ∈ pub) :
    r₁.bank_BitVec_64 reg = r₂.bank_BitVec_64 reg := by
  have hc := congrArg (fun r => r.bank_BitVec_64 reg) (h _ hr)
  simpa [Loc.copy, RegMap.set] using hc

private theorem agree_b128' {pub : List Loc} {r₁ r₂ : Regs} (h : Agree pub r₁ r₂)
    {reg : Bank_BitVec_128} (hr : Loc.bBitVec_128 reg ∈ pub) :
    r₁.bank_BitVec_128 reg = r₂.bank_BitVec_128 reg := by
  have hc := congrArg (fun r => r.bank_BitVec_128 reg) (h _ hr)
  simpa [Loc.copy, RegMap.set] using hc

private theorem agree_b32' {pub : List Loc} {r₁ r₂ : Regs} (h : Agree pub r₁ r₂)
    {reg : Bank_BitVec_32} (hr : Loc.bBitVec_32 reg ∈ pub) :
    r₁.bank_BitVec_32 reg = r₂.bank_BitVec_32 reg := by
  have hc := congrArg (fun r => r.bank_BitVec_32 reg) (h _ hr)
  simpa [Loc.copy, RegMap.set] using hc

private theorem agree_b2' {pub : List Loc} {r₁ r₂ : Regs} (h : Agree pub r₁ r₂)
    {reg : Bank_BitVec_2} (hr : Loc.bBitVec_2 reg ∈ pub) :
    r₁.bank_BitVec_2 reg = r₂.bank_BitVec_2 reg := by
  have hc := congrArg (fun r => r.bank_BitVec_2 reg) (h _ hr)
  simpa [Loc.copy, RegMap.set] using hc

private theorem agree_bInt' {pub : List Loc} {r₁ r₂ : Regs} (h : Agree pub r₁ r₂)
    {reg : Bank_Int} (hr : Loc.bInt reg ∈ pub) :
    r₁.bank_Int reg = r₂.bank_Int reg := by
  have hc := congrArg (fun r => r.bank_Int reg) (h _ hr)
  simpa [Loc.copy, RegMap.set] using hc

private theorem agree_bBool' {pub : List Loc} {r₁ r₂ : Regs} (h : Agree pub r₁ r₂)
    {reg : Bank_Bool} (hr : Loc.bBool reg ∈ pub) :
    r₁.bank_Bool reg = r₂.bank_Bool reg := by
  have hc := congrArg (fun r => r.bank_Bool reg) (h _ hr)
  simpa [Loc.copy, RegMap.set] using hc

private theorem publicPstate_eq_of_walkNonPubPS {p₁ p₂ : ProcState}
    (hpin : walkNonPubPS p₁ = walkNonPubPS p₂)
    (hbtype : p₁.BTYPE = p₂.BTYPE) (hel : p₁.EL = p₂.EL) (hit : p₁.IT = p₂.IT)
    (hss : p₁.SS = p₂.SS) (hnrw : p₁.nRW = p₂.nRW) :
    publicPstate p₁ = publicPstate p₂ := by
  cases p₁; cases p₂
  simp only [walkNonPubPS, ProcState.mk.injEq] at hpin
  simp only at hbtype hel hit hss hnrw
  simp only [publicPstate, ProcState.mk.injEq]
  simp_all

/-- Generic `WalkRegsEqHDE` from public-set agreement (covering non-GPR `cyclePubE` and
`InGuardedPage`), `WalkNonPubEq`, and `Debug.Off`. -/
theorem walkRegsEqHDE_of_agree_debugOff
    {pub : List Loc} {s s' : State}
    (hAg : Agree pub s.regs s'.regs)
    (hsub : ∀ l ∈ cyclePubE, (∀ i, l ≠ .gpr i) → l ∈ pub)
    (higp : Loc.bBool .InGuardedPage ∈ pub)
    (hW : WalkNonPubEq s.regs s'.regs)
    (hD1 : Debug.Off s) (hD2 : Debug.Off s') :
    WalkRegsEqHDE s.regs s'.regs := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩,
    edscr_hde_eq_of_debugOff_closed hD1 hD2,
    edscr_nonHalted_eq_of_debugOff_closed hD1 hD2⟩
  · refine publicPstate_eq_of_walkNonPubPS hW.ps ?_ ?_ ?_ ?_ ?_
    · exact agree_pstate' (pf := .BTYPE) hAg (hsub _ (by decide) (fun _ h => by cases h))
    · exact agree_pstate' (pf := .EL) hAg (hsub _ (by decide) (fun _ h => by cases h))
    · exact agree_pstate' (pf := .IT) hAg (hsub _ (by decide) (fun _ h => by cases h))
    · exact agree_pstate' (pf := .SS) hAg (hsub _ (by decide) (fun _ h => by cases h))
    · exact agree_pstate' (pf := .nRW) hAg (hsub _ (by decide) (fun _ h => by cases h))
  · have hc := congrArg Regs.FeatureImpl
      (hAg (Loc.field .FeatureImpl) (hsub _ (by decide) (fun _ h => by cases h)))
    simpa [Loc.copy] using hc
  · have hc := congrArg Regs.VariantImplemented
      (hAg (Loc.field .VariantImplemented) (hsub _ (by decide) (fun _ h => by cases h)))
    simpa [Loc.copy] using hc
  · have hc := congrArg Regs.TSTATE
      (hAg (Loc.field .TSTATE) (hsub _ (by decide) (fun _ h => by cases h)))
    simpa [Loc.copy] using hc
  · intro reg hreg
    rcases walkBank64_in_pub_or_nonPub reg hreg with hnp | hmem
    · exact hW.b64 reg hnp
    · exact agree_b64' hAg (hsub _ hmem (fun _ h => by cases h))
  · intro reg hreg
    cases reg with
    | _VTTBR_EL2 => exact hW.vttbr
    | _TTBR0_EL1 | _TTBR1_EL1 | _TTBR0_EL2 | TTBR1_EL2 =>
      exact agree_b128' hAg (hsub _ (by decide) (fun _ h => by cases h))
    | _ => cases hreg
  · intro reg hreg
    cases reg with
    | _EDSCR => simp [Register._EDSCR, Regs.ref_BitVec_32, RegMap.set]
    | _DBGPRCR => simpa [Register._EDSCR, Regs.ref_BitVec_32, RegMap.set] using hW.dbgprcr
    | _DBGOSDLR => simpa [Register._EDSCR, Regs.ref_BitVec_32, RegMap.set] using hW.dbgosdlr
    | GICC_CTLR => simpa [Register._EDSCR, Regs.ref_BitVec_32, RegMap.set] using hW.gicc
    | NSACR | _HCR | SCR =>
      simpa [Register._EDSCR, Regs.ref_BitVec_32, RegMap.set] using
        agree_b32' hAg (hsub _ (by decide) (fun _ h => by cases h))
    | _ => cases hreg
  · intro reg hreg
    cases reg with
    | __impdef_TG0 | __impdef_TG1 =>
      exact agree_b2' hAg (hsub _ (by decide) (fun _ h => by cases h))
    | _ => cases hreg
  · intro reg hreg
    cases reg with
    | __supported_pa_size | __block_bbm_implemented | SEE =>
      exact agree_bInt' hAg (hsub _ (by decide) (fun _ h => by cases h))
    | _ => cases hreg
  · intro reg hreg
    cases reg with
    | __apply_effective_shareability => exact hW.aes
    | InGuardedPage => exact agree_bBool' hAg higp
    | __tlb_enabled | SPESampleInFlight =>
      exact agree_bBool' hAg (hsub _ (by decide) (fun _ h => by cases h))
    | _ => cases hreg
  · intro reg hreg
    cases reg with
    | SPESampleCounterPending => exact hW.spePend
    | SPESampleCounterValid => exact hW.speVal
    | _ => cases hreg
  · intro reg hreg
    cases reg with
    | __GIC_Active => exact hW.gicAct
    | __GIC_Pending => exact hW.gicPend
  · intro reg hreg
    cases reg with
    | DBGEN => exact hW.dbgen
    | SPIDEN => exact hW.spiden
    | RLPIDEN => exact hW.rlpiden
    | RTPIDEN => exact hW.rtpiden
    | _ => cases hreg

end CertiFFI.Card.Rules.Release.TwoRun
