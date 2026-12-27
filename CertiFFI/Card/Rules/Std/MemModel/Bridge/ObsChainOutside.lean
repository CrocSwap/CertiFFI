/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Rules.Std.MemModel.Interface.RunB7
public import CertiFFI.Card.Rules.Std.MemModel.Bridge.ObsChain
public import CertiFFI.Card.Rules.Std.MemModel.Bridge.SideFlagsOnly

/-!
# Option B Stage 2 (B7b): `obs_chain` Outside vDSO Seqlock Carve-Out & Windowed Flag-Only Env Step

Composes `Interface/RunB7.lean` (`BlocksAtBoundariesOutside`, `SeqlockReadOnly`,
`ConformsRunV2BOutside`, `EnvDescFlagsOnly`) with Stage 1's `LinearizeOb` / `ObsChain`:

* `ex_co_of_coB_outside`: under `SeqlockReadOnly inSec R.toIface`, every write in `R` lies in
  either an atomic step or a cycle outside `inSec`, so `boundaryOrderOutside inSec R.toIface`
  still orders every cross-agent write pair; hence `ex.co` on `toRunEv R` agrees with `coB`.
* `linSrc_eq_src_outside` & `obs_eq_replay_at_outside`: for every read byte `k` in a cycle step
  `i` with `¬ inSec i`, `linSrc R ex hr k = Thread.src (runBs R) k`,
  so `runObs R k = (runBs R)[k].val`.
* `obs_chain_cycle_outside` & `run_userCycleSCRun_at_memAt_outside`: discharges `O-RunChain` for
  every cycle `i` OUTSIDE `inSec` FROM `ConformsRunV2BOutside` + `SeqlockReadOnly` (cycles inside
  `inSec` are covered by the named pass-level premise `SeqlockPassEquiv`).
* `memFlagsOnlyAt_envStep_of_envDescFlagsOnly`: inside `inWindow i`, an atomic `.env` step whose
  writes satisfy `EnvDescFlagsOnly` (writing only to `descAddrs`, or agreeing outside `descAddrs`)
  preserves `MemFlagsOnlyAt descAddrs`.
-/

open IsaWitness.Std.MemModel.Bridge (RunTrace)
open IsaWitness.Std.MemModel.Conformance.HwRunStep (atomic cycle)
namespace CertiFFI.Card.Rules.Std.MemModel.Bridge
open IsaWitness.Std.MemModel IsaWitness.Std.MemModel.Bridge
open IsaWitness.Std.MemModel
open IsaWitness.Std.MemModel.Bridge.Thread
open IsaWitness.Std.Kit.Closure (M St)
set_option autoImplicit false
@[expose] public section

/-! ## Helpers: `SeqlockReadOnly` excludes writes from `inSeqlockCycle` -/

private theorem not_inSeqlockCycle_of_isWrite {R : RunTrace} {inSec : Nat → Prop}
    (hro : Conformance.SeqlockReadOnly inSec R.toIface)
    {j : Fin (runBs R).length} (hw : (runBs R)[j].isWrite = true) :
    ¬ (toRunEv R (.inl j)).inSeqlockCycle inSec := by
  intro hin
  have hW : (Conformance.runBaseEv R.toIface (toRunEv R (.inl j))).isW = true := by
    have h1 := (runBaseEv_agree R (toRunEv R (.inl j))).1
    rw [fromRunEv_toRunEv] at h1
    have hw' : (runBs R)[j.val].isWrite = true := hw
    rw [h1]; simp [evOfT, Event.isW, hw']
  cases hto : toRunEv R (.inl j) with
  | init _ => rw [hto] at hin; exact hin
  | step i e =>
    rw [hto] at hin hW
    rcases hin with ⟨hinSec, hcyc⟩
    change (Conformance.stepBaseEv i.val (R.toIface.steps[i]) e).isW = true at hW
    have hro_i := hro i
    clear hto
    generalize hst : R.toIface.steps[i] = st at e hcyc hW
    cases st with
    | atomic _ _ => exact hcyc
    | cycle tr =>
      have hro' := hro_i tr hinSec hst e.1 e.2
      simp only [Conformance.stepBaseEv] at hW
      split at hW <;> simp only [Event.isW] at hW hro' <;> rw [hro'] at hW <;>
        exact Bool.false_ne_true hW

private theorem boundaryOrderOutside_of_not_inSec {R : RunTrace} {inSec : Nat → Prop}
    {a b : Conformance.RunEv R.toIface}
    (hbd : Conformance.boundaryOrder R.toIface a b)
    (ha : ¬ a.inSeqlockCycle inSec) (hb : ¬ b.inSeqlockCycle inSec) :
    Conformance.boundaryOrderOutside inSec R.toIface a b := by
  cases a with
  | init _ => exact False.elim hbd
  | step i1 e1 =>
    cases b with
    | init _ => exact False.elim hbd
    | step i2 e2 =>
      exact ⟨hbd.1, hbd.2, ha, hb⟩

private theorem bb_outside_contra {v : Variant} {R : RunTrace} {inSec : Nat → Prop}
    {ex : CandidateExec (Conformance.RunEv R.toIface)}
    (hbb : Conformance.BlocksAtBoundariesOutside inSec v R.toIface ex)
    {a b : Conformance.RunEv R.toIface}
    (hbd : Conformance.boundaryOrderOutside inSec R.toIface a b)
    (hob : Cat.ob v ex b a) : False :=
  hbb a (.tail (.single (.inr hbd)) (.inl hob))

private theorem runEv_Exp_o {v : Variant} {R : RunTrace}
    {ex : CandidateExec (Conformance.RunEv R.toIface)}
    (hr : Conformance.RealizesRunV2 v R.toIface ex) (e : Conformance.RunEv R.toIface) :
    ex.Exp e := by
  change (ex.ev e).isExplicit = true
  rw [hr.1]
  exact (runBaseEv_agree R e).2.2.1

private theorem runEv_M_o {v : Variant} {R : RunTrace}
    {ex : CandidateExec (Conformance.RunEv R.toIface)}
    (hr : Conformance.RealizesRunV2 v R.toIface ex) (e : Conformance.RunEv R.toIface) :
    ex.M e := by
  have h1 := runBaseEv_agree R e
  change (ex.ev e).isM = true
  rw [hr.1, Event.isM, h1.1, h1.2.1]
  cases fromRunEv R e <;> simp [evOfT, Event.isW, Event.isR] <;> split <;> simp

private theorem runEv_notTag_o {v : Variant} {R : RunTrace}
    {ex : CandidateExec (Conformance.RunEv R.toIface)}
    (hr : Conformance.RealizesRunV2 v R.toIface ex) (e : Conformance.RunEv R.toIface) :
    ¬ ex.Tag e := by
  change ¬ ((ex.ev e).isTag = true)
  rw [hr.1, (runBaseEv_agree R e).2.2.2.1]
  decide

private theorem runEv_sameLoc_o {v : Variant} {R : RunTrace}
    {ex : CandidateExec (Conformance.RunEv R.toIface)}
    (hr : Conformance.RealizesRunV2 v R.toIface ex)
    {a b : Conformance.RunEv R.toIface} (hloc : ex.locRel v a b) :
    Cat.sameLoc v ex a b :=
  .inl ⟨b, ⟨a, ⟨rfl, ⟨.inl (.inl (runEv_M_o hr a)), fun h => runEv_notTag_o hr a h.1⟩⟩,
    hloc⟩, ⟨rfl, ⟨.inl (.inl (runEv_M_o hr b)), fun h => runEv_notTag_o hr b h.1⟩⟩⟩

private theorem ob_of_obs_rf_o {v : Variant} {R : RunTrace}
    {ex : CandidateExec (Conformance.RunEv R.toIface)}
    (hr : Conformance.RealizesRunV2 v R.toIface ex)
    {a b : Conformance.RunEv R.toIface} (hrf : ex.rf a b) (hext : ex.extRel a b) :
    Cat.ob v ex a b := by
  have hobs : Cat.obs ex a b :=
    .inl ⟨b, .inl ⟨b, ⟨a, ⟨rfl, runEv_Exp_o hr a, runEv_M_o hr a⟩, hrf, hext⟩,
      rfl, runEv_Exp_o hr b, runEv_M_o hr b⟩, .inr rfl⟩
  exact .single (.inr hobs)

private theorem ob_of_obs_ca_o {v : Variant} {R : RunTrace}
    {ex : CandidateExec (Conformance.RunEv R.toIface)}
    (hr : Conformance.RealizesRunV2 v R.toIface ex)
    {a b : Conformance.RunEv R.toIface} (hca : ex.ca a b) (hext : ex.extRel a b) :
    Cat.ob v ex a b := by
  have hobs : Cat.obs ex a b :=
    .inl ⟨b, .inr ⟨b, ⟨a, ⟨rfl, runEv_Exp_o hr a, runEv_M_o hr a⟩, hca, hext⟩,
      rfl, runEv_Exp_o hr b, runEv_M_o hr b⟩, .inr rfl⟩
  exact .single (.inr hobs)

/-! ## `co` and `rf` transport outside `inSec` -/

/-- Under `BlocksAtBoundariesOutside inSec` + `SeqlockReadOnly inSec`, linearized `coB a b`
implies `ex.co (toRunEv R a) (toRunEv R b)`. -/
theorem ex_co_of_coB_outside {v : Variant} {R : RunTrace} {inSec : Nat → Prop}
    {ex : CandidateExec (Conformance.RunEv R.toIface)}
    (hr : Conformance.RealizesRunV2 v R.toIface ex)
    (hc : Cat.Consistent v ex)
    (hbb : Conformance.BlocksAtBoundariesOutside inSec v R.toIface ex)
    (hro : Conformance.SeqlockReadOnly inSec R.toIface)
    {a b : BEv (runBs R)} (hco : coB a b) :
    ex.co (toRunEv R a) (toRunEv R b) := by
  have hwf := hr.2.2.2.2.2.2.2.2.2.2.2.2
  have hmin := hr.2.2.2.2.2.2.2.2.2.2.2.1
  have hWa : ex.W (toRunEv R a) := by
    rw [runEv_W_iff hr, fromRunEv_toRunEv]
    cases a <;> cases b <;> simp_all [coB, isWr]
  have hWb : ex.W (toRunEv R b) := by
    rw [runEv_W_iff hr, fromRunEv_toRunEv]
    cases a <;> cases b <;> simp_all [coB, isWr]
  have hloc : ex.locRel v (toRunEv R a) (toRunEv R b) := by
    rw [runEv_locRel_iff hr, fromRunEv_toRunEv, fromRunEv_toRunEv]
    cases a <;> cases b <;> simp_all [coB, locOf]
  have hne : toRunEv R a ≠ toRunEv R b := by
    intro heq
    have hab := toRunEv_injective R heq
    subst hab
    cases a with
    | inr _ => simp [coB] at hco
    | inl j => exact Nat.lt_irrefl _ hco.2.2.2
  rcases hwf.co_total_same_loc _ _ hWa hWb hloc hne with h | hba
  · exact h
  · exfalso
    cases a with
    | inr _ =>
      have ht := hmin _ _ hba
      simp [hr.1, toRunEv, Conformance.runBaseEv] at ht
    | inl j1 =>
      cases b with
      | inr _ => simp [coB] at hco
      | inl j2 =>
        rcases linLt_cases hr hco.2.2.2 with hpo | ⟨hbd, hext⟩
        · have hsl := runEv_sameLoc_o hr hloc
          have hpowm : Cat.poWM v ex (toRunEv R (.inl j1)) (toRunEv R (.inl j2)) :=
            .inr ⟨toRunEv R (.inl j2),
              ⟨toRunEv R (.inl j1), ⟨rfl, runEv_Exp_o hr _, hWa⟩, hpo, hsl⟩,
              rfl, runEv_Exp_o hr _, hWb⟩
          exact hc.coWM _ ⟨_, hpowm, .inr hba⟩
        · have hbd' := boundaryOrderOutside_of_not_inSec hbd
            (not_inSeqlockCycle_of_isWrite hro hco.1)
            (not_inSeqlockCycle_of_isWrite hro hco.2.1)
          exact bb_outside_contra hbb hbd' (ob_of_obs_ca_o hr (.inr hba) hext)

/-- For any read `k` outside `inSec`, `linSrc R ex hr k` is never a later write `j > k`. -/
theorem linSrc_no_future_rf_outside {v : Variant} {R : RunTrace} {inSec : Nat → Prop}
    {ex : CandidateExec (Conformance.RunEv R.toIface)}
    (hr : Conformance.RealizesRunV2 v R.toIface ex)
    (hc : Cat.Consistent v ex)
    (hbb : Conformance.BlocksAtBoundariesOutside inSec v R.toIface ex)
    (hro : Conformance.SeqlockReadOnly inSec R.toIface)
    (k j : Fin (runBs R).length) (hk : (runBs R)[k].isWrite = false)
    (hnotk : ¬ (toRunEv R (.inl k)).inSeqlockCycle inSec) (hlt : k.val < j.val) :
    linSrc R ex hr k ≠ .inl j := by
  intro heq
  have hrf := linSrc_rf R ex hr k hk
  rw [heq] at hrf
  have hwf := hr.2.2.2.2.2.2.2.2.2.2.2.2
  obtain ⟨hWj, hRk, hloc⟩ := hwf.rf_type _ _ hrf
  have hwj : (runBs R)[j].isWrite = true := by
    rw [runEv_W_iff hr, fromRunEv_toRunEv] at hWj; exact hWj
  rcases linLt_cases hr hlt with hpo | ⟨hbd, hext⟩
  · have hloc' : ex.locRel v (toRunEv R (.inl k)) (toRunEv R (.inl j)) := by
      rw [runEv_locRel_iff hr, fromRunEv_toRunEv, fromRunEv_toRunEv] at hloc ⊢
      exact hloc.symm
    have hsl := runEv_sameLoc_o hr hloc'
    have hporw : Cat.poRW v ex (toRunEv R (.inl k)) (toRunEv R (.inl j)) :=
      .inl (.inl ⟨toRunEv R (.inl j),
        ⟨toRunEv R (.inl k), ⟨rfl, runEv_Exp_o hr _, hRk⟩, hpo, hsl⟩,
        rfl, runEv_Exp_o hr _, hWj⟩)
    exact hc.coRW _ ⟨_, hporw, hrf⟩
  · have hbd' := boundaryOrderOutside_of_not_inSec hbd hnotk
      (not_inSeqlockCycle_of_isWrite hro hwj)
    exact bb_outside_contra hbb hbd' (ob_of_obs_rf_o hr hrf hext)

/-- For any read `k` outside `inSec`, `linSrc R ex hr k` is never `coB`-before an earlier
same-location write `j < k`. -/
theorem linSrc_no_stale_rf_outside {v : Variant} {R : RunTrace} {inSec : Nat → Prop}
    {ex : CandidateExec (Conformance.RunEv R.toIface)}
    (hr : Conformance.RealizesRunV2 v R.toIface ex)
    (hc : Cat.Consistent v ex)
    (hbb : Conformance.BlocksAtBoundariesOutside inSec v R.toIface ex)
    (hro : Conformance.SeqlockReadOnly inSec R.toIface)
    (k j : Fin (runBs R).length) (hk : (runBs R)[k].isWrite = false)
    (hnotk : ¬ (toRunEv R (.inl k)).inSeqlockCycle inSec) (hlt : j.val < k.val) :
    ¬ coB (linSrc R ex hr k) (.inl j) := by
  intro hcoB
  have hrf := linSrc_rf R ex hr k hk
  have hco := ex_co_of_coB_outside hr hc hbb hro hcoB
  have hfr : ex.fr (toRunEv R (.inl k)) (toRunEv R (.inl j)) :=
    ⟨toRunEv R (linSrc R ex hr k), hrf, hco⟩
  have hwf := hr.2.2.2.2.2.2.2.2.2.2.2.2
  have hRk : ex.R (toRunEv R (.inl k)) := (hwf.rf_type _ _ hrf).2.1
  have hWj : ex.W (toRunEv R (.inl j)) := (hwf.co_loc _ _ hco).2.1
  have hwj : (runBs R)[j].isWrite = true := by
    rw [runEv_W_iff hr, fromRunEv_toRunEv] at hWj; exact hWj
  have hloc : ex.locRel v (toRunEv R (.inl j)) (toRunEv R (.inl k)) := by
    have h1 := (hwf.rf_type _ _ hrf).2.2
    have h2 := (hwf.co_loc _ _ hco).2.2
    rw [runEv_locRel_iff hr, fromRunEv_toRunEv, fromRunEv_toRunEv] at h1 h2 ⊢
    exact h2.symm.trans h1
  rcases linLt_cases hr hlt with hpo | ⟨hbd, hext⟩
  · have hsl := runEv_sameLoc_o hr hloc
    have hpowm : Cat.poWM v ex (toRunEv R (.inl j)) (toRunEv R (.inl k)) :=
      .inl (.inl ⟨toRunEv R (.inl k),
        ⟨toRunEv R (.inl j), ⟨rfl, runEv_Exp_o hr _, hWj⟩, hpo, hsl⟩,
        rfl, runEv_Exp_o hr _, hRk⟩)
    exact hc.coWM _ ⟨_, hpowm, .inl hfr⟩
  · have hbd' := boundaryOrderOutside_of_not_inSec hbd
      (not_inSeqlockCycle_of_isWrite hro hwj) hnotk
    exact bb_outside_contra hbb hbd' (ob_of_obs_ca_o hr (.inl hfr) hext)

/-- For any read byte `k` outside `inSec`, `linSrc R ex hr k` equals the sequential replay
source `Thread.src (runBs R) k`. -/
theorem linSrc_eq_src_outside {v : Variant} {R : RunTrace} {inSec : Nat → Prop}
    {ex : CandidateExec (Conformance.RunEv R.toIface)}
    (hr : Conformance.RealizesRunV2 v R.toIface ex)
    (hc : Cat.Consistent v ex)
    (hbb : Conformance.BlocksAtBoundariesOutside inSec v R.toIface ex)
    (hro : Conformance.SeqlockReadOnly inSec R.toIface)
    (k : Fin (runBs R).length) (hk : (runBs R)[k].isWrite = false)
    (hnotk : ¬ (toRunEv R (.inl k)).inSeqlockCycle inSec) :
    linSrc R ex hr k = src (runBs R) k := by
  have hv := linSrc_validSrc R ex hr
  have hwr := hv.wr k hk
  have hloc := hv.loc k hk
  unfold src
  cases hs : linSrc R ex hr k with
  | inl j =>
    rw [hs] at hwr hloc
    have hw : (runBs R)[j].isWrite = true := hwr
    have ha : (runBs R)[j].addr = (runBs R)[k].addr := hloc
    have hjk : j.val < k.val := by
      rcases Nat.lt_or_ge j.val k.val with hlt | hge
      · exact hlt
      · exfalso
        have hne : k.val ≠ j.val := fun q => by
          have : k = j := Fin.ext q
          subst this; rw [hk] at hw; exact Bool.false_ne_true hw
        exact linSrc_no_future_rf_outside hr hc hbb hro k j hk hnotk (by omega) hs
    rw [lastW_eq_some _ j hw ha k (Nat.le_of_lt k.isLt) hjk ?_]
    rintro m hjm hmk ⟨hmw, hma⟩
    exact linSrc_no_stale_rf_outside hr hc hbb hro k m hk hnotk hmk (by
      rw [hs]; exact ⟨hw, hmw, ha.trans hma.symm, hjm⟩)
  | inr a =>
    rw [hs] at hloc
    have hloc : a = (runBs R)[k].addr := hloc
    rw [lastW_eq_none _ k (Nat.le_of_lt k.isLt) ?_]
    · rw [hloc]
    · rintro m hmk ⟨hmw, hma⟩
      exact linSrc_no_stale_rf_outside hr hc hbb hro k m hk hnotk hmk (by
        rw [hs]; exact ⟨rfl, hmw, hloc.trans hma.symm, trivial⟩)

/-- For any read byte `k` outside `inSec`, its observed value equals its sequential replay value. -/
theorem obs_eq_replay_at_outside {v : Variant} {R : RunTrace} {inSec : Nat → Prop}
    {ex : CandidateExec (Conformance.RunEv R.toIface)}
    (hr : Conformance.RealizesRunV2 v R.toIface ex)
    (hc : Cat.Consistent v ex)
    (hbb : Conformance.BlocksAtBoundariesOutside inSec v R.toIface ex)
    (hro : Conformance.SeqlockReadOnly inSec R.toIface)
    (hcov : ∀ x, IsaWitness.Std.MemModel.Bridge.RunStep.cycle x ∈ R.steps → ∀ e ∈ x.log, Covered armCls e)
    (hrange : ∀ x, IsaWitness.Std.MemModel.Bridge.RunStep.cycle x ∈ R.steps → ∀ e ∈ x.log, InRange e)
    (k : Fin (runBs R).length) (hk : (runBs R)[k].isWrite = false)
    (hnotk : ¬ (toRunEv R (.inl k)).inSeqlockCycle inSec) :
    runObs R k = (runBs R)[k].val := by
  have hv := linSrc_validSrc R ex hr
  have hval := hv.val k hk
  rw [linSrc_eq_src_outside hr hc hbb hro k hk hnotk] at hval
  rw [← hval]
  have hev : wVal (memFn R.init) (src (runBs R) k) = evVal (memFn R.init) (.inl k) := by
    simp only [evVal, hk, Bool.false_eq_true, ite_false]
  rw [hev]
  exact toExec_val armCls (runLog R) R.init (runLog_covered R hcov) (runLog_inRange R hrange) k

private theorem toRunEv_not_inSec_of_cycle_offset (R : RunTrace) (inSec : Nat → Prop)
    (i : Nat) (x : HwTrace) (hst : R.steps[i]? = some (.cycle x))
    (hnoti : ¬ inSec i) (k : Nat) (hk : k < x.bs.length)
    (hlt : stepOffset R i + k < (runBs R).length) :
    ¬ (toRunEv R (.inl ⟨stepOffset R i + k, hlt⟩)).inSeqlockCycle inSec := by
  have hi : i < R.steps.length := Nat.lt_of_not_ge fun hge => by
    simp [List.getElem?_eq_none hge] at hst
  have hget_st : R.steps[i]'hi = .cycle x := by
    simpa [List.getElem?_eq_getElem hi] using hst
  have hk_obs : k < (stepObsList (R.steps[i]'hi)).length := by
    rw [hget_st]; simp [stepObsList, hk]
  have hloc := locateStep_of_offset R.steps ⟨i, hi⟩ ⟨k, hk_obs⟩
  intro hin
  unfold toRunEv Conformance.RunEv.inSeqlockCycle at hin
  dsimp only [stepFinTo] at hin
  have h1 : (locateStep R.steps
      ((List.flatMap stepObsList (List.take i R.steps)).length + k)
      (by
        rw [← stepOffset_eq_obsLen]
        change stepOffset R i + k < (runObsList R).length
        rw [← runObsList_length]; exact hlt)).1.val = i := by
    simpa using congrArg (fun p => p.1.val) hloc
  have h2 : stepOffset R i + k =
      (List.flatMap stepObsList (List.take i R.steps)).length + k := by
    rw [stepOffset_eq_obsLen]
  have hin1 := hin.1
  revert hin1
  simp only [h2]
  intro hin1
  exact hnoti (h1 ▸ hin1)

/-- **B7b per-cycle theorem**: for every cycle `i` with `¬ inSec i`, under `RealizesRunV2` +
`Cat.Consistent` + `BlocksAtBoundariesOutside inSec` + `SeqlockReadOnly inSec`, the cycle's
replay from `memAt R i` matches its hardware observations `obsList x`. -/
theorem obs_chain_cycle_outside {v : Variant} (R : RunTrace) (inSec : Nat → Prop)
    (ex : CandidateExec (Conformance.RunEv R.toIface))
    (hr : Conformance.RealizesRunV2 v R.toIface ex)
    (hc : Cat.Consistent v ex)
    (hbb : Conformance.BlocksAtBoundariesOutside inSec v R.toIface ex)
    (hro : Conformance.SeqlockReadOnly inSec R.toIface)
    (hcov : ∀ x, IsaWitness.Std.MemModel.Bridge.RunStep.cycle x ∈ R.steps → ∀ e ∈ x.log, Covered armCls e)
    (hrange : ∀ x, IsaWitness.Std.MemModel.Bridge.RunStep.cycle x ∈ R.steps → ∀ e ∈ x.log, InRange e)
    (i : Nat) (x : HwTrace) (hst : R.steps[i]? = some (.cycle x))
    (hnoti : ¬ inSec i) :
    (bytesOfLog armCls x.log (memAt R i) 0 0).map rv = obsList x := by
  have hi : i < R.steps.length := Nat.lt_of_not_ge fun hge => by
    simp [List.getElem?_eq_none hge] at hst
  have hget_st : R.steps[i]'hi = .cycle x := by
    simpa [List.getElem?_eq_getElem hi] using hst
  obtain ⟨acc', inst', hrun_get⟩ := runBs_at_step R ⟨i, hi⟩
  rw [bytesOfLog_rv_indep_acc_inst armCls x.log (memAt R i) 0 acc' 0 inst']
  have hlen : (bytesOfLog armCls x.log (memAt R i) acc' inst').length = x.bs.length :=
    bytesOfLog_length_indep armCls x.log (memAt R i) x.mem acc' 0 inst' 0
  apply List.ext_getElem (by simp [obsList, hlen])
  intro k hk1 hk2
  have hk_x : k < x.bs.length := by simpa [obsList] using hk2
  have hk_b : k < (bytesOfLog armCls x.log (memAt R i) acc' inst').length := hlen ▸ hk_x
  obtain ⟨hlt_run, hobs_eq⟩ := runObs_cycle_eq R i x hst ⟨k, hk_x⟩
  have hrun_k : (runBs R)[stepOffset R i + k]'hlt_run =
      (bytesOfLog armCls x.log (memAt R i) acc' inst')[k]'hk_b := by
    let ifin : Fin R.steps.length := ⟨i, hi⟩
    have hk_obs : k < (stepObsList R.steps[ifin]).length := by
      change k < (stepObsList (R.steps[i]'hi)).length
      rw [hget_st]; simp [stepObsList, hk_x]
    have h1 := hrun_get ⟨k, hk_obs⟩ hlt_run
    have hlog_eq : stepLog R.steps[(⟨i, hi⟩ : Fin R.steps.length)] = x.log := by
      change stepLog (R.steps[i]'hi) = x.log; rw [hget_st]; rfl
    exact h1.trans (List.getElem_of_eq
      (congrArg (fun l => bytesOfLog armCls l (memAt R i) acc' inst') hlog_eq) _)
  have hw_eq : ((bytesOfLog armCls x.log (memAt R i) acc' inst')[k]'hk_b).isWrite =
      x.bs[k].isWrite :=
    (bytesOfLog_meta_indep armCls x.log (memAt R i) x.mem acc' 0 inst' 0 k hk_b).1
  simp only [List.getElem_map, obsList, List.getElem_ofFn]
  cases hwr : x.bs[k].isWrite with
  | true =>
    have hb_wr : ((bytesOfLog armCls x.log (memAt R i) acc' inst')[k]'hk_b).isWrite = true :=
      hw_eq.trans hwr
    simp [rv, hb_wr]
  | false =>
    have hrw : ((runBs R)[stepOffset R i + k]'hlt_run).isWrite = false := by
      rw [hrun_k, hw_eq, hwr]
    have hnotk := toRunEv_not_inSec_of_cycle_offset R inSec i x hst hnoti k hk_x hlt_run
    have heq := obs_eq_replay_at_outside hr hc hbb hro hcov hrange
      ⟨stepOffset R i + k, hlt_run⟩ hrw hnotk
    have hb_wr : ((bytesOfLog armCls x.log (memAt R i) acc' inst')[k]'hk_b).isWrite = false :=
      hw_eq.trans hwr
    have hb_val : ((bytesOfLog armCls x.log (memAt R i) acc' inst')[k]'hk_b).val =
        x.obs ⟨k, hk_x⟩ := by
      rw [← hrun_k]; exact heq.symm.trans hobs_eq
    simp [rv, hb_wr, hb_val]

/-- **B7b bridge**: discharges `O-RunChain` for every cycle `i` OUTSIDE `inSec` FROM
`ConformsRunV2BOutside` + `SeqlockReadOnly` (cycles inside `inSec` rest on `SeqlockPassEquiv`). -/
theorem run_userCycleSCRun_at_memAt_outside {α : Type} (p : M α) (hp : ReadLogged p)
    (C : ChipMemConfig) (inSec : IsaWitness.Std.MemModel.Conformance.HwRunTrace → Nat → Prop)
    (ExecutesRun : IsaWitness.Std.MemModel.Conformance.HwRunTrace → Prop)
    (hconf : Conformance.ConformsRunV2BOutside C inSec ExecutesRun)
    (R : RunTrace) (hR : ExecutesRun R.toIface)
    (hro : Conformance.SeqlockReadOnly (inSec R.toIface) R.toIface)
    (hcov : ∀ x, IsaWitness.Std.MemModel.Bridge.RunStep.cycle x ∈ R.steps → ∀ e ∈ x.log, Covered armCls e)
    (hrange : ∀ x, IsaWitness.Std.MemModel.Bridge.RunStep.cycle x ∈ R.steps → ∀ e ∈ x.log, InRange e)
    (i : Nat) (x : HwTrace) (hst : R.steps[i]? = some (.cycle x))
    (hnoti : ¬ inSec R.toIface i)
    (s0 : St) (m' : Mem)
    (hlog : newEvents {s0 with mem := m'} (p {s0 with mem := m'}) = x.log)
    (hobs : (bytesOfLog armCls x.log m' 0 0).map rv = obsList x)
    (hside : Side armCls m' (memAt R i) x.log) :
    p {s0 with mem := memAt R i} = withMem (memAt R (i + 1)) (p {s0 with mem := m'}) ∧
      newEvents {s0 with mem := memAt R i} (p {s0 with mem := memAt R i}) = x.log := by
  obtain ⟨ex, hr, hc, hbb⟩ := hconf R.toIface hR
  have hchain := obs_chain_cycle_outside R (inSec R.toIface) ex hr hc hbb hro hcov hrange
    i x hst hnoti
  let s : St := {s0 with mem := m'}
  have hagree : ReadsAgree s.mem (memAt R i) (newEvents s (p s)) := by
    rw [hlog]
    exact readsAgree_of_rv armCls x.log m' (memAt R i) 0 0 (hobs.trans hchain.symm) hside
  have hrun := hp.2 s (memAt R i) hagree
  rw [hlog] at hrun
  have hnext : replayWrites x.log (memAt R i) = memAt R (i + 1) :=
    (memAt_succ R i (.cycle x) hst).symm
  rw [hnext] at hrun
  refine ⟨hrun, ?_⟩
  rw [hrun]
  unfold newEvents
  rw [finSt_withMem]
  exact hlog

/-! ## Window-scoped `EnvDescFlagsOnly` preservation lemma -/

private theorem replayWrites_atomicLog_eq :
    ∀ (ws : List (Addr × BitVec 8)) (m : Mem),
      replayWrites (atomicLog ws) m = ws.foldl (fun m p => m.insert p.1.toNat p.2) m
  | [], _ => rfl
  | w :: ws, m => by
    have hcons : atomicLog (w :: ws) = atomicEvent w :: atomicLog ws := rfl
    rw [hcons]
    simp only [replayWrites, List.foldl_cons]
    rw [applyEvent_atomicEvent]
    exact replayWrites_atomicLog_eq ws (m.insert w.1.toNat w.2)

private theorem memFlagsOnlyAt_foldl_desc {descAddrs : Nat → Prop}
    {m0 m1 m2 : Mem} (hm : MemFlagsOnlyAt descAddrs m1 m2)
    (hm0 : MemFlagsOnlyAt descAddrs m1 m0)
    (ws : List (Addr × BitVec 8))
    (honly : ∀ p ∈ ws, descAddrs p.1.toNat)
    (hflag : ∀ p ∈ ws, Conformance.FlagsOnlyByte (p.1.toNat % 8) (memFn m0 p.1) p.2) :
    MemFlagsOnlyAt descAddrs m1
      (ws.foldl (fun m p => m.insert p.1.toNat p.2) m2) := by
  induction ws generalizing m2 with
  | nil => exact hm
  | cons p ws ih =>
    have hp_desc := honly p (List.mem_cons_self ..)
    have hp_flag := hflag p (List.mem_cons_self ..)
    have hm' : MemFlagsOnlyAt descAddrs m1 (m2.insert p.1.toNat p.2) := by
      constructor
      · intro a ha
        have hne : a ≠ p.1.toNat := fun heq => ha (heq ▸ hp_desc)
        simp [Std.ExtHashMap.getElem?_insert, beq_iff_eq, Ne.symm hne]
        exact hm.1 a ha
      · intro a ha
        by_cases heq : a = p.1.toNat
        · subst heq
          rcases hm0.2 p.1.toNat hp_desc with ⟨b1, b0, hb1, hb0, h10⟩
          have hmf : memFn m0 p.1 = b0 := by
            unfold memFn
            rw [Std.ExtHashMap.getD_eq_getD_getElem?, Std.ExtHashMap.get?_eq_getElem?] at *
            simp [hb0]
          rw [hmf] at hp_flag
          exact ⟨b1, p.2, hb1, by simp, flagsOnlyByte_trans h10 hp_flag⟩
        · simpa [Std.ExtHashMap.getElem?_insert, beq_iff_eq, Ne.symm heq] using hm.2 a ha
    exact ih hm' (fun q hq => honly q (List.mem_cons_of_mem p hq))
      (fun q hq => hflag q (List.mem_cons_of_mem p hq))

/-- Inside `inWindow i`, an atomic `.env` step satisfying `EnvDescFlagsOnly` whose writes target
`descAddrs` preserves `MemFlagsOnlyAt descAddrs` from `memAt R i` to `memAt R (i + 1)`.
Uses `EnvDescFlagsOnly` strictly inside `inWindow` (reviewer-2 MED-1). -/
theorem memFlagsOnlyAt_envStep_of_envDescFlagsOnly {R : RunTrace}
    {endMem : Conformance.HwTrace → Addr → BitVec 8}
    {inWindow : Nat → Prop} {descAddrs : Nat → Prop}
    {i : Nat} {ws : List (Addr × BitVec 8)}
    (hwin : inWindow i)
    (hst : R.steps[i]? = some (.atomic .env ws))
    (henv : Conformance.EnvDescFlagsOnly endMem inWindow (fun a => descAddrs a.toNat) R.toIface)
    (hmemEq : Conformance.memAt endMem R.toIface i = memFn (memAt R i))
    (honly : ∀ p ∈ ws, descAddrs p.1.toNat)
    {m1 : Mem} (hm : MemFlagsOnlyAt descAddrs m1 (memAt R i)) :
    MemFlagsOnlyAt descAddrs m1 (memAt R (i + 1)) := by
  have hstI : R.toIface.steps[i]? = some (.atomic .env ws) := by
    simp [IsaWitness.Std.MemModel.Bridge.RunTrace.toIface, hst, IsaWitness.Std.MemModel.Bridge.RunStep.toIface, IsaWitness.Std.MemModel.Bridge.RunAgent.toIface]
  have hflag : ∀ p ∈ ws, Conformance.FlagsOnlyByte (p.1.toNat % 8) (memFn (memAt R i) p.1) p.2 := by
    intro p hp
    have h1 := henv i ws hwin hstI p hp (honly p hp)
    rw [hmemEq] at h1
    exact h1
  rw [memAt_succ R i (.atomic .env ws) hst]
  change MemFlagsOnlyAt descAddrs m1 (replayWrites (atomicLog ws) (memAt R i))
  rw [replayWrites_atomicLog_eq]
  exact memFlagsOnlyAt_foldl_desc hm hm ws honly hflag

end
end CertiFFI.Card.Rules.Std.MemModel.Bridge
