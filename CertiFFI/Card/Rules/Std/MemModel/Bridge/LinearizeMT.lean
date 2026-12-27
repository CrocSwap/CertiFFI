/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Rules.Std.MemModel.Bridge.ObsChain
public import CertiFFI.Card.Rules.Std.MemModel.Interface.RunMT
open IsaWitness.Std.MemModel.Bridge (RunStep RunTrace)
open IsaWitness.Std.MemModel.Bridge.RunStep (atomic cycle)
open IsaWitness.Std.MemModel.Conformance.HwRunStep (atomic cycle)
public section
/-!
# Lane CO stage C1: per-thread trace bridge for N-thread runs

For an N-thread realisation `ex` of a bridge run (`Conformance.RealizesRunMT`), every cycle of
every user thread observes the replay of its log from the chained sequential memory `memAt R i`,
provided cross-agent communication goes forward in step order (`CrossAgentForward`).

Method (reuses B1-B5 unchanged): the single-thread shadow `stShadow R ex` keeps `ex`'s `rf`, `co`
and intra-cycle relations but takes Option B's metadata and `po`; it is a `RealizesRunV2`
execution (`stShadow_realizes`), so the B3 transport `linSrc` and the carrier lemmas apply to it.
The three B4 ordering theorems are re-proved for the shadow from `ex`'s own `Cat.Consistent`
(same-thread pairs: `coRW`/`coWM` along `runPoMT`) and `CrossAgentForward` (cross-agent pairs),
via `linLt_cases_MT`. No `Cat.Consistent` of the shadow is needed.

* `crossAgentForward_of_blocks`: `BlocksAtBoundariesMT` (plus `Cat.Consistent`) implies
  `CrossAgentForward`.
* `obs_chain_cycle_MT`, `run_userCycleSCRun_at_memAt_MT`: the N-thread B5 theorems.
-/

open Sail Sail.ConcurrencyInterfaceV1
open IsaWitness.Std.Kit.Closure (M St)

namespace CertiFFI.Card.Rules.Std.MemModel.Bridge
open IsaWitness.Std.MemModel IsaWitness.Std.MemModel.Bridge
set_option autoImplicit false
open IsaWitness.Std.MemModel.Bridge.Thread

/-- Single-thread shadow of an execution of `R.toIface`: same relations except Option B event
metadata and Option B program order. -/
@[expose] def stShadow (R : RunTrace) (ex : CandidateExec (Conformance.RunEv R.toIface)) :
    CandidateExec (Conformance.RunEv R.toIface) :=
  { ex with ev := Conformance.runBaseEv R.toIface, po := Conformance.runPo R.toIface }

theorem stepBaseEv_tid_isSome (n : Nat) (st : IsaWitness.Std.MemModel.Conformance.HwRunStep) (y : st.evType) :
    (Conformance.stepBaseEv n st y).tid.isSome = true := by
  cases st with
  | atomic _ _ => rfl
  | cycle tr =>
    rcases y with ⟨e, he⟩
    simp only [Conformance.stepBaseEv]
    split <;> exact he

theorem runPo_of_runPoMT_lift (Rt : IsaWitness.Std.MemModel.Conformance.HwRunTrace) (thr : Nat → Nat)
    (rel : ∀ tr : Conformance.HwTrace, Rel tr.carrier) {a b : Conformance.RunEv Rt}
    (hl : Conformance.liftCycleRel Rt rel a b) (hp : Conformance.runPoMT Rt thr a b) :
    Conformance.runPo Rt a b := by
  cases a with
  | init _ => cases b <;> simp [Conformance.liftCycleRel] at hl
  | step i1 e1 =>
    cases b with
    | init _ => simp [Conformance.liftCycleRel] at hl
    | step i2 e2 =>
      by_cases h : i1 = i2
      · subst h
        simp only [Conformance.runPoMT, ↓reduceDIte] at hp
        simp only [Conformance.runPo, ↓reduceDIte]
        exact hp
      · simp [Conformance.liftCycleRel, h] at hl

section
variable {v : Variant} {R : RunTrace} {thr : Nat → Nat}
  {ex : CandidateExec (Conformance.RunEv R.toIface)}

theorem shadow_W_iff (hr : Conformance.RealizesRunMT v R.toIface thr ex)
    (e : Conformance.RunEv R.toIface) : (stShadow R ex).W e ↔ ex.W e := by
  show (Conformance.runBaseEv R.toIface e).isW = true ↔ (ex.ev e).isW = true
  rw [hr.1]; exact Iff.rfl

theorem shadow_R_iff (hr : Conformance.RealizesRunMT v R.toIface thr ex)
    (e : Conformance.RunEv R.toIface) : (stShadow R ex).R e ↔ ex.R e := by
  show (Conformance.runBaseEv R.toIface e).isR = true ↔ (ex.ev e).isR = true
  rw [hr.1]; exact Iff.rfl

theorem shadow_locRel_iff (hr : Conformance.RealizesRunMT v R.toIface thr ex)
    (a b : Conformance.RunEv R.toIface) : (stShadow R ex).locRel v a b ↔ ex.locRel v a b := by
  unfold CandidateExec.locRel
  rw [hr.1]; exact Iff.rfl

/-- The shadow of an N-thread realisation is an Option B realisation. -/
theorem stShadow_realizes (hr : Conformance.RealizesRunMT v R.toIface thr ex) :
    Conformance.RealizesRunV2 v R.toIface (stShadow R ex) := by
  have hr0 := hr
  obtain ⟨hev, hpo, hrmw, hamo, hlxsx, hsm, hd, hcc, ho, hval, htot, hmin, hwf⟩ := hr0
  refine ⟨rfl, rfl, hrmw, hamo, hlxsx, hsm, hd, hcc, ho, ?_, ?_, ?_, ?_⟩
  · intro w r h
    have := hval w r h
    rw [hev] at this
    exact this
  · intro r hR
    exact htot r ((shadow_R_iff hr r).1 hR)
  · intro a b hco
    have h := hmin a b hco
    rw [hev] at h
    cases b with
    | init _ => simp [Conformance.runBaseEvMT, Conformance.RunEv.agentTid] at h
    | step i x => exact stepBaseEv_tid_isSome i.val _ x
  · exact
    { rf_type := fun w r h => by
        obtain ⟨h1, h2, h3⟩ := hwf.rf_type w r h
        exact ⟨(shadow_W_iff hr w).2 h1, (shadow_R_iff hr r).2 h2, (shadow_locRel_iff hr w r).2 h3⟩
      rf_func := hwf.rf_func
      co_loc := fun w1 w2 h => by
        obtain ⟨h1, h2, h3⟩ := hwf.co_loc w1 w2 h
        exact ⟨(shadow_W_iff hr w1).2 h1, (shadow_W_iff hr w2).2 h2,
          (shadow_locRel_iff hr w1 w2).2 h3⟩
      co_irrefl := hwf.co_irrefl
      co_trans := hwf.co_trans
      co_total_same_loc := fun w1 w2 h1 h2 h3 hne =>
        hwf.co_total_same_loc w1 w2 ((shadow_W_iff hr w1).1 h1) ((shadow_W_iff hr w2).1 h2)
          ((shadow_locRel_iff hr w1 w2).1 h3) hne
      rmw_type := fun r w h => by
        obtain ⟨h1, h2, h3, h4⟩ := hwf.rmw_type r w h
        have hl : Conformance.liftCycleRel R.toIface (fun tr => tr.base.rmw) r w := by
          rw [← hrmw]; exact h
        rw [hpo] at h3
        exact ⟨(shadow_R_iff hr r).2 h1, (shadow_W_iff hr w).2 h2,
          runPo_of_runPoMT_lift R.toIface thr _ hl h3, (shadow_locRel_iff hr r w).2 h4⟩ }

/-! ## Metadata of N-thread events -/

theorem mt_Exp (hr : Conformance.RealizesRunMT v R.toIface thr ex)
    (e : Conformance.RunEv R.toIface) : ex.Exp e := by
  show (ex.ev e).isExplicit = true
  rw [hr.1]; exact (runBaseEv_agree R e).2.2.1

theorem mt_notTag (hr : Conformance.RealizesRunMT v R.toIface thr ex)
    (e : Conformance.RunEv R.toIface) : ¬ ex.Tag e := by
  show (ex.ev e).isTag ≠ true
  rw [hr.1]
  show (Conformance.runBaseEv R.toIface e).isTag ≠ true
  rw [(runBaseEv_agree R e).2.2.2.1]; decide

theorem mt_M (hr : Conformance.RealizesRunMT v R.toIface thr ex)
    (e : Conformance.RunEv R.toIface) : ex.M e := by
  show (ex.ev e).isM = true
  have h := runBaseEv_agree R e
  rw [hr.1]
  show (Conformance.runBaseEv R.toIface e).isM = true
  unfold Event.isM
  rw [h.1, h.2.1]
  cases fromRunEv R e with
  | inr a => simp [evOfT, Event.isW, Event.isR]
  | inl j =>
    cases (runBs R)[j].isWrite <;> simp [evOfT, Event.isW, Event.isR]

theorem mt_sameLoc (hr : Conformance.RealizesRunMT v R.toIface thr ex)
    {a b : Conformance.RunEv R.toIface} (hloc : ex.locRel v a b) : Cat.sameLoc v ex a b := by
  have hva : ∀ e : Conformance.RunEv R.toIface, Cat.eValidPA ex e :=
    fun e => .inl (.inl (mt_M hr e))
  exact .inl ⟨b, ⟨a, ⟨rfl, hva a, fun h => mt_notTag hr a h.1⟩, hloc⟩,
    rfl, hva b, fun h => mt_notTag hr b h.1⟩

theorem mt_extRel_of_agent (hr : Conformance.RealizesRunMT v R.toIface thr ex)
    {a b : Conformance.RunEv R.toIface}
    (hag : Conformance.RunEv.agentTid thr a ≠ Conformance.RunEv.agentTid thr b) :
    ex.extRel a b := by
  intro hint
  apply hag
  have h := hint.2
  rw [hr.1] at h
  exact h

theorem mt_ob_of_rf (hr : Conformance.RealizesRunMT v R.toIface thr ex)
    {a b : Conformance.RunEv R.toIface} (hrf : ex.rf a b) (hext : ex.extRel a b) :
    Cat.ob v ex a b := by
  have hobs : Cat.obs ex a b :=
    .inl ⟨b, .inl ⟨b, ⟨a, ⟨rfl, mt_Exp hr a, mt_M hr a⟩, hrf, hext⟩,
      rfl, mt_Exp hr b, mt_M hr b⟩, .inr rfl⟩
  exact .single (.inr hobs)

theorem mt_ob_of_ca (hr : Conformance.RealizesRunMT v R.toIface thr ex)
    {a b : Conformance.RunEv R.toIface} (hca : ex.ca a b) (hext : ex.extRel a b) :
    Cat.ob v ex a b := by
  have hobs : Cat.obs ex a b :=
    .inl ⟨b, .inr ⟨b, ⟨a, ⟨rfl, mt_Exp hr a, mt_M hr a⟩, hca, hext⟩,
      rfl, mt_Exp hr b, mt_M hr b⟩, .inr rfl⟩
  exact .single (.inr hobs)

/-- **C1.1**: the N-thread boundary premise gives the bridge's ordering fact. -/
theorem crossAgentForward_of_blocks (hr : Conformance.RealizesRunMT v R.toIface thr ex)
    (hbb : Conformance.BlocksAtBoundariesMT v R.toIface thr ex) :
    Conformance.CrossAgentForward R.toIface thr ex := by
  intro i j a b hrel hne
  obtain ⟨hag, hrel⟩ := hrel
  rcases Nat.lt_or_ge i.val j.val with h | h
  · exact h
  · exfalso
    have hji : j.val < i.val := by
      have : i.val ≠ j.val := fun e => hne (Fin.ext e)
      omega
    have hbd : Conformance.boundaryOrderMT R.toIface thr (.step j b) (.step i a) :=
      ⟨hji, Ne.symm hag⟩
    have hext := mt_extRel_of_agent hr hag
    have hob : Cat.ob v ex (.step i a) (.step j b) := by
      rcases hrel with hrf | hco | hfr
      · exact mt_ob_of_rf hr hrf hext
      · exact mt_ob_of_ca hr (.inr hco) hext
      · exact mt_ob_of_ca hr (.inl hfr) hext
    exact hbb _ (.tail (.single (.inr hbd)) (.inl hob))

/-! ## Linear order cases for N threads -/

theorem stepPo_of_localLt_aux_MT (st : RunStep) (y1 y2 : st.toIface.evType)
    (hlt : (localIdxOf st y1).val < (localIdxOf st y2).val) :
    Conformance.stepPo st.toIface y1 y2 := by
  cases st with
  | atomic _ _ => exact hlt
  | cycle c =>
    rcases y1 with ⟨a1, h1⟩; rcases y2 with ⟨a2, h2⟩
    cases a1 with
    | inr _ => simp [Bridge.toIface, toExec, evOf] at h1
    | inl k1 =>
      cases a2 with
      | inr _ => simp [Bridge.toIface, toExec, evOf] at h2
      | inl k2 => exact ⟨k1, k2, rfl, rfl, hlt⟩

theorem stepPo_of_localLt_MT (R : RunTrace) (i : Fin R.toIface.steps.length)
    (e1 e2 : (R.toIface.steps[i]).evType)
    (hlt : (runEvLocalIdx R i e1).val < (runEvLocalIdx R i e2).val) :
    Conformance.stepPo R.toIface.steps[i] e1 e2 := by
  have hstep := toIface_step_get R i
  have hcast : ∀ {s1 s2 : IsaWitness.Std.MemModel.Conformance.HwRunStep} (h : s1 = s2) (a b : s1.evType),
      Conformance.stepPo s1 a b ↔ Conformance.stepPo s2 (h ▸ a) (h ▸ b) := by
    intro s1 s2 h a b; cases h; exact Iff.rfl
  rw [hcast hstep e1 e2]
  let y1 : (R.steps[stepFinOf R i]).toIface.evType := toIface_step_get R i ▸ e1
  let y2 : (R.steps[stepFinOf R i]).toIface.evType := toIface_step_get R i ▸ e2
  exact stepPo_of_localLt_aux_MT (R.steps[stepFinOf R i]) y1 y2 hlt

/-- Linear order `j1 < j2` between byte events: either N-thread `po`, or an earlier step of a
distinct agent. -/
theorem linLt_cases_MT (hr : Conformance.RealizesRunMT v R.toIface thr ex)
    {j1 j2 : Fin (runBs R).length} (hlt : j1.val < j2.val) :
    ∃ (i1 i2 : Fin R.toIface.steps.length) (x1 : (R.toIface.steps[i1]).evType)
      (x2 : (R.toIface.steps[i2]).evType),
      toRunEv R (.inl j1) = .step i1 x1 ∧ toRunEv R (.inl j2) = .step i2 x2 ∧
      (ex.po (.step i1 x1) (.step i2 x2) ∨
        (i1.val < i2.val ∧ Conformance.RunEv.agentTid thr (.step i1 x1) ≠
          Conformance.RunEv.agentTid thr (.step i2 x2))) := by
  have he1 : ∃ i1 x1, toRunEv R (.inl j1) = .step i1 x1 := ⟨_, _, rfl⟩
  have he2 : ∃ i2 x2, toRunEv R (.inl j2) = .step i2 x2 := ⟨_, _, rfl⟩
  rcases he1 with ⟨i1, x1, h1⟩
  rcases he2 with ⟨i2, x2, h2⟩
  refine ⟨i1, i2, x1, x2, h1, h2, ?_⟩
  have hj1 : toLinIdx R i1 x1 = j1 := by
    have := fromRunEv_toRunEv R (.inl j1)
    rw [h1] at this; injection this
  have hj2 : toLinIdx R i2 x2 = j2 := by
    have := fromRunEv_toRunEv R (.inl j2)
    rw [h2] at this; injection this
  have hlt' : (toLinIdx R i1 x1).val < (toLinIdx R i2 x2).val := by
    rw [hj1, hj2]; exact hlt
  rcases (toLinIdx_lt_iff R i1 i2 x1 x2).1 hlt' with histep | ⟨rfl, hloc⟩
  · by_cases hag : Conformance.RunEv.agentTid thr (.step i1 x1) =
        Conformance.RunEv.agentTid thr (.step i2 x2)
    · left
      have hne : i1 ≠ i2 := fun heq => by subst heq; exact Nat.lt_irrefl _ histep
      rw [hr.2.1]
      simp only [Conformance.runPoMT, hne, ↓reduceDIte]
      simp only [Conformance.RunEv.agentTid] at hag
      cases hs1 : R.toIface.steps[i1] <;> cases hs2 : R.toIface.steps[i2] <;>
        simp only [hs1, hs2, Option.some.injEq] at hag ⊢
      · exact ⟨histep, by omega⟩
      · omega
      · omega
      · omega
    · right; exact ⟨histep, hag⟩
  · left
    rw [hr.2.1]
    simp only [Conformance.runPoMT, ↓reduceDIte]
    exact stepPo_of_localLt_MT R i1 x1 x2 hloc

/-! ## B4 ordering theorems for the shadow -/

theorem shadow_co_of_coB (hr : Conformance.RealizesRunMT v R.toIface thr ex)
    (hc : Cat.Consistent v ex) (hfwd : Conformance.CrossAgentForward R.toIface thr ex)
    {a b : BEv (runBs R)} (hco : coB a b) :
    ex.co (toRunEv R a) (toRunEv R b) := by
  have hrS := stShadow_realizes hr
  have hwf := hr.2.2.2.2.2.2.2.2.2.2.2.2
  have hmin := hr.2.2.2.2.2.2.2.2.2.2.2.1
  have hWa : ex.W (toRunEv R a) := by
    rw [← shadow_W_iff hr, runEv_W_iff hrS, fromRunEv_toRunEv]
    cases a <;> cases b <;> simp_all [coB, isWr]
  have hWb : ex.W (toRunEv R b) := by
    rw [← shadow_W_iff hr, runEv_W_iff hrS, fromRunEv_toRunEv]
    cases a <;> cases b <;> simp_all [coB, isWr]
  have hloc : ex.locRel v (toRunEv R a) (toRunEv R b) := by
    rw [← shadow_locRel_iff hr, runEv_locRel_iff hrS, fromRunEv_toRunEv, fromRunEv_toRunEv]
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
    | inr addr =>
      have ht := hmin _ _ hba
      simp [hr.1, toRunEv, Conformance.runBaseEvMT, Conformance.RunEv.agentTid] at ht
    | inl j1 =>
      cases b with
      | inr _ => simp [coB] at hco
      | inl j2 =>
        obtain ⟨i1, i2, x1, x2, h1, h2, hpo | ⟨hlt, hag⟩⟩ := linLt_cases_MT hr hco.2.2.2
        · rw [h1] at hWa hloc hba; rw [h2] at hWb hloc hba
          have hsl := mt_sameLoc hr hloc
          have hpowm : Cat.poWM v ex (.step i1 x1) (.step i2 x2) :=
            .inr ⟨.step i2 x2, ⟨.step i1 x1, ⟨rfl, mt_Exp hr _, hWa⟩, hpo, hsl⟩,
              rfl, mt_Exp hr _, hWb⟩
          exact hc.coWM _ ⟨_, hpowm, .inr hba⟩
        · rw [h1, h2] at hba
          have hne' : i2 ≠ i1 := fun e => by subst e; omega
          have := hfwd i2 i1 x2 x1 ⟨Ne.symm hag, .inr (.inl hba)⟩ hne'
          omega

theorem shadow_no_future_rf (hr : Conformance.RealizesRunMT v R.toIface thr ex)
    (hc : Cat.Consistent v ex) (hfwd : Conformance.CrossAgentForward R.toIface thr ex)
    (k j : Fin (runBs R).length) (hk : (runBs R)[k].isWrite = false) (hlt : k.val < j.val) :
    linSrc R (stShadow R ex) (stShadow_realizes hr) k ≠ .inl j := by
  intro heq
  have hrS := stShadow_realizes hr
  have hrf : ex.rf (toRunEv R (linSrc R (stShadow R ex) hrS k)) (toRunEv R (.inl k)) :=
    linSrc_rf R (stShadow R ex) hrS k hk
  rw [heq] at hrf
  have hwf := hr.2.2.2.2.2.2.2.2.2.2.2.2
  obtain ⟨hWj, hRk, hloc⟩ := hwf.rf_type _ _ hrf
  have hloc' : ex.locRel v (toRunEv R (.inl k)) (toRunEv R (.inl j)) := by
    rw [← shadow_locRel_iff hr, runEv_locRel_iff hrS, fromRunEv_toRunEv, fromRunEv_toRunEv]
    have := (shadow_locRel_iff hr _ _).2 hloc
    rw [runEv_locRel_iff hrS, fromRunEv_toRunEv, fromRunEv_toRunEv] at this
    exact this.symm
  obtain ⟨i1, i2, x1, x2, h1, h2, hpo | ⟨hlt', hag⟩⟩ := linLt_cases_MT hr hlt
  · rw [h1] at hrf hRk hloc'; rw [h2] at hrf hWj hloc'
    have hsl := mt_sameLoc hr hloc'
    have hporw : Cat.poRW v ex (.step i1 x1) (.step i2 x2) :=
      .inl (.inl ⟨.step i2 x2, ⟨.step i1 x1, ⟨rfl, mt_Exp hr _, hRk⟩, hpo, hsl⟩,
        rfl, mt_Exp hr _, hWj⟩)
    exact hc.coRW _ ⟨_, hporw, hrf⟩
  · rw [h1, h2] at hrf
    have hne' : i2 ≠ i1 := fun e => by subst e; omega
    have := hfwd i2 i1 x2 x1 ⟨Ne.symm hag, .inl hrf⟩ hne'
    omega

theorem shadow_no_stale_rf (hr : Conformance.RealizesRunMT v R.toIface thr ex)
    (hc : Cat.Consistent v ex) (hfwd : Conformance.CrossAgentForward R.toIface thr ex)
    (k j : Fin (runBs R).length) (hk : (runBs R)[k].isWrite = false)
    (hlt : j.val < k.val) :
    ¬ coB (linSrc R (stShadow R ex) (stShadow_realizes hr) k) (.inl j) := by
  intro hcoB
  have hrS := stShadow_realizes hr
  have hrf : ex.rf (toRunEv R (linSrc R (stShadow R ex) hrS k)) (toRunEv R (.inl k)) :=
    linSrc_rf R (stShadow R ex) hrS k hk
  have hco := shadow_co_of_coB hr hc hfwd hcoB
  have hfr : ex.fr (toRunEv R (.inl k)) (toRunEv R (.inl j)) :=
    ⟨toRunEv R (linSrc R (stShadow R ex) hrS k), hrf, hco⟩
  have hwf := hr.2.2.2.2.2.2.2.2.2.2.2.2
  have hRk : ex.R (toRunEv R (.inl k)) := (hwf.rf_type _ _ hrf).2.1
  have hWj : ex.W (toRunEv R (.inl j)) := (hwf.co_loc _ _ hco).2.1
  have hloc : ex.locRel v (toRunEv R (.inl j)) (toRunEv R (.inl k)) := by
    have h1 := (shadow_locRel_iff hr _ _).2 (hwf.rf_type _ _ hrf).2.2
    have h2 := (shadow_locRel_iff hr _ _).2 (hwf.co_loc _ _ hco).2.2
    rw [← shadow_locRel_iff hr]
    rw [runEv_locRel_iff hrS, fromRunEv_toRunEv, fromRunEv_toRunEv] at h1 h2 ⊢
    exact h2.symm.trans h1
  obtain ⟨i1, i2, x1, x2, h1, h2, hpo | ⟨hlt', hag⟩⟩ := linLt_cases_MT hr hlt
  · rw [h1] at hloc hWj hfr; rw [h2] at hloc hRk hfr
    have hsl := mt_sameLoc hr hloc
    have hpowm : Cat.poWM v ex (.step i1 x1) (.step i2 x2) :=
      .inl (.inl ⟨.step i2 x2, ⟨.step i1 x1, ⟨rfl, mt_Exp hr _, hWj⟩, hpo, hsl⟩,
        rfl, mt_Exp hr _, hRk⟩)
    exact hc.coWM _ ⟨_, hpowm, .inl hfr⟩
  · rw [h1, h2] at hfr
    have hne' : i2 ≠ i1 := fun e => by subst e; omega
    have := hfwd i2 i1 x2 x1 ⟨Ne.symm hag, .inr (.inr hfr)⟩ hne'
    omega

end

end CertiFFI.Card.Rules.Std.MemModel.Bridge
