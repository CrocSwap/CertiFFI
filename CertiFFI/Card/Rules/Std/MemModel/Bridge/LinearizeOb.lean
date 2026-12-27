/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Rules.Std.MemModel.Bridge.LinearizeCarrier
open IsaWitness.Std.MemModel.Bridge (RunStep RunTrace)
open IsaWitness.Std.MemModel.Bridge.RunStep (atomic cycle)
public section
/-!
# Option B (B4): Linearization `co`/`rf` ordering from `Cat.Consistent` + `BlocksAtBoundaries`

Proves that for any Sail-format run `R : Bridge.RunTrace` and any multi-agent execution `ex`
satisfying `RealizesRunV2 v R.toIface ex`, `Cat.Consistent v ex`, and
`BlocksAtBoundaries v R.toIface ex`:

* `linLt_cases`: any linearized order step `j1 < j2` between non-init events is either
  intra-thread `ex.po` (same cycle, cross-cycle user, or same atomic block) OR cross-step
  `boundaryOrder R.toIface` with distinct tids (`ex.extRel` in both directions).
* `ex_co_iff_coB`: `ex.co (toRunEv R a) (toRunEv R b) ↔ Thread.coB a b`, using `Cat.Consistent.coWM`
  on same-thread pairs and `BlocksAtBoundaries` (`ob ∪ boundaryOrder` acyclicity) +
  `co_total_same_loc` on cross-agent pairs.
* `linSrc_no_future_rf`: the transported source `linSrc R ex hr k` is never a later write `j > k`
  (using `Cat.Consistent.coRW` on same-thread pairs and `rfe ⊆ ob` + `BlocksAtBoundaries` on
  cross-agent pairs; addresses reviewer-2 B3 LOW).
* `linSrc_no_stale_rf`: `linSrc R ex hr k` is never `coB`-before an earlier same-location write
  `j < k` (using `Cat.Consistent.coWM` on same-thread pairs and `fre ⊆ ob` + `BlocksAtBoundaries`
  on cross-agent pairs).
* `linearize_sequential`: `(asTrace R).exec (linSrc R ex hr)` satisfies `SinglePE.Sequential v`.
* `linearize_obs_eq_replay`: `(asTrace R).bs.map rv = obsList (asTrace R)` when all cycle logs
  are covered and in range.
-/

open Sail Sail.ConcurrencyInterfaceV1

namespace CertiFFI.Card.Rules.Std.MemModel.Bridge
open IsaWitness.Std.MemModel IsaWitness.Std.MemModel.Bridge
set_option autoImplicit false
open IsaWitness.Std.MemModel.Bridge.Thread

/-! ## Basic `ex` metadata & `sameLoc` / `ob` helpers -/

private theorem runEv_Exp {v : Variant} {R : RunTrace}
    {ex : CandidateExec (Conformance.RunEv R.toIface)}
    (hr : Conformance.RealizesRunV2 v R.toIface ex) (e : Conformance.RunEv R.toIface) :
    ex.Exp e := by
  show (ex.ev e).isExplicit = true
  rw [hr.1]; exact (runBaseEv_agree R e).2.2.1

private theorem runEv_notTag {v : Variant} {R : RunTrace}
    {ex : CandidateExec (Conformance.RunEv R.toIface)}
    (hr : Conformance.RealizesRunV2 v R.toIface ex) (e : Conformance.RunEv R.toIface) :
    ¬ ex.Tag e := by
  show (ex.ev e).isTag ≠ true
  rw [hr.1, (runBaseEv_agree R e).2.2.2.1]; decide

private theorem runEv_M {v : Variant} {R : RunTrace}
    {ex : CandidateExec (Conformance.RunEv R.toIface)}
    (hr : Conformance.RealizesRunV2 v R.toIface ex) (e : Conformance.RunEv R.toIface) :
    ex.M e := by
  show (ex.ev e).isM = true
  have h := runBaseEv_agree R e
  rw [hr.1]
  unfold Event.isM
  rw [h.1, h.2.1]
  cases fromRunEv R e with
  | inr a => simp [evOfT, Event.isW, Event.isR]
  | inl j =>
    cases (runBs R)[j].isWrite <;> simp [evOfT, Event.isW, Event.isR]

private theorem runEv_sameLoc {v : Variant} {R : RunTrace}
    {ex : CandidateExec (Conformance.RunEv R.toIface)}
    (hr : Conformance.RealizesRunV2 v R.toIface ex) {a b : Conformance.RunEv R.toIface}
    (hloc : ex.locRel v a b) : Cat.sameLoc v ex a b := by
  have hva : ∀ e : Conformance.RunEv R.toIface, Cat.eValidPA ex e :=
    fun e => .inl (.inl (runEv_M hr e))
  exact .inl ⟨b, ⟨a, ⟨rfl, hva a, fun h => runEv_notTag hr a h.1⟩, hloc⟩,
    rfl, hva b, fun h => runEv_notTag hr b h.1⟩

private theorem stepBaseEv_tid_aux (n : Nat) (st : RunStep) (y : st.toIface.evType) :
    (Conformance.stepBaseEv n st.toIface y).tid =
      if (match st with | .atomic _ _ => true | .cycle _ => false) then some (n + 1)
      else some 0 := by
  cases st with
  | atomic _ _ => rfl
  | cycle c =>
    rcases y with ⟨e0, hne⟩
    cases e0 with
    | inr _ => simp [Bridge.toIface, toExec, evOf] at hne
    | inl k =>
      simp only [Conformance.stepBaseEv, IsaWitness.Std.MemModel.Bridge.RunStep.toIface, Bool.false_eq_true, ↓reduceIte]
      split <;> simp [Bridge.toIface, toExec, evOf]

private theorem stepBaseEv_cast_ob (n : Nat) {s1 s2 : IsaWitness.Std.MemModel.Conformance.HwRunStep} (h : s1 = s2)
    (x : s1.evType) :
    Conformance.stepBaseEv n s1 x = Conformance.stepBaseEv n s2 (h ▸ x) := by
  cases h; rfl

private theorem runEv_tid_step (R : RunTrace) (i : Fin R.toIface.steps.length)
    (x : (R.toIface.steps[i]).evType) :
    (Conformance.runBaseEv R.toIface (.step i x)).tid =
      if Conformance.RunEv.isAtomic (.step i x) then some (i.val + 1) else some 0 := by
  have hstep := toIface_step_get R i
  have hat : Conformance.RunEv.isAtomic (.step i x) =
      match R.steps[stepFinOf R i] with | .atomic _ _ => true | .cycle _ => false := by
    simp only [Conformance.RunEv.isAtomic, hstep]
    cases R.steps[stepFinOf R i] <;> rfl
  rw [hat]
  change (Conformance.stepBaseEv i.val R.toIface.steps[i] x).tid = _
  rw [stepBaseEv_cast_ob i.val hstep x]
  exact stepBaseEv_tid_aux i.val (R.steps[stepFinOf R i]) (hstep ▸ x)

private theorem stepPo_of_localLt_aux (st : RunStep) (y1 y2 : st.toIface.evType)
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

private theorem stepPo_of_localLt (R : RunTrace) (i : Fin R.toIface.steps.length)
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
  exact stepPo_of_localLt_aux (R.steps[stepFinOf R i]) y1 y2 hlt

/-- Core 3-way case split for linearized order `j1 < j2` between non-init events:
either `ex.po e1 e2` (intra-step or cross-cycle user), OR `boundaryOrder R.toIface e1 e2` with
`ex.extRel e2 e1` (and `ex.extRel e1 e2`). -/
theorem linLt_cases {v : Variant} {R : RunTrace}
    {ex : CandidateExec (Conformance.RunEv R.toIface)}
    (hr : Conformance.RealizesRunV2 v R.toIface ex)
    {j1 j2 : Fin (runBs R).length} (hlt : j1.val < j2.val) :
    let e1 := toRunEv R (.inl j1)
    let e2 := toRunEv R (.inl j2)
    ex.po e1 e2 ∨ (Conformance.boundaryOrder R.toIface e1 e2 ∧ ex.extRel e2 e1) := by
  dsimp only
  have he1 : ∃ i1 x1, toRunEv R (.inl j1) = .step i1 x1 := ⟨_, _, rfl⟩
  have he2 : ∃ i2 x2, toRunEv R (.inl j2) = .step i2 x2 := ⟨_, _, rfl⟩
  rcases he1 with ⟨i1, x1, h1⟩
  rcases he2 with ⟨i2, x2, h2⟩
  rw [h1, h2]
  have hj1 : toLinIdx R i1 x1 = j1 := by
    have := fromRunEv_toRunEv R (.inl j1)
    rw [h1] at this; injection this
  have hj2 : toLinIdx R i2 x2 = j2 := by
    have := fromRunEv_toRunEv R (.inl j2)
    rw [h2] at this; injection this
  have hlt' : (toLinIdx R i1 x1).val < (toLinIdx R i2 x2).val := by
    rw [hj1, hj2]; exact hlt
  rcases (toLinIdx_lt_iff R i1 i2 x1 x2).1 hlt' with histep | ⟨rfl, hloc⟩
  · by_cases ha : Conformance.RunEv.isAtomic (.step i1 x1) = true ∨
        Conformance.RunEv.isAtomic (.step i2 x2) = true
    · right
      refine ⟨⟨histep, ha⟩, ?_⟩
      intro hint
      rcases hint with ⟨_, htid⟩
      rw [hr.1, runEv_tid_step, runEv_tid_step] at htid
      rcases ha with ha1 | ha2
      · simp only [ha1, ↓reduceIte] at htid
        by_cases ha2' : Conformance.RunEv.isAtomic (.step i2 x2) = true
        · simp only [ha2', ↓reduceIte] at htid
          injection htid with heq; omega
        · simp only [ha2', Bool.false_eq_true, ↓reduceIte] at htid
          injection htid with heq; omega
      · simp only [ha2, ↓reduceIte] at htid
        by_cases ha1' : Conformance.RunEv.isAtomic (.step i1 x1) = true
        · simp only [ha1', ↓reduceIte] at htid
          injection htid with heq; omega
        · simp only [ha1', Bool.false_eq_true, ↓reduceIte] at htid
          injection htid with heq; omega
    · left
      have ha1 : Conformance.RunEv.isAtomic (.step i1 x1) = false :=
        Bool.eq_false_iff.2 (fun h => ha (.inl h))
      have ha2 : Conformance.RunEv.isAtomic (.step i2 x2) = false :=
        Bool.eq_false_iff.2 (fun h => ha (.inr h))
      have hne : i1 ≠ i2 := fun heq => by subst heq; exact Nat.lt_irrefl _ histep
      rw [hr.2.1]
      simp only [Conformance.runPo, hne, ↓reduceDIte]
      simp only [Conformance.RunEv.isAtomic] at ha1 ha2
      cases hs1 : R.toIface.steps[i1] <;> simp [hs1] at ha1
      cases hs2 : R.toIface.steps[i2] <;> simp [hs2] at ha2
      exact histep
  · left
    rw [hr.2.1]
    simp only [Conformance.runPo, ↓reduceDIte]
    exact stepPo_of_localLt R i1 x1 x2 hloc

private theorem ob_of_obs_rf {v : Variant} {R : RunTrace}
    {ex : CandidateExec (Conformance.RunEv R.toIface)}
    (hr : Conformance.RealizesRunV2 v R.toIface ex) {a b : Conformance.RunEv R.toIface}
    (hrf : ex.rf a b) (hext : ex.extRel a b) : Cat.ob v ex a b := by
  have hobs : Cat.obs ex a b :=
    .inl ⟨b, .inl ⟨b, ⟨a, ⟨rfl, runEv_Exp hr a, runEv_M hr a⟩, hrf, hext⟩,
      rfl, runEv_Exp hr b, runEv_M hr b⟩, .inr rfl⟩
  exact .single (.inr hobs)

private theorem ob_of_obs_ca {v : Variant} {R : RunTrace}
    {ex : CandidateExec (Conformance.RunEv R.toIface)}
    (hr : Conformance.RealizesRunV2 v R.toIface ex) {a b : Conformance.RunEv R.toIface}
    (hca : ex.ca a b) (hext : ex.extRel a b) : Cat.ob v ex a b := by
  have hobs : Cat.obs ex a b :=
    .inl ⟨b, .inr ⟨b, ⟨a, ⟨rfl, runEv_Exp hr a, runEv_M hr a⟩, hca, hext⟩,
      rfl, runEv_Exp hr b, runEv_M hr b⟩, .inr rfl⟩
  exact .single (.inr hobs)

private theorem bb_contra {v : Variant} {R : RunTrace}
    {ex : CandidateExec (Conformance.RunEv R.toIface)}
    (hbb : Conformance.BlocksAtBoundaries v R.toIface ex)
    {a b : Conformance.RunEv R.toIface}
    (hbd : Conformance.boundaryOrder R.toIface a b) (hob : Cat.ob v ex b a) : False :=
  hbb a (.tail (.single (.inr hbd)) (.inl hob))

/-! ## `co` transport (`ex.co ↔ coB`) -/

/-- Forward direction: linearized `coB a b` implies `ex.co (toRunEv R a) (toRunEv R b)`. -/
theorem ex_co_of_coB {v : Variant} {R : RunTrace}
    {ex : CandidateExec (Conformance.RunEv R.toIface)}
    (hr : Conformance.RealizesRunV2 v R.toIface ex)
    (hc : Cat.Consistent v ex)
    (hbb : Conformance.BlocksAtBoundaries v R.toIface ex)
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
    | inr addr =>
      have ht := hmin _ _ hba
      simp [hr.1, toRunEv, Conformance.runBaseEv] at ht
    | inl j1 =>
      cases b with
      | inr _ => simp [coB] at hco
      | inl j2 =>
        rcases linLt_cases hr hco.2.2.2 with hpo | ⟨hbd, hext⟩
        · have hsl : Cat.sameLoc v ex (toRunEv R (.inl j1)) (toRunEv R (.inl j2)) :=
            runEv_sameLoc hr hloc
          have hpowm : Cat.poWM v ex (toRunEv R (.inl j1)) (toRunEv R (.inl j2)) :=
            .inr ⟨toRunEv R (.inl j2),
              ⟨toRunEv R (.inl j1), ⟨rfl, runEv_Exp hr _, hWa⟩, hpo, hsl⟩,
              rfl, runEv_Exp hr _, hWb⟩
          exact hc.coWM _ ⟨_, hpowm, .inr hba⟩
        · exact bb_contra hbb hbd (ob_of_obs_ca hr (.inr hba) hext)

/-- **B4 Theorem 1**: `ex.co` on `toRunEv R` is equivalent to linearized `coB`. -/
theorem ex_co_iff_coB {v : Variant} {R : RunTrace}
    {ex : CandidateExec (Conformance.RunEv R.toIface)}
    (hr : Conformance.RealizesRunV2 v R.toIface ex)
    (hc : Cat.Consistent v ex)
    (hbb : Conformance.BlocksAtBoundaries v R.toIface ex)
    (a b : BEv (runBs R)) :
    ex.co (toRunEv R a) (toRunEv R b) ↔ coB a b := by
  have hwf := hr.2.2.2.2.2.2.2.2.2.2.2.2
  refine ⟨fun hco => ?_, ex_co_of_coB hr hc hbb⟩
  obtain ⟨hWa, hWb, hloc⟩ := hwf.co_loc _ _ hco
  rw [runEv_W_iff hr, fromRunEv_toRunEv] at hWa hWb
  rw [runEv_locRel_iff hr, fromRunEv_toRunEv, fromRunEv_toRunEv] at hloc
  have hne : a ≠ b := fun heq => by subst heq; exact hwf.co_irrefl _ hco
  have htot := (toExec_wellFormed (bs := runBs R) v (memFn R.init)).co_total_same_loc a b
    ((W_iff (memFn R.init) a).2 hWa) ((W_iff (memFn R.init) b).2 hWb)
    ((locRel_iff v (memFn R.init) a b).2 hloc) hne
  rcases htot with hab | hba
  · exact hab
  · exact (hwf.co_irrefl _ (hwf.co_trans _ _ _ hco (ex_co_of_coB hr hc hbb hba))).elim

/-! ## `no_future_rf` and `no_stale_rf` for `linSrc` -/

/-- **B4 Theorem 2**: `linSrc R ex hr k` is never a later write `j > k` (uses `coRW` for
same-thread and `rfe ⊆ ob` + `BlocksAtBoundaries` for cross-agent). -/
theorem linSrc_no_future_rf {v : Variant} {R : RunTrace}
    {ex : CandidateExec (Conformance.RunEv R.toIface)}
    (hr : Conformance.RealizesRunV2 v R.toIface ex)
    (hc : Cat.Consistent v ex)
    (hbb : Conformance.BlocksAtBoundaries v R.toIface ex)
    (k j : Fin (runBs R).length) (hk : (runBs R)[k].isWrite = false) (hlt : k.val < j.val) :
    linSrc R ex hr k ≠ .inl j := by
  intro heq
  have hrf := linSrc_rf R ex hr k hk
  rw [heq] at hrf
  have hwf := hr.2.2.2.2.2.2.2.2.2.2.2.2
  obtain ⟨hWj, hRk, hloc⟩ := hwf.rf_type _ _ hrf
  rcases linLt_cases hr hlt with hpo | ⟨hbd, hext⟩
  · have hloc' : ex.locRel v (toRunEv R (.inl k)) (toRunEv R (.inl j)) := by
      rw [runEv_locRel_iff hr, fromRunEv_toRunEv, fromRunEv_toRunEv] at hloc ⊢
      exact hloc.symm
    have hsl := runEv_sameLoc hr hloc'
    have hporw : Cat.poRW v ex (toRunEv R (.inl k)) (toRunEv R (.inl j)) :=
      .inl (.inl ⟨toRunEv R (.inl j),
        ⟨toRunEv R (.inl k), ⟨rfl, runEv_Exp hr _, hRk⟩, hpo, hsl⟩,
        rfl, runEv_Exp hr _, hWj⟩)
    exact hc.coRW _ ⟨_, hporw, hrf⟩
  · exact bb_contra hbb hbd (ob_of_obs_rf hr hrf hext)

/-- **B4 Theorem 3**: `linSrc R ex hr k` is never `coB`-before an earlier same-location write
`j < k` (uses `coWM` for same-thread and `fre ⊆ ob` + `BlocksAtBoundaries` for cross-agent). -/
theorem linSrc_no_stale_rf {v : Variant} {R : RunTrace}
    {ex : CandidateExec (Conformance.RunEv R.toIface)}
    (hr : Conformance.RealizesRunV2 v R.toIface ex)
    (hc : Cat.Consistent v ex)
    (hbb : Conformance.BlocksAtBoundaries v R.toIface ex)
    (k j : Fin (runBs R).length) (hk : (runBs R)[k].isWrite = false)
    (hlt : j.val < k.val) :
    ¬ coB (linSrc R ex hr k) (.inl j) := by
  intro hcoB
  have hrf := linSrc_rf R ex hr k hk
  have hco := ex_co_of_coB hr hc hbb hcoB
  have hfr : ex.fr (toRunEv R (.inl k)) (toRunEv R (.inl j)) :=
    ⟨toRunEv R (linSrc R ex hr k), hrf, hco⟩
  have hwf := hr.2.2.2.2.2.2.2.2.2.2.2.2
  have hRk : ex.R (toRunEv R (.inl k)) := (hwf.rf_type _ _ hrf).2.1
  have hWj : ex.W (toRunEv R (.inl j)) := (hwf.co_loc _ _ hco).2.1
  have hloc : ex.locRel v (toRunEv R (.inl j)) (toRunEv R (.inl k)) := by
    have h1 := (hwf.rf_type _ _ hrf).2.2
    have h2 := (hwf.co_loc _ _ hco).2.2
    rw [runEv_locRel_iff hr, fromRunEv_toRunEv, fromRunEv_toRunEv] at h1 h2 ⊢
    exact h2.symm.trans h1
  rcases linLt_cases hr hlt with hpo | ⟨hbd, hext⟩
  · have hsl := runEv_sameLoc hr hloc
    have hpowm : Cat.poWM v ex (toRunEv R (.inl j)) (toRunEv R (.inl k)) :=
      .inl (.inl ⟨toRunEv R (.inl k),
        ⟨toRunEv R (.inl j), ⟨rfl, runEv_Exp hr _, hWj⟩, hpo, hsl⟩,
        rfl, runEv_Exp hr _, hRk⟩)
    exact hc.coWM _ ⟨_, hpowm, .inl hfr⟩
  · exact bb_contra hbb hbd (ob_of_obs_ca hr (.inl hfr) hext)

/-! ## **B4 Conclusion**: `linearize_sequential` & `linearize_obs_eq_replay` -/

/-- **B4 main theorem (`linearize`)**: given a multi-agent `RealizesRunV2` execution `ex`
satisfying `Cat.Consistent` and `BlocksAtBoundaries`, the linearized single-thread execution
`(asTrace R).exec (linSrc R ex hr)` is `SinglePE.Sequential v`. -/
theorem linearize_sequential {v : Variant} (R : RunTrace)
    (ex : CandidateExec (Conformance.RunEv R.toIface))
    (hr : Conformance.RealizesRunV2 v R.toIface ex)
    (hc : Cat.Consistent v ex)
    (hbb : Conformance.BlocksAtBoundaries v R.toIface ex) :
    SinglePE.Sequential v ((asTrace R).exec (linSrc R ex hr)) where
  co_iff_po := by
    intro w1 w2 hp1 hp2 _ hw1 _ hw2 _ hloc _
    cases w1 with
    | inr _ => simp [SinglePE.isPE, HwTrace.exec, traceExec, evOfT] at hp1
    | inl j1 =>
      cases w2 with
      | inr _ => simp [SinglePE.isPE, HwTrace.exec, traceExec, evOfT] at hp2
      | inl j2 =>
        have h1 : (asTrace R).bs[j1].isWrite = true := (W_iffT _ _ _ _).1 hw1
        have h2 : (asTrace R).bs[j2].isWrite = true := (W_iffT _ _ _ _).1 hw2
        have hl : (asTrace R).bs[j1].addr = (asTrace R).bs[j2].addr :=
          (locRel_iffT _ _ _ v _ _).1 hloc
        constructor
        · intro hco; exact ⟨j1, j2, rfl, rfl, hco.2.2.2⟩
        · rintro ⟨a, b, ha, hb, hlt⟩
          injection ha with ha'; injection hb with hb'; subst ha' hb'
          exact ⟨h1, h2, hl, hlt⟩
  no_future_rf := by
    rintro r w _ hR _ _ hpo _ ⟨k, rfl, hk, rfl⟩
    rcases hpo with ⟨a, b, ha, hb, hlt⟩
    injection ha with ha'; subst ha'
    exact linSrc_no_future_rf hr hc hbb k b hk hlt hb
  no_rmw_self_rf := by
    rintro r w _ hR _ _ hrmw ⟨k, rfl, hk, rfl⟩
    have hpo : ((asTrace R).exec (linSrc R ex hr)).po (.inl k) (linSrc R ex hr k) := by
      rcases hrmw with ⟨a, b, ha, hb, hlt, _⟩ | ⟨a, b, ha, hb, hlt, _⟩ <;>
        exact ⟨a, b, ha, hb, hlt⟩
    rcases hpo with ⟨a, b, ha, hb, hlt⟩
    injection ha with ha'; subst ha'
    exact linSrc_no_future_rf hr hc hbb k b hk hlt hb
  exists_rf := by
    intro r _ hR
    cases r with
    | inr a =>
      have := (R_iffT _ _ _ (.inr a)).1 hR; simp [isWr] at this
    | inl k =>
      have hk : (asTrace R).bs[k].isWrite = false := (R_iffT _ _ _ (.inl k)).1 hR
      exact ⟨linSrc R ex hr k, k, rfl, hk, rfl⟩
  no_stale_rf := by
    rintro w1 w2 r _ _ _ _ hpo _ ⟨k, rfl, hk, rfl⟩ hco
    rcases hpo with ⟨j, k', rfl, hk', hlt⟩
    injection hk' with hk''; subst hk''
    exact linSrc_no_stale_rf hr hc hbb k j hk hlt hco

/-- **B4 corollary**: under `RealizesRunV2` + `Cat.Consistent` + `BlocksAtBoundaries` (plus
coverage and range on every cycle log), every read byte of the linearized run `asTrace R` observes
the replay value (`(asTrace R).bs.map rv = obsList (asTrace R)`). -/
theorem linearize_obs_eq_replay {v : Variant} (R : RunTrace)
    (ex : CandidateExec (Conformance.RunEv R.toIface))
    (hr : Conformance.RealizesRunV2 v R.toIface ex)
    (hc : Cat.Consistent v ex)
    (hbb : Conformance.BlocksAtBoundaries v R.toIface ex)
    (hcov : ∀ x, IsaWitness.Std.MemModel.Bridge.RunStep.cycle x ∈ R.steps → ∀ e ∈ x.log, Covered armCls e)
    (hrange : ∀ x, IsaWitness.Std.MemModel.Bridge.RunStep.cycle x ∈ R.steps → ∀ e ∈ x.log, InRange e) :
    (asTrace R).bs.map rv = obsList (asTrace R) :=
  obs_eq_replay_seq v (asTrace R) ((asTrace R).exec (linSrc R ex hr))
    ⟨linSrc R ex hr, linSrc_validSrc R ex hr, rfl⟩
    (linearize_sequential R ex hr hc hbb)
    (runLog_covered R hcov) (runLog_inRange R hrange)

end CertiFFI.Card.Rules.Std.MemModel.Bridge
