/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Rules.Std.MemModel.Bridge.LinearizeMT
open IsaWitness.Std.MemModel.Bridge (RunTrace)
public section
/-!
# Lane CO stage C1: N-thread observation chain (B4/B5 conclusions for N threads)

From `LinearizeMT` (shadow ordering theorems over `CrossAgentForward`):

* `linearize_sequential_MT`: the linearised single-thread execution of the shadow is
  `SinglePE.Sequential`.
* `linearize_obs_eq_replay_MT`: whole-run observation equals replay.
* `obs_chain_cycle_MT`: every cycle of every user thread observes the replay of its log from the
  chained sequential memory `memAt R i`.
* `run_userCycleSCRun_at_memAt_MT`: Sail's run of a read-logged program from `memAt R i` matches
  the hardware cycle and ends with `memAt R (i + 1)` (walk-read agreement `hside` stays an input,
  as in B5).
-/

open Sail Sail.ConcurrencyInterfaceV1
open IsaWitness.Std.Kit.Closure (M St)

namespace CertiFFI.Card.Rules.Std.MemModel.Bridge
open IsaWitness.Std.MemModel IsaWitness.Std.MemModel.Bridge
set_option autoImplicit false
open IsaWitness.Std.MemModel.Bridge.Thread

section
variable {v : Variant} {thr : Nat → Nat}

theorem linearize_sequential_MT (R : RunTrace) (ex : CandidateExec (Conformance.RunEv R.toIface))
    (hr : Conformance.RealizesRunMT v R.toIface thr ex) (hc : Cat.Consistent v ex)
    (hfwd : Conformance.CrossAgentForward R.toIface thr ex) :
    SinglePE.Sequential v
      ((asTrace R).exec (linSrc R (stShadow R ex) (stShadow_realizes hr))) where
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
    exact shadow_no_future_rf hr hc hfwd k b hk hlt hb
  no_rmw_self_rf := by
    rintro r w _ hR _ _ hrmw ⟨k, rfl, hk, rfl⟩
    have hpo : ((asTrace R).exec (linSrc R (stShadow R ex) (stShadow_realizes hr))).po
        (.inl k) (linSrc R (stShadow R ex) (stShadow_realizes hr) k) := by
      rcases hrmw with ⟨a, b, ha, hb, hlt, _⟩ | ⟨a, b, ha, hb, hlt, _⟩ <;>
        exact ⟨a, b, ha, hb, hlt⟩
    rcases hpo with ⟨a, b, ha, hb, hlt⟩
    injection ha with ha'; subst ha'
    exact shadow_no_future_rf hr hc hfwd k b hk hlt hb
  exists_rf := by
    intro r _ hR
    cases r with
    | inr a =>
      have := (R_iffT _ _ _ (.inr a)).1 hR; simp [isWr] at this
    | inl k =>
      have hk : (asTrace R).bs[k].isWrite = false := (R_iffT _ _ _ (.inl k)).1 hR
      exact ⟨linSrc R (stShadow R ex) (stShadow_realizes hr) k, k, rfl, hk, rfl⟩
  no_stale_rf := by
    rintro w1 w2 r _ _ _ _ hpo _ ⟨k, rfl, hk, rfl⟩ hco
    rcases hpo with ⟨j, k', rfl, hk', hlt⟩
    injection hk' with hk''; subst hk''
    exact shadow_no_stale_rf hr hc hfwd k j hk hlt hco

theorem linearize_obs_eq_replay_MT (R : RunTrace)
    (ex : CandidateExec (Conformance.RunEv R.toIface))
    (hr : Conformance.RealizesRunMT v R.toIface thr ex) (hc : Cat.Consistent v ex)
    (hfwd : Conformance.CrossAgentForward R.toIface thr ex)
    (hcov : ∀ x, IsaWitness.Std.MemModel.Bridge.RunStep.cycle x ∈ R.steps → ∀ e ∈ x.log, Covered armCls e)
    (hrange : ∀ x, IsaWitness.Std.MemModel.Bridge.RunStep.cycle x ∈ R.steps → ∀ e ∈ x.log, InRange e) :
    (asTrace R).bs.map rv = obsList (asTrace R) :=
  obs_eq_replay_seq v (asTrace R)
    ((asTrace R).exec (linSrc R (stShadow R ex) (stShadow_realizes hr)))
    ⟨linSrc R (stShadow R ex) (stShadow_realizes hr),
      linSrc_validSrc R (stShadow R ex) (stShadow_realizes hr), rfl⟩
    (linearize_sequential_MT R ex hr hc hfwd)
    (runLog_covered R hcov) (runLog_inRange R hrange)

/-- **C1.2 per-thread trace bridge**: every cycle of every user thread observes the replay of its
log from the chained sequential memory `memAt R i`. -/
theorem obs_chain_cycle_MT (R : RunTrace) (ex : CandidateExec (Conformance.RunEv R.toIface))
    (hr : Conformance.RealizesRunMT v R.toIface thr ex) (hc : Cat.Consistent v ex)
    (hfwd : Conformance.CrossAgentForward R.toIface thr ex)
    (hcov : ∀ x, IsaWitness.Std.MemModel.Bridge.RunStep.cycle x ∈ R.steps → ∀ e ∈ x.log, Covered armCls e)
    (hrange : ∀ x, IsaWitness.Std.MemModel.Bridge.RunStep.cycle x ∈ R.steps → ∀ e ∈ x.log, InRange e)
    (i : Nat) (x : HwTrace) (hst : R.steps[i]? = some (.cycle x)) :
    (bytesOfLog armCls x.log (memAt R i) 0 0).map rv = obsList x := by
  have hi : i < R.steps.length := Nat.lt_of_not_ge fun hge => by
    simp [List.getElem?_eq_none hge] at hst
  have hget_st : R.steps[i]'hi = .cycle x := by
    simpa [List.getElem?_eq_getElem hi] using hst
  obtain ⟨acc', inst', hrun_get⟩ := runBs_at_step R ⟨i, hi⟩
  rw [bytesOfLog_rv_indep_acc_inst armCls x.log (memAt R i) 0 acc' 0 inst']
  have hwhole := linearize_obs_eq_replay_MT R ex hr hc hfwd hcov hrange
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
  have hwhole_k := congrArg (fun l => l[stepOffset R i + k]?) hwhole
  have hlt1 : stepOffset R i + k < ((asTrace R).bs.map rv).length := by
    simpa [asTrace] using hlt_run
  have hlt2 : stepOffset R i + k < (obsList (asTrace R)).length := by
    simpa [obsList, asTrace] using hlt_run
  rw [List.getElem?_eq_getElem hlt1, List.getElem?_eq_getElem hlt2] at hwhole_k
  injection hwhole_k with hwhole_eq
  simp only [List.getElem_map, obsList, List.getElem_ofFn] at hwhole_eq ⊢
  have hw_eq : ((bytesOfLog armCls x.log (memAt R i) acc' inst')[k]'hk_b).isWrite =
      x.bs[k].isWrite :=
    (bytesOfLog_meta_indep armCls x.log (memAt R i) x.mem acc' 0 inst' 0 k hk_b).1
  have hwhole_eq' : rv ((runBs R)[stepOffset R i + k]'hlt_run) =
      if ((runBs R)[stepOffset R i + k]'hlt_run).isWrite then none
      else some (runObs R ⟨stepOffset R i + k, hlt_run⟩) := hwhole_eq
  rw [hrun_k, hobs_eq, hw_eq] at hwhole_eq'
  exact hwhole_eq'

/-- **C1 Sail-cycle consumer**: for an N-thread realisation with cross-agent forward
communication, Sail's run of a read-logged program from `memAt R i` matches the hardware cycle,
ends with `memAt R (i + 1)` and logs `x.log`. -/
theorem run_userCycleSCRun_at_memAt_MT {α : Type} (p : M α) (hp : ReadLogged p)
    (R : RunTrace) (ex : CandidateExec (Conformance.RunEv R.toIface))
    (hr : Conformance.RealizesRunMT v R.toIface thr ex) (hc : Cat.Consistent v ex)
    (hfwd : Conformance.CrossAgentForward R.toIface thr ex)
    (hcov : ∀ x, IsaWitness.Std.MemModel.Bridge.RunStep.cycle x ∈ R.steps → ∀ e ∈ x.log, Covered armCls e)
    (hrange : ∀ x, IsaWitness.Std.MemModel.Bridge.RunStep.cycle x ∈ R.steps → ∀ e ∈ x.log, InRange e)
    (i : Nat) (x : HwTrace) (hst : R.steps[i]? = some (.cycle x))
    (s0 : St) (m' : Mem)
    (hlog : newEvents {s0 with mem := m'} (p {s0 with mem := m'}) = x.log)
    (hobs : (bytesOfLog armCls x.log m' 0 0).map rv = obsList x)
    (hside : Side armCls m' (memAt R i) x.log) :
    p {s0 with mem := memAt R i} = withMem (memAt R (i + 1)) (p {s0 with mem := m'}) ∧
      newEvents {s0 with mem := memAt R i} (p {s0 with mem := memAt R i}) = x.log := by
  have hchain := obs_chain_cycle_MT R ex hr hc hfwd hcov hrange i x hst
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

end

end CertiFFI.Card.Rules.Std.MemModel.Bridge
