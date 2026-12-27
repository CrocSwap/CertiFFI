/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Rules.Std.MemModel.Bridge.LinearizeOb
open IsaWitness.Std.MemModel.Bridge (RunTrace)
public section
/-!
# Option B (B5): Per-cycle `obs_chain` from `ConformsRunV2B`

Restricts B4's whole-run observation-equals-replay theorem (`linearize_obs_eq_replay`) to any
cycle step `R.steps[i]? = some (.cycle x)` using the `stepOffset R i` slicing lemmas from B1/B3:

* `bytesOfLog_rv_indep_acc_inst`: `(bytesOfLog cls log m acc inst).map rv` does not depend on
  `acc` or `inst`.
* `obs_chain_cycle`: under `RealizesRunV2`, `Cat.Consistent`, and `BlocksAtBoundaries` (plus
  `Covered armCls` / `InRange` on every cycle log), cycle `i`'s observed bytes equal the replay
  values of `x.log` starting from `memAt R i`:
  `(bytesOfLog armCls x.log (memAt R i) 0 0).map rv = obsList x`.
* `obs_chain_of_conformsRunV2B`: packages the above with `ConformsRunV2B C ExecutesRun` as the
  sole memory-model premise (plus `Covered armCls` / `InRange`).
* `run_userCycleSCRun_at_memAt`: combines `obs_chain_of_conformsRunV2B` with `ReadLogged p`,
  the log/obs conjuncts of `HwISA`, and `hside : Side armCls m' (memAt R i) x.log` to prove
  that Sail's run of `p` from `memAt R i` matches the hardware run and ends with
  `memAt R (i + 1)` — discharging `O-RunChain` for explicit accesses from `ConformsRunV2B`
  (named premise); walk-read agreement with `memAt R i` (`hside`) remains an input (B7).
-/

open Sail Sail.ConcurrencyInterfaceV1
open IsaWitness.Std.Kit.Closure (M St)

namespace CertiFFI.Card.Rules.Std.MemModel.Bridge
open IsaWitness.Std.MemModel IsaWitness.Std.MemModel.Bridge
set_option autoImplicit false
open IsaWitness.Std.MemModel.Bridge.Thread

/-- `(bytesOfLog cls log m acc inst).map rv` is independent of the access and instruction
counters `acc` and `inst`. -/
theorem bytesOfLog_rv_indep_acc_inst (cls : AccCls) :
    ∀ (log : List Sail.ConcurrencyInterfaceV1.Event) (m : Std.ExtHashMap Nat (BitVec 8))
      (acc1 acc2 inst1 inst2 : Nat),
      (bytesOfLog cls log m acc1 inst1).map rv = (bytesOfLog cls log m acc2 inst2).map rv
  | [], _, _, _, _, _ => rfl
  | e :: es, m, acc1, acc2, inst1, inst2 => by
    cases e with
    | memRead pa size va kd tag =>
      cases kd with
      | AK_ifetch u =>
        exact bytesOfLog_rv_indep_acc_inst cls es m acc1 acc2 (inst1 + 1) (inst2 + 1)
      | _ =>
        simp only [bytesOfLog]
        split
        · rw [List.map_append, List.map_append, rv_reads, rv_reads,
            bytesOfLog_rv_indep_acc_inst cls es m (acc1 + 1) (acc2 + 1) inst1 inst2]
        · exact bytesOfLog_rv_indep_acc_inst cls es m acc1 acc2 inst1 inst2
    | memWrite pa size va kd val tag =>
      cases val with
      | none => exact bytesOfLog_rv_indep_acc_inst cls es m acc1 acc2 inst1 inst2
      | some v =>
        simp only [bytesOfLog]
        split
        · rw [List.map_append, List.map_append, rv_writes, rv_writes,
            bytesOfLog_rv_indep_acc_inst cls es (applyEvent m _) (acc1 + 1) (acc2 + 1) inst1 inst2]
        · exact bytesOfLog_rv_indep_acc_inst cls es (applyEvent m _) acc1 acc2 inst1 inst2
    | _ => exact bytesOfLog_rv_indep_acc_inst cls es m acc1 acc2 inst1 inst2

/-- **B5 per-cycle restriction**: under `RealizesRunV2`, `Cat.Consistent`, and
`BlocksAtBoundaries` (plus `Covered armCls` and `InRange` on every cycle log), cycle `i`'s
observed bytes equal the replay values of `x.log` starting from the chained sequential memory
`memAt R i`. -/
theorem obs_chain_cycle {v : Variant} (R : RunTrace)
    (ex : CandidateExec (Conformance.RunEv R.toIface))
    (hr : Conformance.RealizesRunV2 v R.toIface ex)
    (hc : Cat.Consistent v ex)
    (hbb : Conformance.BlocksAtBoundaries v R.toIface ex)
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
  have hwhole := linearize_obs_eq_replay R ex hr hc hbb hcov hrange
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

/-- **B5 run-level theorem**: `ConformsRunV2B C ExecutesRun` (as the sole memory-model premise,
plus `Covered armCls` / `InRange` on cycle logs) implies whole-run and per-cycle
observation-equals-replay from `memAt R i`. -/
theorem obs_chain_of_conformsRunV2B (C : ChipMemConfig)
    (ExecutesRun : IsaWitness.Std.MemModel.Conformance.HwRunTrace → Prop)
    (hconf : Conformance.ConformsRunV2B C ExecutesRun)
    (R : RunTrace) (hR : ExecutesRun R.toIface)
    (hcov : ∀ x, IsaWitness.Std.MemModel.Bridge.RunStep.cycle x ∈ R.steps → ∀ e ∈ x.log, Covered armCls e)
    (hrange : ∀ x, IsaWitness.Std.MemModel.Bridge.RunStep.cycle x ∈ R.steps → ∀ e ∈ x.log, InRange e) :
    (asTrace R).bs.map rv = obsList (asTrace R) ∧
      ∀ (i : Nat) (x : HwTrace), R.steps[i]? = some (.cycle x) →
        (bytesOfLog armCls x.log (memAt R i) 0 0).map rv = obsList x := by
  obtain ⟨ex, hr, hc, hbb⟩ := hconf R.toIface hR
  exact ⟨linearize_obs_eq_replay R ex hr hc hbb hcov hrange,
    fun i x hst => obs_chain_cycle R ex hr hc hbb hcov hrange i x hst⟩

/-- **B5 → B6 bridge**: discharges `O-RunChain` for explicit accesses from `ConformsRunV2B`
(named premise); walk-read agreement with `memAt R i` (`hside`) remains an input (B7). Under
`ConformsRunV2B`, `ReadLogged p`, the log/obs conjuncts of `HwISA`, and `hside`, Sail's run of
`p` from `{s0 with mem := memAt R i}` matches the hardware run (ending with `memAt R (i + 1)`)
and logs `x.log`. -/
theorem run_userCycleSCRun_at_memAt {α : Type} (p : M α) (hp : ReadLogged p)
    (C : ChipMemConfig) (ExecutesRun : IsaWitness.Std.MemModel.Conformance.HwRunTrace → Prop)
    (hconf : Conformance.ConformsRunV2B C ExecutesRun)
    (R : RunTrace) (hR : ExecutesRun R.toIface)
    (hcov : ∀ x, IsaWitness.Std.MemModel.Bridge.RunStep.cycle x ∈ R.steps → ∀ e ∈ x.log, Covered armCls e)
    (hrange : ∀ x, IsaWitness.Std.MemModel.Bridge.RunStep.cycle x ∈ R.steps → ∀ e ∈ x.log, InRange e)
    (i : Nat) (x : HwTrace) (hst : R.steps[i]? = some (.cycle x))
    (s0 : St) (m' : Mem)
    (hlog : newEvents {s0 with mem := m'} (p {s0 with mem := m'}) = x.log)
    (hobs : (bytesOfLog armCls x.log m' 0 0).map rv = obsList x)
    (hside : Side armCls m' (memAt R i) x.log) :
    p {s0 with mem := memAt R i} = withMem (memAt R (i + 1)) (p {s0 with mem := m'}) ∧
      newEvents {s0 with mem := memAt R i} (p {s0 with mem := memAt R i}) = x.log := by
  have hchain := (obs_chain_of_conformsRunV2B C ExecutesRun hconf R hR hcov hrange).2 i x hst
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

end CertiFFI.Card.Rules.Std.MemModel.Bridge
