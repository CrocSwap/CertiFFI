/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Rules.Release.Export.MemModelRunMT
public import IsaWitness.Release.Export.MemModelC2
public import IsaWitness.Std.MemModel.Export.InstructionData.DRFSC
public import IsaWitness.Std.MemModel.Export.InstructionData.SinglePE
public import CertiFFI.Card.Rules.Std.MemModel.Export.Concurrency
open IsaWitness.Std.MemModel.Bridge (agentTid_step_isSome fromRunEv fromRunEv_injective mt_Exp mt_extRel_of_agent mt_notTag mt_ob_of_ca mt_ob_of_rf mtxLift mtxLift_realizes poMT_imp poMT_of runEv_R_iff runEv_locRel_iff shadow_R_iff shadow_locRel_iff stShadow_realizes)
open IsaWitness.Std.MemModel.Conformance.RunEv (init step)
open IsaWitness.Release.Export.MemModelRunB (SailRunB)
open IsaWitness.Std.MemModel.Bridge (RunTrace)
public section
/-!
# Release Export: concurrency consumers (Lane CO, stages C2 and C3)

Combines the N-thread bridge (`Bridge.Export.Concurrency`) with the cat-level theorems
(`DRFSC`, `Atomic`):

* `runMT_multiPE` (C3.1): every N-thread realisation of a bridge run is a `DRFSC.MultiPEExec`;
  `runMTX_multiPE` for realisations with run-level exclusive pairs (via `mtxLift`, since
  `MultiPEExec` does not mention `rmw`).
* `lxsx_run_atomic` (C2.3): a successful store-exclusive byte reads, through its paired
  load-exclusive, from the immediate `co`-predecessor of its write (no write intervenes).
* `drf_sc_run` (C3.2): DRF-SC per N-thread run execution; `local_drf_run`: local DRF.
* `crossAgentForward_of_drf` (C3.3): DRF plus an hb-compatible step order gives
  `CrossAgentForward`, the ordering fact of the C1 trace bridge.
* `crossAgentForward_of_atomic_drf` and `seqAArch64_memory_of_run_weak` (the weak-memory claim):
  atomic OS/environment steps boundary-ordered (`ConformsRunMTA`), user-thread events data-race
  free, and an hb-compatible step order give Option B's `SeqRunMemB` for every executed run.
* `seqAArch64_memory_of_run_DRF`: the same from `ConformsRunMT` and GLOBAL data-race freedom
  (which includes OS writes, so it is usable only for runs whose OS steps race with nothing).
-/

open CertiFFI.Card.Rules.Std.MemModel
open CertiFFI.Card.Rules.Release.Export.MemModelRunB
open IsaWitness.Release.Export.MemModelRunB.SailRunB
open IsaWitness.Release.Export.MemModelRunB.SailStepB
open CertiFFI.Card.Rules.Release.Export.MemModelRunMT
open IsaWitness.Std.MemModel.Atomic
open CertiFFI.Card.Rules.Std.MemModel.Bridge
open IsaWitness.Std.MemModel.Bridge.RunTrace
open CertiFFI.Card.Rules.Std.MemModel.Conformance
open IsaWitness.Std.MemModel.Conformance.RunEv
namespace CertiFFI.Card.Rules.Release.Export.MemModelConcurrency
set_option autoImplicit false
open IsaWitness.Std.MemModel IsaWitness.Std.MemModel.Bridge IsaWitness.Std.MemModel.Bridge.Thread
open CertiFFI.Card.Rules.Release.Export.MemModelRunB CertiFFI.Card.Rules.Release.Export.MemModelRunMT

section
variable {R : RunTrace} {thr : Nat → Nat}

/-- **C3.1**: every N-thread realisation of a bridge run is a multi-PE EL0 execution. -/
theorem runMT_multiPE {v : Variant} (ex : CandidateExec (IsaWitness.Std.MemModel.Conformance.RunEv R.toIface))
    (hr : IsaWitness.Std.MemModel.Conformance.RealizesRunMT v R.toIface thr ex) : DRFSC.MultiPEExec v ex := by
  have hrS := stShadow_realizes hr
  have hev := hr.1
  have hpo := hr.2.1
  have htid : ∀ e, (ex.ev e).tid = IsaWitness.Std.MemModel.Conformance.RunEv.agentTid thr e := fun e => by rw [hev]; rfl
  have hstep_of_some : ∀ e, (ex.ev e).tid.isSome = true →
      ∃ j, fromRunEv R e = .inl j := by
    intro e h
    cases e with
    | init _ => rw [htid] at h; simp [IsaWitness.Std.MemModel.Conformance.RunEv.agentTid] at h
    | step i x => exact ⟨_, rfl⟩
  refine
    { po_int := ?_, po_irrefl := ?_, po_trans := ?_, po_total_int := ?_, init_co_min := ?_,
      read_pe := ?_, all_exp_m := fun a _ => mt_Exp hr a, no_tag := fun a => mt_notTag hr a,
      locRel_trans := ?_, rf_total := hr.2.2.2.2.2.2.2.2.2.2.1, rf_val := hr.2.2.2.2.2.2.2.2.2.1 }
  · intro a b h
    rw [hpo] at h
    obtain ⟨j1, j2, ha, hb, hag, _⟩ := poMT_imp h
    refine ⟨?_, by rw [htid, htid, hag]⟩
    rw [htid]
    cases a with
    | init _ => simp [fromRunEv] at ha
    | step i x => exact agentTid_step_isSome i x
  · intro a h
    rw [hpo] at h
    obtain ⟨j1, j2, ha, hb, _, hlt⟩ := poMT_imp h
    rw [ha] at hb; injection hb with hb; subst hb; exact Nat.lt_irrefl _ hlt
  · intro a b c h1 h2
    rw [hpo] at h1 h2 ⊢
    obtain ⟨j1, j2, ha, hb, hag1, hlt1⟩ := poMT_imp h1
    obtain ⟨j2', j3, hb', hc, hag2, hlt2⟩ := poMT_imp h2
    rw [hb] at hb'; injection hb' with hb'; subst hb'
    exact poMT_of (hag1.trans hag2) ha hc (Nat.lt_trans hlt1 hlt2)
  · intro a b hint _ _ _ _ hne
    rw [hpo]
    have hag : IsaWitness.Std.MemModel.Conformance.RunEv.agentTid thr a = IsaWitness.Std.MemModel.Conformance.RunEv.agentTid thr b := by
      rw [← htid, ← htid]; exact hint.2
    obtain ⟨j1, ha⟩ := hstep_of_some a hint.1
    obtain ⟨j2, hb⟩ := hstep_of_some b (hint.2 ▸ hint.1)
    have hj : j1 ≠ j2 := fun h => by
      subst h; exact hne (fromRunEv_injective R (ha.trans hb.symm))
    rcases Nat.lt_or_gt_of_ne (fun h => hj (Fin.ext h)) with h | h
    · exact .inl (poMT_of hag ha hb h)
    · exact .inr (poMT_of hag.symm hb ha h)
  · intro a b hco
    exact hr.2.2.2.2.2.2.2.2.2.2.2.1 a b hco
  · intro r hR
    show (ex.ev r).tid.isSome = true
    rw [htid]
    cases r with
    | init a =>
      have := (shadow_R_iff hr _).2 hR
      rw [runEv_R_iff hrS] at this
      simp [fromRunEv, isWr] at this
    | step i x => exact agentTid_step_isSome i x
  · intro a b c h1 h2
    rw [← shadow_locRel_iff hr, runEv_locRel_iff hrS] at h1 h2 ⊢
    exact h1.trans h2

/-- `MultiPEExec` for run executions with run-level exclusive pairs. -/
theorem runMTX_multiPE {v : Variant} (ex : CandidateExec (IsaWitness.Std.MemModel.Conformance.RunEv R.toIface))
    (hX : IsaWitness.Std.MemModel.Conformance.RealizesRunMTX v R.toIface thr ex) : DRFSC.MultiPEExec v ex :=
  have h := runMT_multiPE (mtxLift R ex) (mtxLift_realizes hX)
  { po_int := h.po_int, po_irrefl := h.po_irrefl, po_trans := h.po_trans,
    po_total_int := h.po_total_int, init_co_min := h.init_co_min, read_pe := h.read_pe,
    all_exp_m := h.all_exp_m, no_tag := h.no_tag, locRel_trans := h.locRel_trans,
    rf_total := h.rf_total, rf_val := h.rf_val }

/-- **C2.3**: a successful store-exclusive byte reads, through its paired load-exclusive, from the
immediate `co`-predecessor of its write: no write at all (of any agent) intervenes in `co`.

Side condition `NoPoInterveningWrite` (no same-thread write to the location between the pair in
`po`) is trace-decidable and needed: the cat `atomic` axiom exempts `fri;[W];coi`, and the
effect of such a store on the local monitor is IMPLEMENTATION DEFINED.

CONDITIONAL (burn-5 r1 H4): `RealizesRunMTX` puts run-level LDXR/STXR pairs into `rmw`, so a
hardware execution satisfies `Cat.Consistent` with those edges only if a failed store-exclusive
logs no write: the named OPEN obligation `Bridge.StxrFailPathNoExplicitWrite`. -/
theorem lxsx_run_atomic {v : Variant} (ex : CandidateExec (IsaWitness.Std.MemModel.Conformance.RunEv R.toIface))
    (hX : IsaWitness.Std.MemModel.Conformance.RealizesRunMTX v R.toIface thr ex) (hc : Cat.Consistent v ex)
    {r w : IsaWitness.Std.MemModel.Conformance.RunEv R.toIface} (hp : IsaWitness.Std.MemModel.Conformance.runLxsxMT R.toIface thr r w)
    (hnone : IsaWitness.Std.MemModel.Conformance.NoPoInterveningWrite v ex r w)
    {w0 : IsaWitness.Std.MemModel.Conformance.RunEv R.toIface} (hrf : ex.rf w0 r) :
    ex.co w0 w ∧ ∀ w', ex.co w0 w' → ¬ ex.co w' w := by
  have hrmw : ex.rmw r w := by rw [hX.2.2.1]; exact .inr hp
  exact IsaWitness.Std.MemModel.Atomic.rmw_reads_co_pred (runMTX_multiPE ex hX) hX.2.2.2.2.2.2.2.2.2.2.2.2 hc hrmw
    hnone hrf

/-- **C3.2**: DRF-SC for N-thread run executions. -/
theorem drf_sc_run {v : Variant} (ex : CandidateExec (IsaWitness.Std.MemModel.Conformance.RunEv R.toIface))
    (hr : IsaWitness.Std.MemModel.Conformance.RealizesRunMT v R.toIface thr ex) (hc : Cat.Consistent v ex)
    (hdrf : DRFSC.DataRaceFree v ex) : DRFSC.SequentiallyConsistent ex :=
  DRFSC.drf_sc v ex (runMT_multiPE ex hr) hr.2.2.2.2.2.2.2.2.2.2.2.2 hc hdrf

/-- **C3.3**: data-race freedom plus a step order compatible with happens-before gives the C1
bridge's ordering fact, so `obs_chain_cycle_MT` applies under the weak premise alone. -/
theorem crossAgentForward_of_drf {v : Variant} (ex : CandidateExec (IsaWitness.Std.MemModel.Conformance.RunEv R.toIface))
    (hr : IsaWitness.Std.MemModel.Conformance.RealizesRunMT v R.toIface thr ex) (hc : Cat.Consistent v ex)
    (hdrf : DRFSC.DataRaceFree v ex)
    (hcompat : IsaWitness.Std.MemModel.Conformance.StepForward R.toIface (DRFSC.hb ex)) :
    IsaWitness.Std.MemModel.Conformance.CrossAgentForward R.toIface thr ex := by
  intro i j a b hrel hne
  obtain ⟨_, hrel⟩ := hrel
  have hsc : DRFSC.scStep ex (.step i a) (.step j b) := by
    rcases hrel with h | h | h
    · exact .inr (.inl h)
    · exact .inr (.inr (.inl h))
    · exact .inr (.inr (.inr h))
  have hhb := DRFSC.scStep_sub_hbInit v ex (runMT_multiPE ex hr) hr.2.2.2.2.2.2.2.2.2.2.2.2 hc
    hdrf _ _ hsc
  rcases hhb with ⟨hinit, _⟩ | ⟨_, _, hhb⟩
  · exfalso
    have h : (ex.ev (.step i a)).tid = none := hinit
    rw [hr.1] at h
    have := agentTid_step_isSome (thr := thr) i a
    simp_all [IsaWitness.Std.MemModel.Conformance.runBaseEvMT]
  · exact hcompat i j a b hhb hne

/-- **C3 local DRF on runs**: on any event set `P` free of data races, every `rf`, `co` and `fr`
edge between `P`-events of an N-thread run execution is in happens-before (with initial writes
first). Races outside `P` (e.g. a seqlock's data region) do not affect `P`. -/
theorem local_drf_run {v : Variant} (ex : CandidateExec (IsaWitness.Std.MemModel.Conformance.RunEv R.toIface))
    (hr : IsaWitness.Std.MemModel.Conformance.RealizesRunMT v R.toIface thr ex) (hc : Cat.Consistent v ex)
    {P : IsaWitness.Std.MemModel.Conformance.RunEv R.toIface → Prop} (hdrf : DRFSC.DataRaceFreeAt v ex P) :
    (∀ w r, P w → P r → ex.rf w r → DRFSC.hbInit ex w r) ∧
    (∀ w₁ w₂, P w₁ → P w₂ → ex.co w₁ w₂ → DRFSC.hbInit ex w₁ w₂) ∧
    (∀ r w, P r → P w → ex.fr r w → DRFSC.hbInit ex r w) :=
  DRFSC.local_drf v ex (runMT_multiPE ex hr) hr.2.2.2.2.2.2.2.2.2.2.2.2 hc hdrf

/-- **C1+C3 weak route** (burn-5 r1 H1/H2): cross-agent communication goes forward in step order
when (i) the atomic OS/environment steps are boundary-ordered with every other step
(`BlocksAtAtomicMT`, the Option B justification), (ii) the USER-thread events are data-race free
(`DataRaceFreeAt` on `RunEv.IsUser`: OS writes are not required to be hb-ordered), and (iii) the
step order is compatible with happens-before. User threads are not boundary-ordered with each
other, so weak user-thread outcomes are not excluded by a premise. -/
theorem crossAgentForward_of_atomic_drf {v : Variant}
    (ex : CandidateExec (IsaWitness.Std.MemModel.Conformance.RunEv R.toIface))
    (hr : IsaWitness.Std.MemModel.Conformance.RealizesRunMT v R.toIface thr ex) (hc : Cat.Consistent v ex)
    (hba : IsaWitness.Std.MemModel.Conformance.BlocksAtAtomicMT v R.toIface ex)
    (hdrf : DRFSC.DataRaceFreeAt v ex IsaWitness.Std.MemModel.Conformance.RunEv.IsUser)
    (hcompat : IsaWitness.Std.MemModel.Conformance.StepForward R.toIface (DRFSC.hb ex)) :
    IsaWitness.Std.MemModel.Conformance.CrossAgentForward R.toIface thr ex := by
  intro i j a b hrel hne
  obtain ⟨hag, hrel⟩ := hrel
  by_cases hu : IsaWitness.Std.MemModel.Conformance.RunEv.IsUser (.step i a) ∧ IsaWitness.Std.MemModel.Conformance.RunEv.IsUser (.step j b)
  · obtain ⟨hrfh, hcoh, hfrh⟩ := local_drf_run ex hr hc hdrf
    have hhb : DRFSC.hbInit ex (.step i a) (.step j b) := by
      rcases hrel with h | h | h
      · exact hrfh _ _ hu.1 hu.2 h
      · exact hcoh _ _ hu.1 hu.2 h
      · exact hfrh _ _ hu.1 hu.2 h
    rcases hhb with ⟨hinit, _⟩ | ⟨_, _, hhb⟩
    · exfalso
      have h : (ex.ev (.step i a)).tid = none := hinit
      rw [hr.1] at h
      have := agentTid_step_isSome (thr := thr) i a
      simp_all [IsaWitness.Std.MemModel.Conformance.runBaseEvMT]
    · exact hcompat i j a b hhb hne
  · rcases Nat.lt_or_ge i.val j.val with h | h
    · exact h
    · exfalso
      have hji : j.val < i.val := by
        have : i.val ≠ j.val := fun e => hne (Fin.ext e)
        omega
      have hbd : IsaWitness.Std.MemModel.Conformance.atomicBoundaryOrderMT R.toIface (.step j b) (.step i a) := by
        refine ⟨hji, ?_⟩
        by_cases h1 : IsaWitness.Std.MemModel.Conformance.RunEv.IsUser (.step i a)
        · exact .inl (fun h2 => hu ⟨h1, h2⟩)
        · exact .inr h1
      have hext := mt_extRel_of_agent hr hag
      have hob : Cat.ob v ex (.step i a) (.step j b) := by
        rcases hrel with hrf | hco | hfr
        · exact mt_ob_of_rf hr hrf hext
        · exact mt_ob_of_ca hr (.inr hco) hext
        · exact mt_ob_of_ca hr (.inl hfr) hext
      exact hba _ (.tail (.single (.inr hbd)) (.inl hob))

end

/-- **C3 Release consumer, global DRF**: from the weak N-thread premise `ConformsRunMT`,
program-level data-race freedom (every consistent realisation is `DataRaceFree`) and a step order
compatible with happens-before in every consistent realisation, every cycle of every user thread
runs Sail's `__TopLevel` from the chained sequential memory.

Caveat (burn-5 r1 H2): global `DataRaceFree` includes the atomic OS/environment steps' writes,
which have no `po` or `hb` edge to user events, so it fails for runs where a syscall writes a
location a thread later accesses. Use `seqAArch64_memory_of_run_weak` for such runs.

Known defect: `ConformsRunMT` lets each piece of a store be written exactly once. As we read its manual, Arm
allows a store made of several pieces to run again. If two threads write the same bytes without a lock, the
assumption can therefore be false on a real chip, and then this theorem says nothing. See "Known defect" in
the newest `docs/TRUST-BASE.md` of IsaWitness. -/
theorem seqAArch64_memory_of_run_DRF {real : Type} [Sail.SailReal real] (C : ChipMemConfig)
    (ExecutesRun : SailRunB → (Nat → Nat) → Prop)
    (StepOK : IsaWitness.Std.MemModel.Conformance.HwRunTrace → Nat → Prop)
    (hC2 : IsaWitness.Std.MemModel.Conformance.ConformsRunMT C (RunOfMT ExecutesRun))
    (hdrf : ∀ R thr, ExecutesRun R thr →
      ∀ ex : CandidateExec (IsaWitness.Std.MemModel.Conformance.RunEv R.toBridge.toIface),
        IsaWitness.Std.MemModel.Conformance.RealizesRunMT C.variant R.toBridge.toIface thr ex →
        Cat.Consistent C.variant ex →
          DRFSC.DataRaceFree C.variant ex ∧
            IsaWitness.Std.MemModel.Conformance.StepForward R.toBridge.toIface (DRFSC.hb ex))
    (hlog : ∀ R thr, ExecutesRun R thr → ∀ (i : Nat) x s0 m',
      R.steps[i]? = some (IsaWitness.Release.Export.MemModelRunB.SailStepB.cycle x s0 m') →
      newEvents {s0 with mem := m'}
        (ArmFull.Functions.__TopLevel (real := real) () {s0 with mem := m'}) = x.log)
    (hobs : ∀ R thr, ExecutesRun R thr → ∀ (i : Nat) x s0 m',
      R.steps[i]? = some (IsaWitness.Release.Export.MemModelRunB.SailStepB.cycle x s0 m') →
      (Thread.bytesOfLog Thread.armCls x.log m' 0 0).map rv = obsList x)
    (hside : ∀ R thr, ExecutesRun R thr → ∀ (i : Nat) x s0 m',
      R.steps[i]? = some (IsaWitness.Release.Export.MemModelRunB.SailStepB.cycle x s0 m') → SideAt R i x m')
    (hcov : ∀ R thr, ExecutesRun R thr → ∀ (i : Nat) x s0 m',
      R.steps[i]? = some (IsaWitness.Release.Export.MemModelRunB.SailStepB.cycle x s0 m') →
      ∀ e ∈ x.log, Thread.Covered Thread.armCls e)
    (hrange : ∀ R thr, ExecutesRun R thr → ∀ (i : Nat) x s0 m',
      R.steps[i]? = some (IsaWitness.Release.Export.MemModelRunB.SailStepB.cycle x s0 m') → ∀ e ∈ x.log, Thread.InRange e)
    (hos : IsaWitness.Std.MemModel.Conformance.OSAtomicObligation (RunOfMTRun ExecutesRun) StepOK) :
    ∀ R thr, ExecutesRun R thr → SeqRunMemB (real := real) StepOK R := by
  refine seqRunMemB_of_crossAgentForward C.variant ExecutesRun StepOK ?_ hlog hobs hside hcov
    hrange hos
  intro R thr hR
  obtain ⟨ex, hr, hc⟩ := hC2 ⟨R.toIface, thr⟩ ⟨R, thr, hR, rfl⟩
  obtain ⟨hd, hcompat⟩ := hdrf R thr hR ex hr hc
  exact ⟨ex, hr, hc, crossAgentForward_of_drf ex hr hc hd hcompat⟩

/-- **C1/C3 weak-memory Release consumer** (supersedes `seqAArch64_memory_of_run_MT` and
`seqAArch64_memory_of_run_DRF` as the weak-memory claim, burn-5 r1 H1/H2): from `ConformsRunMTA`
(consistent realisation, atomic OS/environment steps boundary-ordered, user threads NOT
ordered), data-race freedom of the user-thread events and an hb-compatible step order in every
such realisation, every cycle of every user thread runs Sail's `__TopLevel` from the chained
sequential memory `memAt`.

This covers hardly any program with a lock. The premise `hdrf` has two parts, and a lock can break both.
* No data race. This also counts the accesses to the lock itself. So it fails in general if a thread waits for the
  lock: the waiter reads the held lock before the owner releases it, and neither access happens before the other.
* The step order agrees with happens-before in every allowed execution. This can fail even if nobody waits. If two
  threads take the lock one after the other and the values don't show who was first, an execution with the other
  order is allowed, too. There the release goes backwards in step order.

`ConformsRunMTA` in this version doesn't allow for a failed compare-and-swap that writes back the value that it has
read. Arm allows that, as we read its manual.

The conclusion is per cycle and about memory: `SeqRunMemB` leaves each cycle's start state `s0`
free, so it does not say that a thread's next cycle starts from its previous cycle's registers.
That is the separate obligation `MemModelRunMT.ThreadRegContinuity`, which `ExecutesRun` must
carry for a per-thread reading (burn-5 r1 H5).

Known defect: `ConformsRunMTA` orders every step of the kernel with the steps of all threads, also for memory
that the kernel doesn't touch. As we read its manual, Arm doesn't promise that. Besides, in our model each
piece of a store is written exactly once; Arm allows a store made of several pieces to run again. On a real
chip the assumption can therefore be false, and then this theorem says nothing. See "Known defect" in the
newest `docs/TRUST-BASE.md` of IsaWitness. -/
theorem seqAArch64_memory_of_run_weak {real : Type} [Sail.SailReal real] (C : ChipMemConfig)
    (ExecutesRun : SailRunB → (Nat → Nat) → Prop)
    (StepOK : IsaWitness.Std.MemModel.Conformance.HwRunTrace → Nat → Prop)
    (hC2 : IsaWitness.Std.MemModel.Conformance.ConformsRunMTA C (RunOfMT ExecutesRun))
    (hdrf : ∀ R thr, ExecutesRun R thr →
      ∀ ex : CandidateExec (IsaWitness.Std.MemModel.Conformance.RunEv R.toBridge.toIface),
        IsaWitness.Std.MemModel.Conformance.RealizesRunMT C.variant R.toBridge.toIface thr ex →
        Cat.Consistent C.variant ex → IsaWitness.Std.MemModel.Conformance.BlocksAtAtomicMT C.variant R.toBridge.toIface ex →
          DRFSC.DataRaceFreeAt C.variant ex IsaWitness.Std.MemModel.Conformance.RunEv.IsUser ∧
            IsaWitness.Std.MemModel.Conformance.StepForward R.toBridge.toIface (DRFSC.hb ex))
    (hlog : ∀ R thr, ExecutesRun R thr → ∀ (i : Nat) x s0 m',
      R.steps[i]? = some (IsaWitness.Release.Export.MemModelRunB.SailStepB.cycle x s0 m') →
      newEvents {s0 with mem := m'}
        (ArmFull.Functions.__TopLevel (real := real) () {s0 with mem := m'}) = x.log)
    (hobs : ∀ R thr, ExecutesRun R thr → ∀ (i : Nat) x s0 m',
      R.steps[i]? = some (IsaWitness.Release.Export.MemModelRunB.SailStepB.cycle x s0 m') →
      (Thread.bytesOfLog Thread.armCls x.log m' 0 0).map rv = obsList x)
    (hside : ∀ R thr, ExecutesRun R thr → ∀ (i : Nat) x s0 m',
      R.steps[i]? = some (IsaWitness.Release.Export.MemModelRunB.SailStepB.cycle x s0 m') → SideAt R i x m')
    (hcov : ∀ R thr, ExecutesRun R thr → ∀ (i : Nat) x s0 m',
      R.steps[i]? = some (IsaWitness.Release.Export.MemModelRunB.SailStepB.cycle x s0 m') →
      ∀ e ∈ x.log, Thread.Covered Thread.armCls e)
    (hrange : ∀ R thr, ExecutesRun R thr → ∀ (i : Nat) x s0 m',
      R.steps[i]? = some (IsaWitness.Release.Export.MemModelRunB.SailStepB.cycle x s0 m') → ∀ e ∈ x.log, Thread.InRange e)
    (hos : IsaWitness.Std.MemModel.Conformance.OSAtomicObligation (RunOfMTRun ExecutesRun) StepOK) :
    ∀ R thr, ExecutesRun R thr → SeqRunMemB (real := real) StepOK R := by
  refine seqRunMemB_of_crossAgentForward C.variant ExecutesRun StepOK ?_ hlog hobs hside hcov
    hrange hos
  intro R thr hR
  obtain ⟨ex, hr, hc, hba⟩ := hC2 ⟨R.toIface, thr⟩ ⟨R, thr, hR, rfl⟩
  obtain ⟨hd, hcompat⟩ := hdrf R thr hR ex hr hc hba
  exact ⟨ex, hr, hc, crossAgentForward_of_atomic_drf ex hr hc hba hd hcompat⟩

end CertiFFI.Card.Rules.Release.Export.MemModelConcurrency
