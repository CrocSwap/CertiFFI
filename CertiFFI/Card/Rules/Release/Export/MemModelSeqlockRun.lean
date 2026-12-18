/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Rules.Release.Export.MemModelRunMT
public import CertiFFI.Card.Rules.Std.MemModel.Export.Concurrency
public import CertiFFI.Card.Rules.Std.MemModel.Export.ConcurrencyRuns
public import CertiFFI.Card.Rules.Std.MemModel.Bridge.Export.ConcurrencyRuns
public section
/-!
# Run-level seqlock reader over Sail runs (Lane CO, O-RunBarriers; burn-5 r4 B1)

Barrier events are fixed to the barriers of the cycles' Sail logs, `bars := Bridge.runBars R`. A
consumer cannot supply its own.

* `ConformsRunMTBarSail`: the N-thread C2 premise with barrier events. Every executed Sail run has
  a `Cat.Consistent` realisation over `RunEvB` (bars from the logs) satisfying `BlocksAtAtomicMTB`.
* `conformsRunMTA_of_bar`: this premise implies `ConformsRunMTA`, the memory-only premise of
  `MemModelConcurrency.seqAArch64_memory_of_run_weak` (restriction to byte events,
  `Conformance.restrict`). Consumers carry ONE C2 premise.
* `seqlock_run_pass_sail`: `Seqlock.seqlock_run_pass` with `bars := runBars R`. The reader's
  `DMB LD` must be in the Sail log of the barrier cycle.
* `vdso_seqlock_snapshot` (C3 first consumer): under the kernel writer protocol `WriterProtocol`,
  each data read of a successful pass reads the `co`-latest kernel data write before the counter
  write `ws` that both counter reads saw. That is, it reads the snapshot at `ws`. `WriterProtocol`
  is a named kernel-side obligation (OS contract, C4). Every write to the read's location is a
  kernel (atomic-step) write or an initial write, and every kernel data write at or after `ws`'s
  step is preceded by a later counter write (seq goes odd before data is touched). The parity check
  is the reader's: the theorem is stated for the `ws` it accepted.
-/

open CertiFFI.Card.Rules.Std.MemModel
open CertiFFI.Card.Rules.Release.Export.MemModelRunB
open CertiFFI.Card.Rules.Release.Export.MemModelRunB.SailRunB
open CertiFFI.Card.Rules.Release.Export.MemModelRunMT
open CertiFFI.Card.Rules.Std.MemModel.Bridge
open CertiFFI.Card.Rules.Std.MemModel.Bridge.RunTrace
open CertiFFI.Card.Rules.Std.MemModel.Conformance
open CertiFFI.Card.Rules.Std.MemModel.Conformance.HwRunTrace
open CertiFFI.Card.Rules.Std.MemModel.Conformance.RunEvB
open CertiFFI.Card.Rules.Std.MemModel.Seqlock
namespace CertiFFI.Card.Rules.Release.Export.MemModelSeqlockRun
set_option autoImplicit false
open IsaWitness.Std.MemModel IsaWitness.Std.MemModel.Bridge
open CertiFFI.Card.Rules.Release.Export.MemModelRunB CertiFFI.Card.Rules.Release.Export.MemModelRunMT

/-- N-thread C2 conformance with barrier events read from the Sail logs (named premise). -/
@[expose] def ConformsRunMTBarSail (C : ChipMemConfig)
    (ExecutesRun : SailRunB → (Nat → Nat) → Prop) : Prop :=
  ∀ R thr, ExecutesRun R thr →
    ∃ ex : CandidateExec (Conformance.RunEvB R.toIface (runBars R.toBridge)),
      Conformance.RealizesRunMTBar C.variant R.toIface thr (runBars R.toBridge) ex ∧
        Cat.Consistent C.variant ex ∧
        Conformance.BlocksAtAtomicMTB C.variant R.toIface (runBars R.toBridge) ex

/-- **One C2 premise**: the barrier form implies the memory-only form. -/
theorem conformsRunMTA_of_bar (C : ChipMemConfig) (ExecutesRun : SailRunB → (Nat → Nat) → Prop)
    (h : ConformsRunMTBarSail C ExecutesRun) :
    Conformance.ConformsRunMTA C (RunOfMT ExecutesRun) := by
  rintro R' ⟨R, thr, hE, rfl⟩
  obtain ⟨ex, hr, hc, hb⟩ := h R thr hE
  exact ⟨CatEmbed.pull ex Conformance.RunEvB.mem, Conformance.restrict hr hc hb⟩

open Conformance in
/-- **Seqlock reader pass on a Sail run**: the barrier cycles' `DMB LD` come from their logs. -/
theorem seqlock_run_pass_sail {v : Variant} (R : RunTrace) {thr : Nat → Nat}
    {ex : CandidateExec (RunEvB R.toIface (runBars R))}
    (hr : RealizesRunMTBar v R.toIface thr (runBars R) ex)
    (hba : BlocksAtAtomicMTB v R.toIface (runBars R) ex)
    {rs1 rd rs2 ws : RunEvB R.toIface (runBars R)} {i1 ib1 id ib2 i2 : Fin R.toIface.steps.length}
    (k1 : Fin (runBars R ib1.val).length) (k2 : Fin (runBars R ib2.val).length)
    (h1 : rs1.stepIdx = some i1.val) (hd : rd.stepIdx = some id.val)
    (h2 : rs2.stepIdx = some i2.val)
    (hlt : i1.val < ib1.val ∧ ib1.val < id.val ∧ id.val < ib2.val ∧ ib2.val < i2.val)
    (hs : sameThreadCycles R.toIface thr i1 ib1 ∧ sameThreadCycles R.toIface thr ib1 id ∧
      sameThreadCycles R.toIface thr id ib2 ∧ sameThreadCycles R.toIface thr ib2 i2)
    (hk1 : (runBars R ib1.val)[k1] = .dmbLd) (hk2 : (runBars R ib2.val)[k2] = .dmbLd)
    (hR : (ex.Exp rs1 ∧ ex.R rs1) ∧ (ex.Exp rd ∧ ex.R rd) ∧ (ex.Exp rs2 ∧ ex.R rs2))
    (hret : ¬ ex.NoRet rs1 ∧ ¬ ex.NoRet rd)
    (hext : Seqlock.ExtToWrites ex rs1 ∧ Seqlock.ExtToWrites ex rd ∧ Seqlock.ExtToWrites ex rs2)
    (hw : ex.Exp ws ∧ ex.W ws) (hrf1 : ex.rf ws rs1) (hrf2 : ex.rf ws rs2) :
    (∀ wd0 w', ex.Exp wd0 → atomicStepOrderB R.toIface (runBars R) wd0 ws → ex.rf w' rd →
      ¬ ex.co w' wd0) ∧
    (∀ ws' wd', ex.Exp ws' → ex.Exp wd' → ex.co ws ws' →
      atomicStepOrderB R.toIface (runBars R) ws' wd' → ¬ ex.rf wd' rd) :=
  Seqlock.seqlock_run_pass hr hba k1 k2 h1 hd h2 hlt hs hk1 hk2 hR hret hext hw hrf1 hrf2

open Conformance in
/-- The kernel writer protocol for a data read `rd` and an accepted counter write `ws` (named
kernel-side obligation). (1) Every write to `rd`'s location is an initial write or a kernel
(atomic-step) write. (2) Every kernel data write to `rd`'s location at or after `ws`'s step comes
after a counter write `ws'` with `ws` `co`-before `ws'` (the kernel makes the counter odd before
touching the data).
Discharge form (burn-5 r5 O5): clause (2) holds only for a counter write that CLOSES an update
(even value); for an odd `ws` it is false and the theorem is vacuous. The C4 discharge is
therefore "for every even-valued counter write `ws`, (2) holds", and the reader's parity check
supplies "`ws` even". Clause (1) should come from vvar being read-only at EL0. -/
@[expose] def WriterProtocol {R : HwRunTrace} {bars : Nat → List BarrierKind} (v : Variant)
    (ex : CandidateExec (RunEvB R bars)) (ws rd : RunEvB R bars) : Prop :=
  (∀ w, ex.W w → ex.locRel v w rd → w.stepIdx = none ∨ ¬ w.IsUser) ∧
  (∀ d, ex.W d → ex.locRel v d rd → ¬ d.IsUser →
    ∀ i j, ws.stepIdx = some i → d.stepIdx = some j → i ≤ j →
      ∃ ws', ex.Exp ws' ∧ ex.co ws ws' ∧ atomicStepOrderB R bars ws' d)

open Conformance in
/-- **vDSO seqlock snapshot (C3 first consumer).** For a successful reader pass (both counter
reads see the kernel write `ws`, with `DMB LD` cycles between the reads, barriers from the Sail
logs), the data read `rd` reads from a write `w'` that is (a) `co`-after or equal to every kernel
data write to its location before `ws`'s step, and (b) not a kernel write at or after `ws`'s step.
So `rd` returns the value of the latest data write before `ws`: the snapshot at `ws`. -/
theorem vdso_seqlock_snapshot {v : Variant} (R : RunTrace) {thr : Nat → Nat}
    {ex : CandidateExec (RunEvB R.toIface (runBars R))}
    (hr : RealizesRunMTBar v R.toIface thr (runBars R) ex)
    (hba : BlocksAtAtomicMTB v R.toIface (runBars R) ex)
    {rs1 rd rs2 ws : RunEvB R.toIface (runBars R)} {i1 ib1 id ib2 i2 : Fin R.toIface.steps.length}
    (k1 : Fin (runBars R ib1.val).length) (k2 : Fin (runBars R ib2.val).length)
    (h1 : rs1.stepIdx = some i1.val) (hd : rd.stepIdx = some id.val)
    (h2 : rs2.stepIdx = some i2.val)
    (hlt : i1.val < ib1.val ∧ ib1.val < id.val ∧ id.val < ib2.val ∧ ib2.val < i2.val)
    (hs : sameThreadCycles R.toIface thr i1 ib1 ∧ sameThreadCycles R.toIface thr ib1 id ∧
      sameThreadCycles R.toIface thr id ib2 ∧ sameThreadCycles R.toIface thr ib2 i2)
    (hk1 : (runBars R ib1.val)[k1] = .dmbLd) (hk2 : (runBars R ib2.val)[k2] = .dmbLd)
    (hR : (ex.Exp rs1 ∧ ex.R rs1) ∧ (ex.Exp rd ∧ ex.R rd) ∧ (ex.Exp rs2 ∧ ex.R rs2))
    (hret : ¬ ex.NoRet rs1 ∧ ¬ ex.NoRet rd)
    (hext : Seqlock.ExtToWrites ex rs1 ∧ Seqlock.ExtToWrites ex rd ∧ Seqlock.ExtToWrites ex rs2)
    (hw : ex.Exp ws ∧ ex.W ws) (hrf1 : ex.rf ws rs1) (hrf2 : ex.rf ws rs2)
    (hproto : WriterProtocol v ex ws rd) {w' : RunEvB R.toIface (runBars R)} (hrf : ex.rf w' rd) :
    (∀ d, ex.Exp d → ex.W d → atomicStepOrderB R.toIface (runBars R) d ws → ex.locRel v d w' →
      d = w' ∨ ex.co d w') ∧
    (∀ i j, ws.stepIdx = some i → w'.stepIdx = some j → j < i) := by
  have hp := seqlock_run_pass_sail R hr hba k1 k2 h1 hd h2 hlt hs hk1 hk2 hR hret hext hw hrf1 hrf2
  have hwf := hr.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hty := hwf.rf_type _ _ hrf
  refine ⟨fun d hde hdw hord hl => ?_, fun i j hi hj => ?_⟩
  · by_cases heq : d = w'
    · exact .inl heq
    · rcases hwf.co_total_same_loc d w' hdw hty.1 hl heq with h | h
      · exact .inr h
      · exact absurd h (hp.1 d w' hde hord hrf)
  · refine Nat.lt_of_not_le fun hle => ?_
    rcases hproto.1 w' hty.1 hty.2.2 with hn | hu
    · rw [hn] at hj; cases hj
    · obtain ⟨ws', hes, hco, hord⟩ := hproto.2 w' hty.1 hty.2.2 hu i j hi hj hle
      have hew' : ex.Exp w' := Seqlock.exp_of_atomic hr hu (by rw [hj]; exact Option.some_ne_none _)
      exact (hp.2 ws' w' hes hew' hco hord hrf).elim

end CertiFFI.Card.Rules.Release.Export.MemModelSeqlockRun
