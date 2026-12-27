/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Rules.Std.MemModel.SeqlockReader
public import IsaWitness.Std.MemModel.Interface.RunMTBar
open IsaWitness.Std.MemModel.Conformance (BlocksAtAtomicMTB RealizesRunMTBar RunEvB atomicBoundaryOrderMTB atomicStepOrderB runBaseEv runBaseEvB runBaseEvMT runPoMTB sameThreadCycles)
open IsaWitness.Std.MemModel.Conformance.RunEv (init step)
open IsaWitness.Std.MemModel.Conformance.RunEvB (bar mem)
open IsaWitness.Std.MemModel.Conformance (HwRunTrace)
open IsaWitness.Std.MemModel.Conformance.HwRunStep (atomic cycle)
public section
/-!
# Lane CO stage C3 consumer on runs: the seqlock reader with barrier events (O-RunBarriers)

Over an N-thread run with barrier events (`Interface/RunMTBar`). Here `bars` is a parameter,
so these are INTERNAL lemmas: barrier evidence must come from the Sail logs (burn-5 r4 B1). The
consumer form, with `bars := Bridge.runBars R`, is `MemModelSeqlockRun.seqlock_run_pass_sail`.

* `readOrdered_of_bar`: two events of cycles `i < j` of one user thread, with a `DMB LD` barrier
  event of a cycle `ib` of that thread strictly between, are `Seqlock.ReadOrderedBefore` (the
  vDSO reader's `ldr; dmb ishld; ldr`). Same for a full `DMB` (`readOrdered_of_dmbFull`).
* `seqlock_run_snapshot`: `Seqlock.seqlock_read_snapshot` with the writer order `WO` instantiated
  to the step order of atomic (kernel/env) steps, `atomicStepOrderB`; its acyclicity with `ob`
  comes from the boundary premise `BlocksAtAtomicMTB`. Per N1, the kernel's update must be split
  into one atomic step per store for this premise to be credible.
* `seqlock_run_pass`: the same with the reader's ordering DERIVED from the run: the pass is three
  reads in cycles `i1 < id < i2` of one thread with `DMB LD` cycles between (`ib1`, `ib2`).

Remaining named hypotheses: the reads' `ExtToWrites` (the reader thread writes no seqlock
location), and parity of the counter (see `SeqlockReader`'s scope note). The barrier-form C2
premise implies the memory-only one (`Conformance.restrict`,
`MemModelSeqlockRun.conformsRunMTA_of_bar`).
-/

namespace CertiFFI.Card.Rules.Std.MemModel.Seqlock
open IsaWitness.Std.MemModel
set_option autoImplicit false
open Conformance IsaWitness.Std.MemModel.Conformance

variable {v : Variant} {R : HwRunTrace} {thr : Nat → Nat} {bars : Nat → List BarrierKind}
  {ex : CandidateExec (RunEvB R bars)}

theorem realizesB_ev (hr : RealizesRunMTBar v R thr bars ex) : ex.ev = runBaseEvB R thr bars :=
  hr.2.1

theorem realizesB_po (hr : RealizesRunMTBar v R thr bars ex) : ex.po = runPoMTB R thr bars :=
  hr.2.2.1

theorem realizesB_wf (hr : RealizesRunMTBar v R thr bars ex) : ex.WellFormed v :=
  hr.2.2.2.2.2.2.2.2.2.2.2.2.2

/-- Events of atomic (kernel/environment) steps are explicit. -/
theorem exp_of_atomic (hr : RealizesRunMTBar v R thr bars ex) {e : RunEvB R bars}
    (hu : ¬ e.IsUser) (hs : e.stepIdx ≠ none) : ex.Exp e := by
  rcases e with (a | ⟨i, x⟩) | ⟨i, k⟩
  · exact absurd rfl hs
  · show (ex.ev _).isExplicit = true
    rw [realizesB_ev hr]
    simp only [IsaWitness.Std.MemModel.Conformance.RunEvB.IsUser, IsaWitness.Std.MemModel.Conformance.RunEv.IsUser] at hu
    simp only [runBaseEvB, runBaseEvMT, runBaseEv]
    clear hs
    revert x hu
    generalize R.steps[i] = st
    intro x hu
    cases st with
    | cycle tr => exact absurd trivial hu
    | atomic who ws => rfl
  · exact absurd trivial hu

private theorem po_to_bar (hr : RealizesRunMTBar v R thr bars ex) {a : RunEvB R bars}
    {i ib : Fin R.steps.length} (k : Fin (bars ib.val).length) (ha : a.stepIdx = some i.val)
    (h1 : i.val < ib.val) (hs : sameThreadCycles R thr i ib) : ex.po a (.bar ib k) := by
  rw [realizesB_po hr]
  cases a with
  | mem e =>
    cases e with
    | init _ => simp [IsaWitness.Std.MemModel.Conformance.RunEvB.stepIdx, IsaWitness.Std.MemModel.Conformance.RunEv.stepIdx] at ha
    | step i' e' =>
      have : i' = i := Fin.ext (by simpa [IsaWitness.Std.MemModel.Conformance.RunEvB.stepIdx, IsaWitness.Std.MemModel.Conformance.RunEv.stepIdx] using ha)
      subst this
      exact ⟨i', rfl, h1, hs⟩
  | bar i' k' =>
    have : i' = i := Fin.ext (by simpa [IsaWitness.Std.MemModel.Conformance.RunEvB.stepIdx] using ha)
    subst this
    exact .inr ⟨h1, hs⟩

private theorem po_from_bar (hr : RealizesRunMTBar v R thr bars ex) {b : RunEvB R bars}
    {ib j : Fin R.steps.length} (k : Fin (bars ib.val).length) (hb : b.stepIdx = some j.val)
    (h2 : ib.val < j.val) (hs : sameThreadCycles R thr ib j) : ex.po (.bar ib k) b := by
  rw [realizesB_po hr]
  cases b with
  | mem e =>
    cases e with
    | init _ => simp [IsaWitness.Std.MemModel.Conformance.RunEvB.stepIdx, IsaWitness.Std.MemModel.Conformance.RunEv.stepIdx] at hb
    | step j' e' =>
      have : j' = j := Fin.ext (by simpa [IsaWitness.Std.MemModel.Conformance.RunEvB.stepIdx, IsaWitness.Std.MemModel.Conformance.RunEv.stepIdx] using hb)
      subst this
      exact ⟨j', rfl, h2, hs⟩
  | bar j' k' =>
    have : j' = j := Fin.ext (by simpa [IsaWitness.Std.MemModel.Conformance.RunEvB.stepIdx] using hb)
    subst this
    exact .inr ⟨h2, hs⟩

/-- A `DMB LD` barrier cycle of the same thread between two events orders them for the reader. -/
theorem readOrdered_of_bar (hr : RealizesRunMTBar v R thr bars ex) {a b : RunEvB R bars}
    {i ib j : Fin R.steps.length} (k : Fin (bars ib.val).length)
    (ha : a.stepIdx = some i.val) (hb : b.stepIdx = some j.val)
    (h1 : i.val < ib.val) (h2 : ib.val < j.val)
    (hs1 : sameThreadCycles R thr i ib) (hs2 : sameThreadCycles R thr ib j)
    (hk : (bars ib.val)[k] = .dmbLd) : ReadOrderedBefore ex a b := by
  refine .inl ⟨.bar ib k, po_to_bar hr k ha h1 hs1, ?_, po_from_bar hr k hb h2 hs2⟩
  simp [CandidateExec.DMBLd, CandidateExec.setOf, Event.isDmbLd, realizesB_ev hr, runBaseEvB, hk]

/-- A full `DMB` barrier cycle of the same thread between two events orders them. -/
theorem readOrdered_of_dmbFull (hr : RealizesRunMTBar v R thr bars ex) {a b : RunEvB R bars}
    {i ib j : Fin R.steps.length} (k : Fin (bars ib.val).length)
    (ha : a.stepIdx = some i.val) (hb : b.stepIdx = some j.val)
    (h1 : i.val < ib.val) (h2 : ib.val < j.val)
    (hs1 : sameThreadCycles R thr i ib) (hs2 : sameThreadCycles R thr ib j)
    (hk : (bars ib.val)[k] = .dmbFull) : ReadOrderedBefore ex a b := by
  refine .inr (.inl ⟨.bar ib k, po_to_bar hr k ha h1 hs1, ?_, po_from_bar hr k hb h2 hs2⟩)
  simp [CandidateExec.DMBFull, CandidateExec.setOf, Event.isDmbFull, realizesB_ev hr, runBaseEvB,
    hk]

private theorem acyc_of_blocks (hba : BlocksAtAtomicMTB v R bars ex) :
    Irreflexive (rPlus (rUnion (Cat.ob v ex) (atomicStepOrderB R bars))) := by
  have sub : ∀ {a b : RunEvB R bars},
      rUnion (Cat.ob v ex) (atomicStepOrderB R bars) a b →
        rUnion (Cat.ob v ex) (atomicBoundaryOrderMTB R bars) a b := by
    intro a b h
    rcases h with h | ⟨i, j, hi, hj, hlt, hu, -⟩
    · exact .inl h
    · exact .inr ⟨i, j, hi, hj, hlt, .inl hu⟩
  have mono : ∀ {a b : RunEvB R bars},
      rPlus (rUnion (Cat.ob v ex) (atomicStepOrderB R bars)) a b →
        rPlus (rUnion (Cat.ob v ex) (atomicBoundaryOrderMTB R bars)) a b := by
    intro a b h
    induction h with
    | single hs => exact .single (sub hs)
    | tail _ hs ih => exact .tail ih (sub hs)
  exact fun a h => hba a (mono h)

/-- **Seqlock reader on runs**: `seqlock_read_snapshot` with the writer order = the step order of
the kernel's atomic steps. -/
theorem seqlock_run_snapshot (hr : RealizesRunMTBar v R thr bars ex)
    (hba : BlocksAtAtomicMTB v R bars ex)
    {rs1 rd rs2 ws : RunEvB R bars} (hp : ReadPass ex rs1 rd rs2)
    (hw : ex.Exp ws ∧ ex.W ws) (hrf1 : ex.rf ws rs1) (hrf2 : ex.rf ws rs2) :
    (∀ wd0 w', ex.Exp wd0 → atomicStepOrderB R bars wd0 ws → ex.rf w' rd → ¬ ex.co w' wd0) ∧
    (∀ ws' wd', ex.Exp ws' → ex.Exp wd' → ex.co ws ws' → atomicStepOrderB R bars ws' wd' →
      ¬ ex.rf wd' rd) :=
  seqlock_read_snapshot (realizesB_wf hr) _ (acyc_of_blocks hba) hp hw hrf1 hrf2

/-- **Seqlock reader pass on runs, ordering derived**: three reads in cycles `i1 < id < i2` of one
user thread, with `DMB LD` barrier cycles `ib1` (between `i1` and `id`) and `ib2` (between `id`
and `i2`) of the same thread, both counter reads reading the same kernel write `ws`. -/
theorem seqlock_run_pass (hr : RealizesRunMTBar v R thr bars ex)
    (hba : BlocksAtAtomicMTB v R bars ex)
    {rs1 rd rs2 ws : RunEvB R bars} {i1 ib1 id ib2 i2 : Fin R.steps.length}
    (k1 : Fin (bars ib1.val).length) (k2 : Fin (bars ib2.val).length)
    (h1 : rs1.stepIdx = some i1.val) (hd : rd.stepIdx = some id.val)
    (h2 : rs2.stepIdx = some i2.val)
    (hlt : i1.val < ib1.val ∧ ib1.val < id.val ∧ id.val < ib2.val ∧ ib2.val < i2.val)
    (hs : sameThreadCycles R thr i1 ib1 ∧ sameThreadCycles R thr ib1 id ∧
      sameThreadCycles R thr id ib2 ∧ sameThreadCycles R thr ib2 i2)
    (hk1 : (bars ib1.val)[k1] = .dmbLd) (hk2 : (bars ib2.val)[k2] = .dmbLd)
    (hR : (ex.Exp rs1 ∧ ex.R rs1) ∧ (ex.Exp rd ∧ ex.R rd) ∧ (ex.Exp rs2 ∧ ex.R rs2))
    (hret : ¬ ex.NoRet rs1 ∧ ¬ ex.NoRet rd)
    (hext : ExtToWrites ex rs1 ∧ ExtToWrites ex rd ∧ ExtToWrites ex rs2)
    (hw : ex.Exp ws ∧ ex.W ws) (hrf1 : ex.rf ws rs1) (hrf2 : ex.rf ws rs2) :
    (∀ wd0 w', ex.Exp wd0 → atomicStepOrderB R bars wd0 ws → ex.rf w' rd → ¬ ex.co w' wd0) ∧
    (∀ ws' wd', ex.Exp ws' → ex.Exp wd' → ex.co ws ws' → atomicStepOrderB R bars ws' wd' →
      ¬ ex.rf wd' rd) :=
  seqlock_run_snapshot hr hba
    { rs1_exp := hR.1, rd_exp := hR.2.1, rs2_exp := hR.2.2, rs1_ret := hret.1, rd_ret := hret.2,
      ord1 := readOrdered_of_bar hr k1 h1 hd hlt.1 hlt.2.1 hs.1 hs.2.1 hk1,
      ord2 := readOrdered_of_bar hr k2 hd h2 hlt.2.2.1 hlt.2.2.2 hs.2.2.1 hs.2.2.2 hk2,
      ext1 := hext.1, extd := hext.2.1, ext2 := hext.2.2 }
    hw hrf1 hrf2

end CertiFFI.Card.Rules.Std.MemModel.Seqlock
