/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Rules.Release.Export.MemModelSeqlockRunWitness
open IsaWitness.Std.MemModel.Bridge (runBars)
open IsaWitness.Std.MemModel.Conformance (BlocksAtAtomicMTB RealizesRunMTBar RunEvB atomicStepOrderB sameThreadCycles)
open IsaWitness.Std.MemModel.Bridge (RunTrace)
@[expose] public section
/-!
# Seqlock snapshot over a whole read section (Lane CO, O6)

O6 (burn-5 r5): a data read inside a multi-access instruction (`LDP`: two read events in one
cycle) and a read section spanning several data instructions. `vdso_seqlock_snapshot` is stated
per data read event `rd`. Its hypotheses mention only `rd`'s own step, which must lie strictly
between the two `DMB LD` cycles. So it applies to EVERY read event of the section at once,
however many reads share a cycle. `vdso_seqlock_snapshot_section` states that.

Pinned vDSO (build-id a0e5875f…, `__kernel_clock_gettime` high-resolution loop at 0x338-0x378):
- Reader structure: `ldr w5,[x3]` (counter), `dmb ishld`, then `ldr w2,[x3,#4]`,
  `ldp x11,x10,[x3,#8]`, `ldp x6,x9,[x3,#32]`, `ldp w4,w8,[x3,#24]`, then `dmb ishld`,
  `ldr w7,[x3]` (counter).
- Every ordering the snapshot needs is between a counter read and a data read in DIFFERENT
  cycles, with a barrier cycle between them. No pair inside one `LDP` needs ordering, and none is
  claimed. The two halves of an `LDP` are not single-copy atomic together, and the snapshot
  doesn't need them to be.
- Also in that range: the counter-register read (`mrs cntvctss_el0`) and the stack load used for
  ordering (`ldr xzr,[x4]`). They are not seqlock reads; their ordering matters for monotonicity,
  which is not part of this snapshot.
-/

open CertiFFI.Card.Rules.Std.MemModel
open CertiFFI.Card.Rules.Std.MemModel.Bridge
open IsaWitness.Std.MemModel.Bridge.RunTrace
open CertiFFI.Card.Rules.Std.MemModel.Conformance
open IsaWitness.Std.MemModel.Conformance.HwRunTrace
open IsaWitness.Std.MemModel.Conformance.RunEvB
open CertiFFI.Card.Rules.Std.MemModel.Seqlock
namespace CertiFFI.Card.Rules.Release.Export.MemModelSeqlockRun
set_option autoImplicit false
open IsaWitness.Std.MemModel IsaWitness.Std.MemModel.Bridge IsaWitness.Std.MemModel.Conformance
open CertiFFI.Card.Rules.Release.Export.MemModelRunB CertiFFI.Card.Rules.Release.Export.MemModelRunMT

/-- **O6: the snapshot for every data read of a read section.** Fix the two counter reads,
their two `DMB LD` cycles and the accepted counter write `ws`. Then EVERY data read event `rd`
of the reader's thread whose cycle lies strictly between the barrier cycles returns the latest
kernel data write before `ws`. That includes several reads of one `LDP` cycle and reads in
different data cycles. The per-read hypotheses are the explicit read, its returning value,
`ExtToWrites` and the kernel writer protocol.

Known defect: the premise `hba` orders every step of the kernel with the steps of all threads, also for memory
that the kernel doesn't touch. As we read its manual, Arm doesn't promise that. Besides, in our model each
piece of a store is written exactly once; Arm allows a store made of several pieces to run again. On a real
chip a premise of this theorem can therefore be false, and then this theorem says nothing. See "Known defect"
in the newest `docs/TRUST-BASE.md` of IsaWitness. -/
theorem vdso_seqlock_snapshot_section {v : Variant} (R : RunTrace) {thr : Nat → Nat}
    {ex : CandidateExec (RunEvB R.toIface (runBars R))}
    (hr : RealizesRunMTBar v R.toIface thr (runBars R) ex)
    (hba : BlocksAtAtomicMTB v R.toIface (runBars R) ex)
    {rs1 rs2 ws : RunEvB R.toIface (runBars R)} {i1 ib1 ib2 i2 : Fin R.toIface.steps.length}
    (k1 : Fin (runBars R ib1.val).length) (k2 : Fin (runBars R ib2.val).length)
    (h1 : rs1.stepIdx = some i1.val) (h2 : rs2.stepIdx = some i2.val)
    (hlt1 : i1.val < ib1.val) (hlt2 : ib2.val < i2.val)
    (hs1 : sameThreadCycles R.toIface thr i1 ib1) (hs2 : sameThreadCycles R.toIface thr ib2 i2)
    (hk1 : (runBars R ib1.val)[k1] = .dmbLd) (hk2 : (runBars R ib2.val)[k2] = .dmbLd)
    (hseq : (ex.Exp rs1 ∧ ex.R rs1) ∧ (ex.Exp rs2 ∧ ex.R rs2)) (hret1 : ¬ ex.NoRet rs1)
    (hext : Seqlock.ExtToWrites ex rs1 ∧ Seqlock.ExtToWrites ex rs2)
    (hw : ex.Exp ws ∧ ex.W ws) (hrf1 : ex.rf ws rs1) (hrf2 : ex.rf ws rs2)
    (rd : RunEvB R.toIface (runBars R)) (id : Fin R.toIface.steps.length)
    (hd : rd.stepIdx = some id.val) (hin : ib1.val < id.val ∧ id.val < ib2.val)
    (hsd : sameThreadCycles R.toIface thr ib1 id ∧ sameThreadCycles R.toIface thr id ib2)
    (hrd : ex.Exp rd ∧ ex.R rd) (hretd : ¬ ex.NoRet rd) (hextd : Seqlock.ExtToWrites ex rd)
    (hproto : WriterProtocol v ex ws rd) {w' : RunEvB R.toIface (runBars R)} (hrf : ex.rf w' rd) :
    (∀ d, ex.Exp d → ex.W d → atomicStepOrderB R.toIface (runBars R) d ws → ex.locRel v d w' →
      d = w' ∨ ex.co d w') ∧
    (∀ i j, ws.stepIdx = some i → w'.stepIdx = some j → j < i) :=
  vdso_seqlock_snapshot R hr hba k1 k2 h1 hd h2 ⟨hlt1, hin.1, hin.2, hlt2⟩
    ⟨hs1, hsd.1, hsd.2, hs2⟩ hk1 hk2 ⟨hseq.1, hrd, hseq.2⟩ ⟨hret1, hretd⟩
    ⟨hext.1, hextd, hext.2⟩ hw hrf1 hrf2 hproto hrf

end CertiFFI.Card.Rules.Release.Export.MemModelSeqlockRun

/-! ## Non-vacuity: the section theorem on the rule-13 witness run -/

namespace CertiFFI.Card.Rules.Release.Export.MemModelSeqlockRunWitness
open IsaWitness.Std.MemModel

/-- `vdso_seqlock_snapshot_section` applied to the witness run: every hypothesis discharged. -/
theorem section_snapshot (v : Variant) :
    (∀ d, ex.Exp d → ex.W d → IsaWitness.Std.MemModel.Conformance.atomicStepOrderB T B d m2 → ex.locRel v d m1 →
      d = m1 ∨ ex.co d m1) ∧
    (∀ i j, m2.stepIdx = some i → m1.stepIdx = some j → j < i) :=
  MemModelSeqlockRun.vdso_seqlock_snapshot_section run (realizes v) (blocks v)
    (i1 := ⟨3, by decide⟩) (ib1 := ⟨4, by decide⟩) (ib2 := ⟨6, by decide⟩)
    (i2 := ⟨7, by decide⟩) (rs1 := m3) (rs2 := m7) (ws := m2)
    ⟨0, by decide⟩ ⟨0, by decide⟩ rfl rfl (by decide) (by decide) rfl rfl rfl rfl
    ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩ Bool.false_ne_true
    ⟨ext_read (.inl rfl), ext_read (.inr (.inr rfl))⟩
    ⟨rfl, rfl⟩ (.inl ⟨rfl, .inl rfl⟩) (.inl ⟨rfl, .inr rfl⟩)
    m5 ⟨5, by decide⟩ rfl (by decide) ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ Bool.false_ne_true
    (ext_read (.inr (.inl rfl))) (proto v) (.inr ⟨rfl, rfl⟩)

end CertiFFI.Card.Rules.Release.Export.MemModelSeqlockRunWitness
