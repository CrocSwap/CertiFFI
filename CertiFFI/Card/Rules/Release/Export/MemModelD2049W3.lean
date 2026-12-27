/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Rules.Release.Export.MemModelSeqlockSection
open IsaWitness.Std.MemModel.Bridge (runBars)
open IsaWitness.Std.MemModel.Conformance (BlocksAtAtomicMTB RealizesRunMTBar RunEvB sameThreadCycles)
open IsaWitness.Std.MemModel.Bridge (RunTrace)
@[expose] public section
/-!
# D2049 joint witnesses for Lane CO memmodel exports, batch 3 (boss 084521)

The three seqlock reader theorems, in the D2049 gate's joint-type form, at the rule-13 seqlock run
of `MemModelSeqlockRunWitness` (counter reads `m3`, `m7`; data read `m5`; counter write `m2`;
`DMB ISHLD` at steps 4 and 6), variant `{}`. The arguments are those of the existing
applications `MemModelSeqlockRunWitness.pass`, `.snapshot` and `.section_snapshot`.

The run is hand-built (bridge log format, no Sail execution): as for every Lane CO witness, this
shows the hypotheses are jointly satisfiable, not that a Sail run meets them (D2049; W1/W3/W4).

`WriterProtocol` clause 2 is vacuous at this run (burn-5 N2): the only kernel writes are `m0`, `m1`
(data) and `m2` (`ws`), so no kernel data write is at or after `ws`'s step. The witness is the
quiescent-writer case; a writer-after-pass run would exercise clause 2 (not required by D2049).
-/
open CertiFFI.Card.Rules.Std.MemModel
open CertiFFI.Card.Rules.Release.Export.MemModelSeqlockRun
open CertiFFI.Card.Rules.Std.MemModel.Bridge
open IsaWitness.Std.MemModel.Bridge.RunTrace
open CertiFFI.Card.Rules.Std.MemModel.Conformance
open IsaWitness.Std.MemModel.Conformance.HwRunTrace
open IsaWitness.Std.MemModel.Conformance.RunEvB
open CertiFFI.Card.Rules.Std.MemModel.Seqlock
namespace CertiFFI.Card.Rules.Release.Export.MemModelD2049W3
set_option autoImplicit false
open IsaWitness.Std.MemModel IsaWitness.Std.MemModel.Bridge IsaWitness.Std.MemModel.Conformance
open CertiFFI.Card.Rules.Release.Export.MemModelRunB CertiFFI.Card.Rules.Release.Export.MemModelRunMT
open CertiFFI.Card.Rules.Release.Export.MemModelSeqlockRunWitness

theorem seq_pass_sail :
    ∃ (v : Variant) (R : RunTrace) (thr : Nat → Nat)
      (ex : CandidateExec (RunEvB R.toIface (runBars R))),
      RealizesRunMTBar v R.toIface thr (runBars R) ex ∧
      BlocksAtAtomicMTB v R.toIface (runBars R) ex ∧
      ∃ (rs1 rd rs2 ws : RunEvB R.toIface (runBars R))
        (i1 ib1 id ib2 i2 : Fin R.toIface.steps.length)
        (k1 : Fin (runBars R ib1.val).length) (k2 : Fin (runBars R ib2.val).length),
        rs1.stepIdx = some i1.val ∧ rd.stepIdx = some id.val ∧ rs2.stepIdx = some i2.val ∧
        (i1.val < ib1.val ∧ ib1.val < id.val ∧ id.val < ib2.val ∧ ib2.val < i2.val) ∧
        (sameThreadCycles R.toIface thr i1 ib1 ∧ sameThreadCycles R.toIface thr ib1 id ∧
          sameThreadCycles R.toIface thr id ib2 ∧ sameThreadCycles R.toIface thr ib2 i2) ∧
        (runBars R ib1.val)[k1] = .dmbLd ∧ (runBars R ib2.val)[k2] = .dmbLd ∧
        ((ex.Exp rs1 ∧ ex.R rs1) ∧ (ex.Exp rd ∧ ex.R rd) ∧ (ex.Exp rs2 ∧ ex.R rs2)) ∧
        (¬ ex.NoRet rs1 ∧ ¬ ex.NoRet rd) ∧
        (Seqlock.ExtToWrites ex rs1 ∧ Seqlock.ExtToWrites ex rd ∧ Seqlock.ExtToWrites ex rs2) ∧
        (ex.Exp ws ∧ ex.W ws) ∧ ex.rf ws rs1 ∧ ex.rf ws rs2 :=
  ⟨{}, run, thr, ex, realizes {}, blocks {}, m3, m5, m7, m2,
    ⟨3, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩, ⟨7, by decide⟩,
    ⟨0, by decide⟩, ⟨0, by decide⟩, rfl, rfl, rfl, by decide, ⟨rfl, rfl, rfl, rfl⟩, rfl, rfl,
    ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩, ⟨Bool.false_ne_true, Bool.false_ne_true⟩,
    ⟨ext_read (.inl rfl), ext_read (.inr (.inl rfl)), ext_read (.inr (.inr rfl))⟩,
    ⟨rfl, rfl⟩, .inl ⟨rfl, .inl rfl⟩, .inl ⟨rfl, .inr rfl⟩⟩

theorem seq_snapshot :
    ∃ (v : Variant) (R : RunTrace) (thr : Nat → Nat)
      (ex : CandidateExec (RunEvB R.toIface (runBars R))),
      RealizesRunMTBar v R.toIface thr (runBars R) ex ∧
      BlocksAtAtomicMTB v R.toIface (runBars R) ex ∧
      ∃ (rs1 rd rs2 ws : RunEvB R.toIface (runBars R))
        (i1 ib1 id ib2 i2 : Fin R.toIface.steps.length)
        (k1 : Fin (runBars R ib1.val).length) (k2 : Fin (runBars R ib2.val).length),
        rs1.stepIdx = some i1.val ∧ rd.stepIdx = some id.val ∧ rs2.stepIdx = some i2.val ∧
        (i1.val < ib1.val ∧ ib1.val < id.val ∧ id.val < ib2.val ∧ ib2.val < i2.val) ∧
        (sameThreadCycles R.toIface thr i1 ib1 ∧ sameThreadCycles R.toIface thr ib1 id ∧
          sameThreadCycles R.toIface thr id ib2 ∧ sameThreadCycles R.toIface thr ib2 i2) ∧
        (runBars R ib1.val)[k1] = .dmbLd ∧ (runBars R ib2.val)[k2] = .dmbLd ∧
        ((ex.Exp rs1 ∧ ex.R rs1) ∧ (ex.Exp rd ∧ ex.R rd) ∧ (ex.Exp rs2 ∧ ex.R rs2)) ∧
        (¬ ex.NoRet rs1 ∧ ¬ ex.NoRet rd) ∧
        (Seqlock.ExtToWrites ex rs1 ∧ Seqlock.ExtToWrites ex rd ∧ Seqlock.ExtToWrites ex rs2) ∧
        (ex.Exp ws ∧ ex.W ws) ∧ ex.rf ws rs1 ∧ ex.rf ws rs2 ∧
        MemModelSeqlockRun.WriterProtocol v ex ws rd ∧
        ∃ w' : RunEvB R.toIface (runBars R), ex.rf w' rd :=
  ⟨{}, run, thr, ex, realizes {}, blocks {}, m3, m5, m7, m2,
    ⟨3, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩, ⟨7, by decide⟩,
    ⟨0, by decide⟩, ⟨0, by decide⟩, rfl, rfl, rfl, by decide, ⟨rfl, rfl, rfl, rfl⟩, rfl, rfl,
    ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩, ⟨Bool.false_ne_true, Bool.false_ne_true⟩,
    ⟨ext_read (.inl rfl), ext_read (.inr (.inl rfl)), ext_read (.inr (.inr rfl))⟩,
    ⟨rfl, rfl⟩, .inl ⟨rfl, .inl rfl⟩, .inl ⟨rfl, .inr rfl⟩, proto {}, m1, .inr ⟨rfl, rfl⟩⟩

theorem seq_section :
    ∃ (v : Variant) (R : RunTrace) (thr : Nat → Nat)
      (ex : CandidateExec (RunEvB R.toIface (runBars R))),
      RealizesRunMTBar v R.toIface thr (runBars R) ex ∧
      BlocksAtAtomicMTB v R.toIface (runBars R) ex ∧
      ∃ (rs1 rs2 ws : RunEvB R.toIface (runBars R)) (i1 ib1 ib2 i2 : Fin R.toIface.steps.length)
        (k1 : Fin (runBars R ib1.val).length) (k2 : Fin (runBars R ib2.val).length),
        rs1.stepIdx = some i1.val ∧ rs2.stepIdx = some i2.val ∧
        i1.val < ib1.val ∧ ib2.val < i2.val ∧
        sameThreadCycles R.toIface thr i1 ib1 ∧ sameThreadCycles R.toIface thr ib2 i2 ∧
        (runBars R ib1.val)[k1] = .dmbLd ∧ (runBars R ib2.val)[k2] = .dmbLd ∧
        ((ex.Exp rs1 ∧ ex.R rs1) ∧ (ex.Exp rs2 ∧ ex.R rs2)) ∧ ¬ ex.NoRet rs1 ∧
        (Seqlock.ExtToWrites ex rs1 ∧ Seqlock.ExtToWrites ex rs2) ∧
        (ex.Exp ws ∧ ex.W ws) ∧ ex.rf ws rs1 ∧ ex.rf ws rs2 ∧
        ∃ (rd : RunEvB R.toIface (runBars R)) (id : Fin R.toIface.steps.length),
          rd.stepIdx = some id.val ∧ (ib1.val < id.val ∧ id.val < ib2.val) ∧
          (sameThreadCycles R.toIface thr ib1 id ∧ sameThreadCycles R.toIface thr id ib2) ∧
          (ex.Exp rd ∧ ex.R rd) ∧ ¬ ex.NoRet rd ∧ Seqlock.ExtToWrites ex rd ∧
          MemModelSeqlockRun.WriterProtocol v ex ws rd ∧
          ∃ w' : RunEvB R.toIface (runBars R), ex.rf w' rd :=
  ⟨{}, run, thr, ex, realizes {}, blocks {}, m3, m7, m2,
    ⟨3, by decide⟩, ⟨4, by decide⟩, ⟨6, by decide⟩, ⟨7, by decide⟩,
    ⟨0, by decide⟩, ⟨0, by decide⟩, rfl, rfl, by decide, by decide, rfl, rfl, rfl, rfl,
    ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩, Bool.false_ne_true,
    ⟨ext_read (.inl rfl), ext_read (.inr (.inr rfl))⟩,
    ⟨rfl, rfl⟩, .inl ⟨rfl, .inl rfl⟩, .inl ⟨rfl, .inr rfl⟩,
    m5, ⟨5, by decide⟩, rfl, by decide, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, Bool.false_ne_true,
    ext_read (.inr (.inl rfl)), proto {}, m1, .inr ⟨rfl, rfl⟩⟩

end CertiFFI.Card.Rules.Release.Export.MemModelD2049W3
