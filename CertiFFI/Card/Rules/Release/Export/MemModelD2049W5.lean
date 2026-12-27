/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Rules.Release.Export.MemModelMPWitness
public import CertiFFI.Card.Rules.Release.Export.MemModelConcurrencyWitness
public import CertiFFI.Card.Rules.Release.Export.MemModelSeqlockRunWitness
public import CertiFFI.Card.Rules.Release.Export.MemModelRun
@[expose] public section
/-!
# D2049 joint witnesses for Lane CO memmodel exports, batch 5 (boss 084521)

* `MemModelConcurrencyWitness.rank_key`: two events of the SWPA run in rank order.
* `MemModelSeqlockRunWitness.locRel_iff`: a read and a write of the same location
  (`m3` reads `0x500`, which `m0` writes).
* `MemModelSeqlockRunWitness.rank_eq_loc`: injectivity of `(rank, locOf)` on writes. Its
  hypotheses hold only at `a = b`, so the witness is forced (as `rank_eq_loc` in batch 1).
* `MemModelRun.memAt_succ`: the generic end memory `endMemG` on the MP run, step 0.
* `MemModelRun.endMemG_toIface`: the MP run's `STR` cycle (one plain explicit write of a value),
  covered and in range.
-/
open CertiFFI.Card.Rules.Std.MemModel
open CertiFFI.Card.Rules.Release.Export.MemModelRun
open CertiFFI.Card.Rules.Std.MemModel.Conformance
open IsaWitness.Std.MemModel.Conformance.HwRunTrace
namespace CertiFFI.Card.Rules.Release.Export.MemModelD2049W5
set_option autoImplicit false
open IsaWitness.Std.MemModel IsaWitness.Std.MemModel.Bridge

theorem conc_rank_key : ∃ a b p q,
    MemModelConcurrencyWitness.rank a < MemModelConcurrencyWitness.rank b ∧
    MemModelConcurrencyWitness.key a = some p ∧ MemModelConcurrencyWitness.key b = some q :=
  ⟨MemModelConcurrencyWitness.ev0r, MemModelConcurrencyWitness.ev1, _, _, by decide, rfl, rfl⟩

section Seq
open CertiFFI.Card.Rules.Release.Export.MemModelSeqlockRunWitness
theorem seq_locRel_iff : ∃ (_v : Variant) (a b : E),
    ((ex.ev a).isW = true ∨ (ex.ev a).isR = true) ∧
      ((ex.ev b).isW = true ∨ (ex.ev b).isR = true) :=
  ⟨{}, m3, m0, .inr rfl, .inl rfl⟩
theorem seq_rank_eq_loc :
    ∃ a b, evW a = true ∧ evW b = true ∧ rank a = rank b ∧ locOf a = locOf b :=
  ⟨m0, m0, rfl, rfl, rfl, rfl⟩
end Seq

theorem run_memAt_succ : ∃ (_endMem : Conformance.HwTrace → Addr → BitVec 8)
    (R : IsaWitness.Std.MemModel.Conformance.HwRunTrace) (i : Nat) (st : IsaWitness.Std.MemModel.Conformance.HwRunStep), R.steps[i]? = some st :=
  ⟨MemModelRun.endMemG, MemModelMPWitness.T, 0, _, rfl⟩

theorem run_endMemG_toIface : ∃ x : _root_.IsaWitness.Std.MemModel.Bridge.HwTrace, (∀ e ∈ x.log, Thread.Covered Thread.armCls e) ∧
    (∀ e ∈ x.log, Thread.InRange e) :=
  ⟨MemModelMPWitness.cyc [MemModelMPWitness.wrE 0x100 1 .AS_normal] 0,
    by
      intro e he; simp only [MemModelMPWitness.cyc, List.mem_singleton] at he; subst he
      first | rfl | decide,
    by
      intro e he; simp only [MemModelMPWitness.cyc, List.mem_singleton] at he; subst he
      simp [Thread.InRange, MemModelMPWitness.wrE]⟩

end CertiFFI.Card.Rules.Release.Export.MemModelD2049W5
