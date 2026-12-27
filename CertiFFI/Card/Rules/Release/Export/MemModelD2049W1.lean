/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Rules.Release.Export.MemModelMPWitness
public import CertiFFI.Card.Rules.Release.Export.MemModelConcurrencyWitness
public import CertiFFI.Card.Rules.Release.Export.MemModelLLSCWitness
public import CertiFFI.Card.Rules.Release.Export.MemModelSeqlockRunWitness
@[expose] public section
/-!
# D2049 joint witnesses for Lane CO memmodel exports, batch 1 (boss 084521)

The four Lane CO witness modules (`MemModelMPWitness`, `MemModelConcurrencyWitness`,
`MemModelLLSCWitness`, `MemModelSeqlockRunWitness`) export finite-case lemmas about their
concrete candidate execution `ex` (`rf_ord`, `po_ord`, `fr_ord`, ...). Each lemma's hypothesis is
a relation of `ex` (or a key/rank/location equation). The constants here show those hypotheses
are met at the module's own execution, as the D2049 gate (`tools/checks/d2049_witness.lean`)
requires: each has exactly the gate's joint type. Rows: `tools/d2049-witnesses.tsv`.

Left in the baseline (no witness, by design): lemmas whose hypothesis is empty at that execution
and that exist to prove it empty (`LLSCWitness.between34`, `lift_rmw_false`), `fr_ord` for the MP
and seqlock runs (no write follows the read-from write at its location, so `fr` is empty), and
rows not yet done (`sameLoc_loc`, `ConcurrencyWitness.rmw_src`, the seqlock `rank_eq_loc` and
`locRel_iff`).
-/
open CertiFFI.Card.Rules.Std.MemModel
open CertiFFI.Card.Rules.Std.MemModel.Conformance
open IsaWitness.Std.MemModel.Conformance.RunEv
namespace CertiFFI.Card.Rules.Release.Export.MemModelD2049W1
set_option autoImplicit false
open IsaWitness.Std.MemModel
section MP
open CertiFFI.Card.Rules.Release.Export.MemModelMPWitness
theorem mp_rf : ∃ w r, ex.rf w r := ⟨ev0, ev3, mp_sees_data⟩
theorem mp_po : ∃ a b, ex.po a b :=
  ⟨ev0, ev1, by first | exact ⟨by decide, rfl⟩ | decide | exact pe01.2.2.2.2.1⟩
theorem mp_co : ∃ a b, ex.co a b := ⟨.init 0x100#64, ev0, rfl, rfl, rfl, by decide⟩
theorem mp_sm : ∃ a b, ex.sm a b := ⟨ev0, ev0, by first | exact ⟨_, rfl, rfl⟩ | decide⟩
theorem mp_R : ∃ r, ex.R r := ⟨ev3, rfl⟩
theorem mp_key_rank : ∃ a b p q, key a = some p ∧ key b = some q ∧ p.1 < q.1 :=
  ⟨ev0, ev1, _, _, rfl, rfl, by decide⟩
theorem mp_rank_eq_loc : ∃ a b, rank a = rank b ∧ locOf' a = locOf' b := ⟨ev0, ev0, rfl, rfl⟩
/-- `trans_ord` at a consumer-shaped relation, `po ∪ rf` (nonempty: `mp_po`, `mp_rf`). -/
theorem mp_trans_ord : ∃ r, Included r ord :=
  ⟨rUnion ex.po ex.rf, fun a b h => h.elim (po_ord a b) (rf_ord a b)⟩
end MP


section Conc
open CertiFFI.Card.Rules.Release.Export.MemModelConcurrencyWitness
theorem conc_rf : ∃ w r, ex.rf w r := ⟨_, ev0r, .inl ⟨rfl, rfl⟩⟩
theorem conc_po : ∃ a b, ex.po a b := ⟨ev0r, ev1, by first | exact ⟨by decide, rfl⟩ | decide⟩
theorem conc_co : ∃ a b, ex.co a b := ⟨.init 0x300#64, ev0w, rfl, rfl, rfl, by decide⟩
theorem conc_fr : ∃ r w, ex.fr r w :=
  ⟨ev0r, ev0w, .init 0x300#64, .inl ⟨rfl, rfl⟩, rfl, rfl, rfl, by decide⟩
theorem conc_sm : ∃ a b, ex.sm a b := ⟨ev1, ev1, by first | exact ⟨_, rfl, rfl⟩ | decide | trivial⟩
theorem conc_R : ∃ r, ex.R r := ⟨ev0r, rfl⟩
theorem conc_key_rank : ∃ a b p q, key a = some p ∧ key b = some q ∧ p.1 < q.1 :=
  ⟨ev0r, ev1, _, _, rfl, rfl, by decide⟩
theorem conc_rank_eq_loc : ∃ a b, rank a = rank b ∧ locOf' a = locOf' b := ⟨ev1, ev1, rfl, rfl⟩
/-- `trans_ord` at `po ∪ rf` (nonempty: `conc_po`, `conc_rf`). -/
theorem conc_trans_ord : ∃ r, Included r ord :=
  ⟨rUnion ex.po ex.rf, fun a b h => h.elim (po_ord a b) (rf_ord a b)⟩
/-- Two distinct events of the `SWPA` cycle (step 0). -/
theorem conc_lift_step : ∃ (rel : ∀ tr : Conformance.HwTrace, Rel tr.carrier)
    (a b : IsaWitness.Std.MemModel.Conformance.RunEv T), IsaWitness.Std.MemModel.Conformance.liftCycleRel T rel a b :=
  ⟨fun _ _ _ => True, ev0r, ev0w, by
    first | trivial | decide | simp [Conformance.liftCycleRel, Conformance.stepCycleRel]⟩
/-- `transGen_head` at the execution's `po`, as `no_hb_from_ev2` uses it on `hb`. -/
theorem conc_transGen : ∃ (α : Type) (r : Rel α) (a b : α), rPlus r a b :=
  ⟨_, ex.po, ev0r, ev1, .single (by first | exact ⟨by decide, rfl⟩ | decide)⟩
end Conc

section LLSC
open CertiFFI.Card.Rules.Release.Export.MemModelLLSCWitness
theorem llsc_rf : ∃ w r, ex.rf w r := ⟨_, e0, .inl ⟨rfl, rfl⟩⟩
theorem llsc_po : ∃ a b, ex.po a b := ⟨e3, e4, po34⟩
theorem llsc_co : ∃ a b, ex.co a b := ⟨e1, e4, (llsc_atomic {}).1⟩
theorem llsc_fr : ∃ r w, ex.fr r w :=
  ⟨e0, e1, .init 0x400#64, .inl ⟨rfl, rfl⟩, rfl, rfl, rfl, by decide⟩
theorem llsc_sm : ∃ a b, ex.sm a b := ⟨e1, e1, by first | exact ⟨_, rfl, rfl⟩ | decide | trivial⟩
theorem llsc_R : ∃ r, ex.R r := ⟨e0, rfl⟩
theorem llsc_rmw : ∃ a b, ex.rmw a b := ⟨e3, e4, .inr pair⟩
theorem llsc_key_rank : ∃ a b p q, key a = some p ∧ key b = some q ∧ p.1 < q.1 :=
  ⟨e0, e1, _, _, rfl, rfl, by decide⟩
theorem llsc_rank_eq_loc : ∃ a b, rank a = rank b ∧ locOf' a = locOf' b := ⟨e1, e1, rfl, rfl⟩
end LLSC

section Seq
open CertiFFI.Card.Rules.Release.Export.MemModelSeqlockRunWitness
theorem seq_rf : ∃ w r, ex.rf w r := ⟨m1, m5, .inr ⟨rfl, rfl⟩⟩
theorem seq_po : ∃ a b, ex.po a b := ⟨m3, m5, by first | exact ⟨by decide, rfl⟩ | decide | trivial⟩
theorem seq_co : ∃ a b, ex.co a b := ⟨m0, m2, rfl, rfl, rfl, by decide⟩
theorem seq_R : ∃ r, ex.R r := ⟨m3, rfl⟩
theorem seq_W : ∃ a, ex.W a := ⟨m0, rfl⟩
theorem seq_ext_read : ∃ x, x = m3 ∨ x = m5 ∨ x = m7 := ⟨m3, .inl rfl⟩
theorem seq_loc_ev : ∃ e, (ex.ev e).isW = true ∨ (ex.ev e).isR = true := ⟨m3, .inr rfl⟩
theorem seq_reader_sees_data : ∃ (_v : Variant) (w' : E), ex.rf w' m5 := ⟨{}, m1, .inr ⟨rfl, rfl⟩⟩
/-- `trans_ord` at `po ∪ rf` (nonempty: `seq_po`, `seq_rf`). -/
theorem seq_trans_ord : ∃ r, Included r ord :=
  ⟨rUnion ex.po ex.rf, fun a b h => h.elim (po_ord a b) (rf_ord a b)⟩
/-- Every cycle of the seqlock run has one memory event, so `liftCycleRelB` relates an event only
to itself there; the witness is that pair (burn-5 C2: no `a ≠ b` exists in this run). -/
theorem seq_lift_rank : ∃ (rel : ∀ tr : Conformance.HwTrace, Rel tr.carrier) (a b : E),
    IsaWitness.Std.MemModel.Conformance.liftCycleRelB T B rel a b :=
  ⟨fun _ _ _ => True, m3, m3, by
    first
    | trivial
    | decide
    | simp [Conformance.liftCycleRelB, Conformance.liftCycleRel, Conformance.stepCycleRel]⟩
end Seq
end CertiFFI.Card.Rules.Release.Export.MemModelD2049W1
