/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Card.CTKernel.PlacementFacts
public import CertiFFI.Card.Entry.StoreCoverage

/-! Restrict a caller's writable budget and its separated inputs to a nested frame. -/
@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Function.Card.CTKernel.Standalone
open CertiFFI.Card.Interrupt CertiFFI.Card.Entry CertiFFI.Card.Walk CertiFFI.Card.Walk.CalleeFrame
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView OSWitness.Machine
open CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep
open CertiFFI.Card.Rules.Release.Export KitMem
set_option autoImplicit false

variable {P : VA → Prop} {E : Env} {s : State} {p q : VA} {a b n m : Nat}

theorem Apart.outside (l : SpanAt P p n a) (r : SpanAt P q m b)
    (len : 0 < n) (pos : 0 < m) (sep : ∀ j, j < m → n ≤ (q + BitVec.ofNat 64 j - p).toNat) :
    Apart p n q m := by
  have lp := l.low
  have lq := r.low
  unfold Apart
  by_cases h : q.toNat + m ≤ p.toNat
  · exact Or.inr h
  have ht := sep (p.toNat - q.toNat) (by omega)
  rw [BitVec.toNat_sub,withinNat r _ (by omega)] at ht
  omega

theorem budgetSpan (stores : StoreCoverage E P s) (budget : ByteBudget E s p n) :
    SpanAt P p n 16 := by
  have h := (budget.write 0 n (by omega)).toWriteOK
  simp only [show BitVec.ofNat 64 0 = 0#64 from rfl,BitVec.add_zero] at h
  have al := budget.alignBot
  unfold Mem.Store.isAligned at al
  exact stores.span h (beq_iff_eq.mp al)

end CertiFFI.Programs.Signer.Function.Card.CTKernel.Standalone
end
