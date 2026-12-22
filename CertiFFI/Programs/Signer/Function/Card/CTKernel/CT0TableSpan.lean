/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Card.CTKernel.CT0TableCert

/-! Slice a reached execution at the beginning of an ordinary block.
A timed prefix supplies both the snapshot and progress to its next cycle. -/
@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Function.Card.CTKernel.CT0Table
open CertiFFI.Card.Walk CT0Route CT0Plan CT0KernelEnv CT0ScIsZero
open CertiFFI.Programs.Signer.Function.CTKernel.Gen.CtTableSelect
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof
open IsaWitness.Release.Export.FormInventory (fullInventory)
set_option autoImplicit false

variable {E : Region.Env} {c : Context} {P : State → Prop} {a k m : Nat}
    {R : Nat → State → Prop}

theorem cut {n : Nat} {s : State} (hs : reached P (a+n) s) :
    ∃ u, reached P a u ∧ Trace n u s := by
  induction n generalizing s with
  | zero => exact ⟨s,hs,.zero _⟩
  | succ n ih =>
    obtain ⟨x,hx,r⟩ := hs
    obtain ⟨t,r',e⟩ := unsnoc (k := a+n) r
    have ht : reached (reached P a) n t := ih ⟨x,hx,r'⟩
    exact reached_up ht e

theorem unique {n : Nat} {u v w : State} (r : Trace n u v) (r' : Trace n u w) :
    v = w := by
  induction r with
  | zero => cases r'; rfl
  | succ e _ ih =>
    cases r' with
    | succ f t =>
      cases userCycle_det e f
      exact ih t

structure Segment (E : Region.Env) (c : Context) (P : State → Prop)
    (a k m : Nat) (R : Nat → State → Prop) : Prop where
  entry : ∀ s, reached P a s → Region.At E (c.pc listing k) s
  run : ∀ s, reached P a s → ∀ j, 0 < j → j ≤ m →
    ∃ t, Trace j s t ∧ Region.At E (c.pc listing (k+j)) t ∧ R j t

theorem Segment.post (h : Segment E c P a k m R) {j : Nat} (pos : 0 < j)
    (bound : j ≤ m) {s : State} (hs : reached P (a+j) s) :
    Region.At E (c.pc listing (k+j)) s ∧ R j s := by
  obtain ⟨u,hu,r⟩ := cut (a := a) hs
  obtain ⟨t,rt,ht⟩ := h.run u hu j pos bound
  rwa [unique r rt]

theorem Segment.step (h : Segment E c P a k m R) (j : Nat) (hj : j < m)
    (s : State) (hs : reached P (a+j) s) :
    Region.At E (c.pc listing (k+j)) s ∧ ∃ t, UserCycle Rat fullInventory s t := by
  constructor
  · by_cases z : j = 0
    · subst j; exact h.entry s hs
    exact (h.post (by omega) (by omega) hs).1
  · obtain ⟨u,hu,r⟩ := cut (a := a) hs
    obtain ⟨t,rt,_⟩ := h.run u hu (j+1) (by omega) hj
    exact ⟨t,lastCycle r rt⟩

end CertiFFI.Programs.Signer.Function.Card.CTKernel.CT0Table
end
