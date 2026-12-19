/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Card.LessThanBit.HistoryWindow

/-! The kernel junction before a cut with trailing environment actions. -/
public section
namespace CertiFFI.Programs.Signer.Function.Card.LessThanBit.History
open OSWitness.Machine OSWitness.Standard
set_option autoImplicit false

variable {main j : Nat} {seq : List RunStep} {K : Type} {ks : List K} {k : K}

/-- Scan back from the cut to the start of the trailing environment
segment, stopping immediately after the last own action or at launch. -/
theorem trailing_env (bound : j ≤ seq.length) :
    ∃ m, EnvSeg seq m j ∧
      (m = 0 ∨ ∃ i t, m = i+1 ∧ seq[i]? = some t ∧ t.env = false) := by
  induction j with
  | zero => exact ⟨0, ⟨by decide, by intros; omega⟩, .inl rfl⟩
  | succ j ih =>
    have hj : seq[j]? = some seq[j] := List.getElem?_eq_some_iff.mpr ⟨bound, rfl⟩
    cases he : seq[j].env with
    | false => exact ⟨j+1, ⟨by omega, by intros; omega⟩, .inr ⟨j, _, rfl, hj, he⟩⟩
    | true =>
      obtain ⟨m, seg, stop⟩ := ih (by omega)
      refine ⟨m, ⟨Nat.le.step seg.1, ?_⟩, stop⟩
      intro i u lo hi hu
      by_cases eq : i = j
      · subst i
        cases Option.some.inj (hj.symm.trans hu)
        exact he
      · exact seg.2 i u lo (by omega) hu

/-- The projected record at j is exactly the record at m. Intermediate
kernel changes may cancel. No equality of intermediate records is needed. -/
theorem cut_record_iff {m : Nat} (len : ks.length = seq.length + 1)
    (hn : ∀ (i : Nat) (t : RunStep), seq[i]? = some t → t.n = main)
    (env : EnvSeg seq m j) (bound : j ≤ seq.length)
    (stop : m = 0 ∨ ∃ i t, m = i+1 ∧ seq[i]? = some t ∧ t.env = false) :
    SegStart main (seq.take j) (ks.take (j+1)) (ownIdx main seq j) k ↔ ks[m]? = some k := by
  have le := env.1
  have atStart (l : K) (h : ks[m]? = some l) :
      SegStart main (seq.take j) (ks.take (j+1)) (ownIdx main seq j) l := by
    rw [ownIdx_env env]
    have recd : (ks.take (j+1))[m]? = some l := by
      rwa [List.getElem?_take, ite_eq_left (by omega)]
    rcases stop with rfl | ⟨i, t, rfl, ht, he⟩
    · exact .inl ⟨rfl, recd⟩
    · refine .inr ⟨i, t, ?_, hn _ _ ht, he, ?_, recd⟩
      · rwa [List.getElem?_take, ite_eq_left (by omega)]
      · rw [ownIdx_next ht (hn _ _ ht) he]
        simp only [ownIdx, List.take_take, Nat.min_eq_left (show i ≤ j by omega)]
  refine ⟨fun cut => ?_, atStart k⟩
  have lt : m < ks.length := by omega
  have h : ks[m]? = some ks[m] := List.getElem?_eq_some_iff.mpr ⟨lt, rfl⟩
  exact h.trans (congrArg some (segStart_unique (atStart _ h) cut))

/-- Match the raw cut record to the projected record by checking the
net effect of the trailing segment, including the empty segment. -/
theorem before_cycle_restored {st : RunStep} (len : ks.length = seq.length + 1)
    (hn : ∀ (i : Nat) (t : RunStep), seq[i]? = some t → t.n = main)
    (hj : seq[j]? = some st) (hk : ks[j]? = some k)
    (restore : ∀ m, EnvSeg seq m j →
      (m = 0 ∨ ∃ i t, m = i+1 ∧ seq[i]? = some t ∧ t.env = false) →
      m < j → ks[m]? = ks[j]?) :
    SegStart main (seq.take j) (ks.take (j+1)) (ownIdx main seq j) k := by
  have bound := Nat.le_of_lt (List.getElem?_eq_some_iff.mp hj).choose
  obtain ⟨m, env, stop⟩ := trailing_env bound
  apply (cut_record_iff len hn env bound stop).2
  rcases Nat.eq_or_lt_of_le env.1 with rfl | lt
  · exact hk
  · exact (restore m env stop lt).trans hk

end CertiFFI.Programs.Signer.Function.Card.LessThanBit.History
end
