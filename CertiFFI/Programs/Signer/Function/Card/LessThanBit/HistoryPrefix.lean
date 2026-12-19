/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Card.LessThanBit.HistoryWindow

/-! Project the raw cut to the prefix of the indexed whole view. -/
public section
namespace CertiFFI.Programs.Signer.Function.Card.LessThanBit.History
open Sail OSWitness.Machine OSWitness.Contract OSWitness.Deploy OSWitness.Standard
open IsaWitness.Std (State)
set_option autoImplicit false

variable {O : OSContract} {real : Type} [SailReal real] {D : DeploymentConstraints O}
  {tidOf : Nat → O.Tid} {main j : Nat} {seq : List RunStep} {ks vs : List O.K}
  {x : RealRun} {k0 kS : O.K} {s0 : State}

private theorem take_of_some {α : Type} {l : List α} {n i : Nat} {a : α}
    (h : (l.take n)[i]? = some a) : l[i]? = some a := by
  rw [List.getElem?_take] at h
  split at h
  · exact h
  · contradiction

/-- If the cut directly follows an own action, the projected record
is exactly the raw record at the cut. The empty prefix uses record zero. -/
theorem before_cycle {K : Type} {records : List K} {k : K}
    (atCut : records[j]? = some k)
    (adj : j = 0 ∨ ∃ m t, j = m + 1 ∧ seq[m]? = some t ∧ t.n = main ∧ t.env = false) :
    SegStart main (seq.take j) (records.take (j + 1)) (ownIdx main seq j) k := by
  rcases adj with rfl | ⟨m, t, rfl, ht, hn, he⟩
  · exact .inl ⟨rfl, by simpa only [List.getElem?_take, ite_eq_left (Nat.zero_lt_succ _)]
      using atCut⟩
  · refine .inr ⟨m, t, ?_, hn, he, ?_, ?_⟩
    · rwa [List.getElem?_take, ite_eq_left (Nat.lt_succ_self _)]
    · rw [ownIdx_next ht hn he]
      simp only [ownIdx, List.take_take, Nat.min_eq_left (Nat.le_succ m)]
    · rwa [List.getElem?_take, ite_eq_left (Nat.lt_succ_self _)]

/-- Identify the record from the exact preceding own action, even in
the presence of intervening environment updates. -/
private theorem at_cut (zero : vs[0]? = some k0) (base : ks[0]? = some k0)
    (atView : ∀ i b, (threadStates seq main)[i]? = some b → ViewAt O main seq ks vs i b)
    (cut : SegStart main (seq.take j) (ks.take (j + 1)) (ownIdx main seq j) kS) :
    vs[ownIdx main seq j]? = some kS := by
  rcases cut with ⟨eq, hk⟩ | ⟨m, t, h, hn, he, eq, hk⟩
  · rw [eq]
    exact zero.trans (base.symm.trans (take_of_some hk))
  · have lt := (List.getElem?_eq_some_iff.mp h).choose
    rw [List.length_take] at lt
    have ord : ownIdx main (seq.take j) m = ownIdx main seq m := by
      simp only [ownIdx, List.take_take, Nat.min_eq_left (show m ≤ j by omega)]
    rw [ord] at eq
    have ht := take_of_some h
    obtain ⟨i, u, g, gn, ge, _, pos, recEq⟩ := atView _ _ (post_at_ownIdx ht hn he)
    have := ownIdx_unique g gn ge ht hn he pos
    subst i
    rw [← eq]
    exact recEq.trans (take_of_some hk)

/-- Restrict the whole indexed view without allocating a new kernel
history. The two independent endpoint checks are explicit. -/
theorem prefixView
    (view : CertiFFI.Programs.Signer.Function.Card.LessThanBit.SeqViewV1Data
      O real D tidOf main x k0 (threadStates seq main) vs)
    (base : ks[0]? = some k0)
    (atView : ∀ i b, (threadStates seq main)[i]? = some b → ViewAt O main seq ks vs i b)
    (cut : SegStart main (seq.take j) (ks.take (j + 1)) (ownIdx main seq j) kS)
    (endpoint : prevState x main (threadStates (seq.take j) main)
      (threadStates (seq.take j) main).length = some s0) :
    PrefixView O real D tidOf main x s0 k0 (threadStates (seq.take j) main)
        (vs.take (ownIdx main seq j + 1)) ∧
    (vs.take (ownIdx main seq j + 1)).getLast? = some kS ∧
    (threadStates (seq.take j) main).length + (threadStates (seq.drop j) main).length =
      (x.states main).length := by
  obtain ⟨launch, states, len, zero, own, _⟩ := view
  have hl : (threadStates (seq.take j) main).length = ownIdx main seq j := by
    simp only [threadStates, List.length_map, ownIdx]
  have split := states_split main seq j
  have bound := congrArg List.length split
  rw [List.length_append] at bound
  have last := at_cut zero base atView cut
  refine ⟨⟨launch, ?_, ?_, ?_, ?_, endpoint⟩, (records_cut last).1, ?_⟩
  · rw [hl]
    exact (states_cut main seq j x states).1
  · rw [List.length_take_of_le (by omega), hl]
  · rwa [List.getElem?_take, ite_eq_left (Nat.zero_lt_succ _)]
  · intro i a b k l ha hb hk hl'
    have lt := (List.getElem?_eq_some_iff.mp hb).choose
    refine own i a b k l ?_ ?_ (take_of_some hk) (take_of_some hl')
    · rw [← split]
      cases i with
      | zero => exact ha
      | succ i =>
        change (threadStates (seq.take j) main ++ threadStates (seq.drop j) main)[i]? = some a
        rw [List.getElem?_append_left (by omega)]
        exact ha
    · rwa [← split, List.getElem?_append_left lt]
  · have hlen := congrArg List.length states
    simp only [List.length_map] at hlen
    exact bound.trans hlen

end CertiFFI.Programs.Signer.Function.Card.LessThanBit.History
end
