/- SPDX-License-Identifier: Apache-2.0 -/
module
public import OSWitness.Deploy.MemLink.Interface
public import OSWitness.Standard.V1SeqViewIdx

/-!
# Splitting the signer's history at a raw step

The cut before step `j` has three coordinates. The kernel record at the cut
has index `j`, the next recorded cycle has index `cycleIdx seq j`, and the
next own step has view index `ownIdx main seq j`. Environment steps advance
only the first coordinate. An own atomic step also advances the third.
-/
@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Function.Card.LessThanBit.History
open OSWitness.Machine OSWitness.Contract OSWitness.Deploy.MemLink OSWitness.Standard
set_option autoImplicit false

theorem cycleIdx_add (seq : List RunStep) (j i : Nat) :
    cycleIdx seq (j + i) = cycleIdx seq j + cycleIdx (seq.drop j) i := by
  unfold cycleIdx
  rw [List.take_add, List.filter_append, List.length_append]

theorem ownIdx_add (main : Nat) (seq : List RunStep) (j i : Nat) :
    ownIdx main seq (j + i) = ownIdx main seq j + ownIdx main (seq.drop j) i := by
  simp only [ownIdx, List.take_add, List.filter_append, List.length_append]

theorem states_split (main : Nat) (seq : List RunStep) (j : Nat) :
    threadStates (seq.take j) main ++ threadStates (seq.drop j) main = threadStates seq main := by
  simp only [threadStates, ← List.map_append, ← List.filter_append, List.take_append_drop]

/-- Use the same cut in the observed states, even if some observations repeat. -/
theorem states_cut (main : Nat) (seq : List RunStep) (j : Nat) (x : RealRun)
    (h : (threadStates seq main).map userSide = (x.states main).map userSide) :
    (threadStates (seq.take j) main).map userSide =
        ((x.states main).map userSide).take (ownIdx main seq j) ∧
    (threadStates (seq.drop j) main).map userSide =
        ((x.states main).map userSide).drop (ownIdx main seq j) := by
  have len : ((threadStates (seq.take j) main).map userSide).length = ownIdx main seq j := by
    simp only [threadStates, ownIdx, List.length_map]
  rw [← h, ← states_split main seq j, List.map_append]
  exact ⟨(List.take_left' len).symm, (List.drop_left' len).symm⟩

/-- The record immediately before the cut step belongs to both raw halves.
This says nothing about the projected prefix after trailing environment steps. -/
theorem records_cut {α : Type} {ks : List α} {j : Nat} {k : α} (hk : ks[j]? = some k) :
    (ks.take (j + 1)).getLast? = some k ∧ (ks.drop j)[0]? = some k ∧
    (ks.drop j).getLast? = ks.getLast? := by
  have hj := (List.getElem?_eq_some_iff.mp hk).choose
  refine ⟨?_, by simpa only [List.getElem?_drop, Nat.add_zero] using hk, ?_⟩
  · rw [List.getLast?_eq_getElem?, List.length_take_of_le hj, show j.succ - 1 = j by rfl,
      List.getElem?_take, ite_eq_left (Nat.lt_succ_self j)]
    exact hk
  · rw [List.getLast?_eq_getElem?, List.getLast?_eq_getElem?, List.length_drop,
      List.getElem?_drop, show j + (ks.length - j - 1) = ks.length - 1 by omega]

theorem recorded_drop {P : CycleProj} {x : RealRun} {seq : List RunStep}
    {j i n : Nat} {st : RunStep} (hn : cycleIdx seq j = n)
    (hr : Recorded P x seq (j + i) st) :
    RecordedFrom P x n (seq.drop j) i st := by
  obtain ⟨c, hc, ha, hb⟩ := hr
  rw [cycleIdx_add, hn] at hc
  exact ⟨c, hc, ha, hb⟩

end CertiFFI.Programs.Signer.Function.Card.LessThanBit.History
end
