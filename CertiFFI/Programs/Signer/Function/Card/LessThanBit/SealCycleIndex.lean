/- SPDX-License-Identifier: Apache-2.0 -/
module
public import OSWitness.Deploy.MemLink.Interface

public section
namespace CertiFFI.Programs.Signer.Function.Card.LessThanBit.SealCycle
open OSWitness.Deploy.MemLink OSWitness.Machine
set_option autoImplicit false

variable {seq : List RunStep} {i j n : Nat} {st : RunStep}

/-- The count advances exactly at a cycle. This includes the case in
which the requested raw step is past the end of the sequence. -/
private theorem advance (seq : List RunStep) (i : Nat) :
    cycleIdx seq (i + 1) = cycleIdx seq i +
      (match seq[i]? with
       | some st => match st.kind with | .cycle => 1 | .atomic .. => 0
       | none => 0) := by
  let isCycle := fun st : RunStep => match st.kind with | .cycle => true | _ => false
  change ((seq.take (i + 1)).filter isCycle).length =
    ((seq.take i).filter isCycle).length + _
  rw [List.take_add_one, List.filter_append, List.length_append]
  cases h : seq[i]? with
  | none => rfl
  | some st => cases e : st.kind <;> simp [isCycle, e]

theorem strict (hi : seq[i]? = some st) (hc : st.kind = .cycle) (lt : i < j) :
    cycleIdx seq i < cycleIdx seq j := by
  induction j with
  | zero => omega
  | succ j ih =>
    rw [advance]
    by_cases h : i = j
    · subst j
      rw [hi]
      simp [hc]
    · have := ih (by omega)
      omega

/-- Every index below the prefix cycle count denotes an actual cycle. -/
theorem locate (hn : n < cycleIdx seq j) :
    ∃ i st, i < j ∧ seq[i]? = some st ∧ st.kind = .cycle ∧ cycleIdx seq i = n := by
  induction j with
  | zero => exact absurd hn (Nat.not_lt_zero n)
  | succ j ih =>
    by_cases h : n < cycleIdx seq j
    · obtain ⟨i,s,lt,hs,hc,eq⟩ := ih h
      exact ⟨i,s,by omega,hs,hc,eq⟩
    rw [advance] at hn
    cases hj : seq[j]? with
    | none => rw [hj] at hn; simp at hn; contradiction
    | some s =>
      rw [hj] at hn
      cases hc : s.kind with
      | cycle =>
        simp [hc] at hn
        exact ⟨j,s,Nat.lt_succ_self _,hj,hc,by omega⟩
      | atomic r w y sp => simp [hc] at hn; contradiction

theorem unique {u : RunStep} (hi : seq[i]? = some st) (hc : st.kind = .cycle)
    (hj : seq[j]? = some u) (hd : u.kind = .cycle)
    (same : cycleIdx seq i = cycleIdx seq j) : i = j := by
  rcases Nat.lt_trichotomy i j with lt | eq | gt
  · exact absurd (strict hi hc lt) (by omega)
  · exact eq
  · exact absurd (strict hj hd gt) (by omega)

end CertiFFI.Programs.Signer.Function.Card.LessThanBit.SealCycle
end
