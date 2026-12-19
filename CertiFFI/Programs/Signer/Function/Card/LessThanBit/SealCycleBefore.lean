/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Card.LessThanBit.SealCycleGuard

public section
namespace CertiFFI.Programs.Signer.Function.Card.LessThanBit.SealCycle
open CertiFFI.Card.OS.MemLink
open OSWitness.Machine OSWitness.Contract OSWitness.Standard OSWitness.Deploy.MemLink
open IsaWitness.Std (State)
set_option autoImplicit false

variable {P : CycleProj} {x : RealRun} {r lb : VA} {main off : Nat}
  {seq : List RunStep} {ys : List State}

private theorem dropEndpoint (x : RealRun) (s : State) :
    (∀ i t, i < (ys ++ [s]).length → prevState x main (ys ++ [s]) i = some t →
      ¬ Sealed lb off (userSide t)) ↔
    (∀ i t, prevState x main ys i = some t → ¬ Sealed lb off (userSide t)) := by
  rw [List.length_append,List.length_singleton]
  constructor
  · intro h i t hi
    cases i with
    | zero => exact h 0 t (Nat.zero_lt_succ _) hi
    | succ i =>
      change ys[i]? = some t at hi
      have lt := (List.getElem?_eq_some_iff.mp hi).choose
      exact h (i+1) t (Nat.succ_lt_succ lt) ((List.getElem?_append_left lt).trans hi)
  · intro h i t lt ht
    cases i with
    | zero => exact h 0 t ht
    | succ i =>
      change (ys ++ [s])[i]? = some t at ht
      rw [List.getElem?_append_left (Nat.lt_of_succ_lt_succ lt)] at ht
      exact h (i+1) t ht

/-- When the marker follows an own step, its pre-state is excluded
from the strict guard. At raw index zero the entire guard is empty. -/
theorem before_iff (x : RealRun) {j : Nat}
    (direct : j = 0 ∨ ∃ (m : Nat) (t : RunStep), j = m+1 ∧ seq[m]? = some t ∧
      t.n = main ∧ t.env = false) :
    (∀ i s, i < (threadStates (seq.take j) main).length →
      prevState x main (threadStates (seq.take j) main) i = some s →
      ¬ Sealed lb off (userSide s)) ↔
    (0 < j → ∀ s, x.start main = some s → FrameSafe lb off (userSide {s with mem := x.init})) ∧
    (∀ (i : Nat) (u : RunStep), i+1 < j → seq[i]? = some u → u.n = main → u.env = false →
      FrameSafe lb off (userSide u.post)) := by
  rcases direct with rfl|⟨m,t,rfl,hm,hn,he⟩
  · simp [threadStates]
  have eq : threadStates (seq.take (m+1)) main =
      threadStates (seq.take m) main ++ [t.post] := by
    simp [threadStates,List.take_add_one,hm,hn,he]
  rw [eq,dropEndpoint,guard_iff (main := main) (seq := seq.take m) x rfl]
  constructor
  · rintro ⟨init,posts⟩
    refine ⟨fun _ => init,?_⟩
    intro i u lt hi
    exact posts i u (by rw [List.getElem?_take,ite_eq_left (Nat.lt_of_succ_lt_succ lt),hi])
  · rintro ⟨init,posts⟩
    refine ⟨init (Nat.zero_lt_succ _),?_⟩
    intro i u hi
    rw [List.getElem?_take] at hi
    split at hi
    · exact posts i u (Nat.succ_lt_succ (by assumption)) hi
    · cases hi

end CertiFFI.Programs.Signer.Function.Card.LessThanBit.SealCycle
end
