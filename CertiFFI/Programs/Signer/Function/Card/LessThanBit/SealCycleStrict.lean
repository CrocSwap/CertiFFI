/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Card.LessThanBit.SealCycleBefore

public section
namespace CertiFFI.Programs.Signer.Function.Card.LessThanBit.SealCycle
open CertiFFI.Card.OS.MemLink
open OSWitness.Machine OSWitness.Contract OSWitness.Standard OSWitness.Deploy.MemLink
open IsaWitness.Std (State)
set_option autoImplicit false

variable {P : CycleProj} {x : RealRun} {r lb : VA} {main off : Nat}
  {seq : List RunStep} {ys : List State}

/-- Check the launch and all preceding own posts for each own step
before the cut. Trailing environment steps never insert a guard at the
cut, even if they modify the raw memory or kernel record. -/
theorem strict_iff (x : RealRun) (j : Nat) :
    (∀ i s, i < (threadStates (seq.take j) main).length →
      prevState x main (threadStates (seq.take j) main) i = some s →
      ¬ Sealed lb off (userSide s)) ↔
    ∀ (m : Nat) (t : RunStep), m < j → seq[m]? = some t → t.n = main → t.env = false →
      (∀ s, x.start main = some s → FrameSafe lb off (userSide {s with mem := x.init})) ∧
      ∀ (i : Nat) (u : RunStep), i < m → seq[i]? = some u → u.n = main → u.env = false →
        FrameSafe lb off (userSide u.post) := by
  induction j with
  | zero => simp [threadStates]
  | succ j ih =>
    by_cases own : ∃ t : RunStep, seq[j]? = some t ∧ t.n = main ∧ t.env = false
    · obtain ⟨t,h,n,e⟩ := own
      rw [before_iff x (.inr ⟨j,t,rfl,h,n,e⟩)]
      constructor
      · rintro ⟨init,posts⟩ m u lt _ _ _
        exact ⟨init (Nat.zero_lt_succ _),fun i v lo => posts i v (by omega)⟩
      · intro checks
        obtain ⟨init,posts⟩ := checks j t (Nat.lt_succ_self _) h n e
        exact ⟨fun _ => init,fun i u lo => posts i u (Nat.lt_of_succ_lt_succ lo)⟩
    · have same : threadStates (seq.take (j+1)) main = threadStates (seq.take j) main := by
        rw [List.take_add_one]
        cases h : seq[j]? with
        | none => simp
        | some t =>
          by_cases n : t.n = main
          · have e : t.env = true := by
              cases he : t.env with
              | false => exact False.elim (own ⟨t,h,n,he⟩)
              | true => rfl
            simp [threadStates,e]
          · simp [threadStates,n]
      rw [same,ih]
      constructor
      · intro checks m t lt h n e
        have ne : m ≠ j := by rintro rfl; exact own ⟨t,h,n,e⟩
        exact checks m t (by omega) h n e
      · intro checks m t lt
        exact checks m t (Nat.lt_succ_of_lt lt)

end CertiFFI.Programs.Signer.Function.Card.LessThanBit.SealCycle
end
