/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Card.LessThanBit.SealCycleSamples
public import CertiFFI.Programs.Signer.Function.Card.LessThanBit.SealCycleFirst

open OSWitness.Deploy.MemLink (sealPos)
public section
namespace CertiFFI.Programs.Signer.Function.Card.LessThanBit.SealCycle.Example
open SealPosWitness
open OSWitness.Deploy.MemLink
open OSWitness.Deploy.MemLink OSWitness.Machine
set_option autoImplicit false

variable (x : RealRun)

theorem records : ∀ j u, repeated[j]? = some u → u.kind = .cycle →
    Recorded twice x repeated j u := by
  intro j u hj hc
  obtain ⟨lt,rfl⟩ := List.getElem?_eq_some_iff.mp hj
  change j < 4 at lt
  match j with
  | 0 => exact ⟨obsAt 0,rfl,rfl,rfl⟩
  | 1 => cases hc
  | 2 => exact ⟨obsAt 4,rfl,rfl,rfl⟩
  | 3 => exact ⟨obsAt 4,rfl,rfl,rfl⟩
  | _+4 => omega

/-- The environment step at PC 4 consumes no index. The first of the
two cycles at PC 4 occurs at raw index 2 and recorded index 1. -/
theorem first :
    sealPos twice 4 x = some 1 ∧ sealPos twice 4 x ≠ some 2 ∧
    cycleIdx repeated 2 = 1 ∧ cycleIdx repeated 3 = 2 := by
  have hit : sealPos twice 4 x = some 1 := by
    apply (atCycle (r := 4) (records x) (i := 2) (st := step 4) rfl rfl).mpr
    refine ⟨rfl,?_⟩
    intro j u lt hj hc
    obtain ⟨_,rfl⟩ := List.getElem?_eq_some_iff.mp hj
    match j with
    | 0 => exact (by decide : (0 : VA) ≠ 4)
    | 1 => cases hc
    | _+2 => omega
  exact ⟨hit,by rw [hit]; decide,rfl,rfl⟩

/-- The bound is satisfied on the full sequence, even with a second hit. -/
theorem reached : sealPos twice 4 x = some 1 ∧
    ∃ i st, repeated[i]? = some st ∧ st.kind = .cycle ∧ cycleIdx repeated i = 1 ∧
      st.pre = (obsAt 4).start ∧ st.pre.regs._PC = 4 ∧
      ∀ j u, j < i → repeated[j]? = some u → u.kind = .cycle → u.pre.regs._PC ≠ 4 :=
  ⟨(first x).1, (cut (c := obsAt 4) (records x) (first x).1 rfl).mp (by decide +kernel)⟩

/-- The same projection satisfies the one-way recording condition on
the shorter sequence, but its marker now has no matching cycle. -/
theorem excess :
    (∀ j u, [step 0][j]? = some u → u.kind = .cycle →
      Recorded twice x [step 0] j u) ∧
    sealPos twice 4 x = some 1 ∧
    ¬ ∃ j u, [step 0][j]? = some u ∧ u.kind = .cycle ∧ cycleIdx [step 0] j = 1 := by
  refine ⟨?_,(first x).1,?_⟩
  · intro j u hj _
    obtain ⟨lt,rfl⟩ := List.getElem?_eq_some_iff.mp hj
    have : j = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ lt)
    subst j
    exact ⟨obsAt 0,rfl,rfl,rfl⟩
  · rintro ⟨j,u,hj,hc,idx⟩
    have lt := strict hj hc (List.getElem?_eq_some_iff.mp hj).choose
    rw [idx] at lt
    exact Nat.lt_irrefl 1 lt

end CertiFFI.Programs.Signer.Function.Card.LessThanBit.SealCycle.Example
end
