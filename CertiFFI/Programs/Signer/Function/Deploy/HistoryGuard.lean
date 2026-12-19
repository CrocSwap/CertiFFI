/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Deploy.Contract

/-! No-call guards use the half-open interval before the current action.
The predicate is checked on every possible environment endpoint. -/
public section
namespace CertiFFI.Programs.Signer.Function.Deploy
open OSWitness.Machine OSWitness.Contract OSWitness.Standard OSWitness.Deploy
open IsaWitness.Std (State)
set_option autoImplicit false

variable {O : OSContract} {real : Type} [Sail.SailReal real] {D : DeploymentConstraints O}
  {tid : O.Tid} {x : RealRun} {main i0 i : Nat} {ys : List State} {ks : List O.K}
  {P Q : O.K → State → O.K → State → Prop}

/-- An endpoint satisfying P also satisfies Q, so excluding all Q-good
synchronous decompositions excludes all P-good ones. -/
theorem NoCallSince.contra (h : NoCallSince O real D tid Q x main ys ks i0 i)
    (pq : ∀ k s kp p, P k s kp p → Q k s kp p) :
    NoCallSince O real D tid P x main ys ks i0 i := by
  rintro j s t k l lo hi hs ht hk hl ⟨kp, p, u, chain, good, entry, sync, result⟩
  exact h j s t k l lo hi hs ht hk hl ⟨kp, p, u, chain, pq k s kp p good, entry, sync, result⟩

/-- Induct on the interval length. The step proof may use the guard up to
j, never through j. Ruling out synchronous entry before inspecting the
event outcome covers both a resume and a block. -/
theorem NoCallSince.of_entries
    (exclude : ∀ j, i0 ≤ j → j < i → NoCallSince O real D tid P x main ys ks i0 j →
      ∀ s k, prevState x main ys j = some s → ks[j]? = some k →
      ∀ kp p t, EnvChain O D tid k s kp p → P k s kp p → EntryStep real p t →
        (entryOf p t).kind ≠ .sync) :
    ∀ n, i0 ≤ n → n ≤ i → NoCallSince O real D tid P x main ys ks i0 n := by
  intro n lo
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le lo
  clear lo
  induction d with
  | zero =>
    intro _ j _ _ _ _ _ _
    omega
  | succ d ih =>
    intro hi
    have prior := ih (by omega)
    intro j s t k l lower upper hs ht hk hl sync
    by_cases earlier : j < i0 + d
    · exact prior j s t k l lower earlier hs ht hk hl sync
    have eq : j = i0 + d := by omega
    subst j
    obtain ⟨kp, p, u, chain, good, entry, kind, _⟩ := sync
    exact exclude _ lower (by omega) prior s k hs hk kp p u chain good entry kind

end CertiFFI.Programs.Signer.Function.Deploy
end
