/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Runtime.Proofs.T3Join
public import CertiFFI.Programs.Signer.Function.Runtime.Defs.T3Seal

public section
set_option autoImplicit false
namespace CertiFFI.Programs.Signer.Runtime.T3
open CertiFFI.Programs.Signer.Function.Card.LessThanBit
open OSWitness.Machine OSWitness.Contract OSWitness.Standard OSWitness.Deploy
open OSWitness.Deploy.MemLink OSWitness.Linux IsaWitness.Std.UserView
open IsaWitness.Std (State)

namespace Pair

private theorem edge {α : Type} (f : α → Bool) {ks : List α} {a b : α} {n : Nat}
    (head : ks[0]? = some a) (first : f a = true)
    (last : ks[n]? = some b) (final : f b = false) :
    ∃ i k k', i < n ∧ ks[i]? = some k ∧ ks[i+1]? = some k' ∧ f k = true ∧ f k' = false := by
  induction n generalizing b with
  | zero =>
    cases Option.some.inj (last.symm.trans head)
    rw [first] at final
    contradiction
  | succ n ih =>
    have hn : n < ks.length := Nat.lt_of_succ_lt (List.getElem?_eq_some_iff.mp last).choose
    have hp := List.getElem?_eq_getElem hn
    cases h : f ks[n] with
    | true => exact ⟨n, _, _, Nat.lt_succ_self _, hp, last, h, final⟩
    | false =>
      obtain ⟨i, k, k', hi, rest⟩ := ih hp h
      exact ⟨i, k, k', Nat.lt_succ_of_lt hi, rest⟩

end Pair

end CertiFFI.Programs.Signer.Runtime.T3
