/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Card.CTKernel.KernelExact
public import CertiFFI.Programs.Signer.Function.CTKernel.ECDSA.Values
public import CertiFFI.Programs.Signer.Function.CTKernel.ECDSA.Secp

/-! The three ways a signing call can end, with the return value and the 65 bytes of each. The case is decided in
mathematics, before any step of the program: the key is invalid; there is a first usable candidate; none of the 256 is usable. -/
@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Function.CTKernel.ECDSA
open CertiFFI.Programs.Signer.Function.Card.EcdsaSign
set_option autoImplicit false

/-- The three ways a call can end, with the x0 and the bytes of each. -/
inductive Fate (es : EcdsaSpec) (a : Inputs) : BitVec 64 → Bytes 65 → Prop
  | key (bad : es.secretValid a.sk = false) : Fate es a 0#64 (zeroBytes 65)
  | exhausted (none : ∀ i < 256, ¬ a.Acceptable es i) : Fate es a 0#64 (zeroBytes 65)
  | checked (i : Nat) (hi : i < 256) (b : Bytes 65) (key : es.secretValid a.sk = true)
      (earlier : ∀ m < i, ¬ a.Acceptable es m) (attempt : es.attemptValid a.ctx a.sk a.msg (a.nonce i) b) :
      Fate es a (if es.verifyKeyOk a.sk a.msg (sig64Of65 b) then 1#64 else 0#64)
        (maskBytes (es.verifyKeyOk a.sk a.msg (sig64Of65 b)) b)

variable {es : EcdsaSpec} {a : Inputs} {ret : BitVec 64} {out : Bytes 65}

theorem Fate.exact (u : PayloadUnique es) (h : Fate es a ret out) :
    (ret = 1#64 ↔ ∃ j b, a.Wins es j b) ∧ ∀ j b, a.Wins es j b → b = out := by
  have refuse (no : ∀ j b, ¬ a.Wins es j b) : ((0#64 : BitVec 64) = 1#64 ↔ ∃ j b, a.Wins es j b) ∧
      ∀ j b, a.Wins es j b → b = zeroBytes 65 :=
    ⟨⟨fun e => absurd e (by decide), fun ⟨j, b, w⟩ => (no j b w).elim⟩, fun j b w => (no j b w).elim⟩
  cases h with
  | key bad => exact refuse fun _ _ w => by have k := w.1; rw [bad] at k; exact Bool.noConfusion k
  | exhausted none => exact refuse fun j b w => none j w.2.1 ⟨b, w.2.2.2.1⟩
  | checked i hi b key earlier attempt =>
    have only (j : Nat) (b' : Bytes 65) (w : a.Wins es j b') : b' = b := by
      obtain ⟨_, _, before, valid, _⟩ := w
      have e : j = i := by
        rcases Nat.lt_trichotomy j i with c | c | c
        · exact absurd ⟨b', valid⟩ (earlier j c)
        · exact c
        · exact absurd ⟨b, attempt⟩ (before i c)
      subst e
      exact u _ _ _ _ _ _ valid attempt
    cases ok : es.verifyKeyOk a.sk a.msg (sig64Of65 b) with
    | false =>
      exact refuse fun j b' w => by
        have good := w.2.2.2.2
        rw [only j b' w, ok] at good
        exact Bool.noConfusion good
    | true => exact ⟨⟨fun _ => ⟨i, b, key, hi, earlier, attempt, ok⟩, fun _ => rfl⟩, only⟩

/-- A specification that accepts no key leaves only the refusal. Used to reuse `Zero.failure` unchanged. -/
theorem Finish.refused (h : Finish es a ret out) (no : es.secretValid a.sk = false) :
    ret = 0#64 ∧ out = zeroBytes 65 := by
  cases h with
  | failed => exact ⟨rfl, rfl⟩
  | signed _ _ _ key => rw [no] at key; exact Bool.noConfusion key

/-- The first number below `n` with `p`, or none. -/
theorem firstBelow (p : Nat → Prop) : ∀ n : Nat, (∃ j, j < n ∧ p j ∧ ∀ m < j, ¬ p m) ∨ ∀ i < n, ¬ p i := by
  intro n
  induction n with
  | zero => exact .inr fun _ h => absurd h (Nat.not_lt_zero _)
  | succ n ih =>
    rcases ih with ⟨j, hj, h⟩ | none
    · exact .inl ⟨j, by omega, h⟩
    · by_cases h : p n
      · exact .inl ⟨n, by omega, h, none⟩
      · refine .inr fun i hi => ?_
        rcases Nat.lt_succ_iff_lt_or_eq.mp hi with c | c
        · exact none i c
        · exact c ▸ h

end CertiFFI.Programs.Signer.Function.CTKernel.ECDSA
end
