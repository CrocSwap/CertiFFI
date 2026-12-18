/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Runtime.Defs.T3HexChunk
public import CertiFFI.Programs.Signer.Function.Runtime.Defs.PremiseM2
public section
namespace CertiFFI.Programs.Signer.Runtime.T3
open IsaWitness.Release.Export.T3NLaunch SignerImage
set_option autoImplicit false
namespace EntryHex
theorem appCheck (l r : List Char) (i n : Nat) (hlen : l.length = 2*n)
    (a : verify l i = true) (b : verify r (i+n) = true) : verify (l ++ r) i = true := by
  induction n generalizing l i with
  | zero =>
    simp only [Nat.mul_zero,List.length_eq_zero_iff] at hlen
    subst l
    exact b
  | succ n ih =>
    match l with
    | [] | [_] => simp at hlen <;> omega
    | x::y::xs =>
      simp only [List.length_cons] at hlen
      simp only [verify, Bool.or_eq_true, Bool.and_eq_true] at a
      simp only [List.cons_append, verify, Bool.or_eq_true, Bool.and_eq_true]
      rcases a with a | ⟨h,hv⟩
      · exact Or.inl a
      · exact Or.inr ⟨h, ih xs (i+1) (by omega) hv (by rw [show i+1+n = i + n.succ by omega]; exact b)⟩

theorem valid {l : List Char} {i j : Nat} (v : verify l i = true)
    (hj : 2*j+1 < l.length) (hi : i + j < 4096) :
    BitVec.ofNat 8 (16 * nib (l.getD (2*j) '0') + nib (l.getD (2*j+1) '0')) =
      codeByte (i+j) := by
  induction j generalizing l i with
  | zero =>
    match l with
    | [] | [_] => simp at hj
    | a::b::l =>
      have hn : ¬4096 ≤ i := by omega
      simp only [verify, decide_eq_true_eq, Bool.or_eq_true, Bool.and_eq_true,
        beq_iff_eq, hn, false_or] at v
      exact v.1
  | succ j ih =>
    match l with
    | [] | [_] => simp at hj <;> omega
    | a::b::l =>
      have hn : ¬4096 ≤ i := by omega
      simp only [verify, decide_eq_true_eq, Bool.or_eq_true, Bool.and_eq_true,
        hn, false_or] at v
      simp only [List.length_cons] at hj
      have h := ih (l := l) (i := i+1) v.2 (by omega) (by omega)
      rw [show 2 * j.succ = 2*j + 2 by omega, show i + j.succ = i + 1 + j by omega]
      exact h
theorem cat {s t : String} {i n : Nat} (a : Good s i n) (b : Good t (i+46*n) 1) :
    Good (s++t) i (n+1) := by
  obtain ⟨ha,va⟩ := a
  obtain ⟨hb,vb⟩ := b
  constructor
  · rw [String.length_append,ha,hb]; omega
  · rw [String.toList_append]
    exact appCheck _ _ i (46*n) (by rw [String.length_toList, ha]; omega) va vb

theorem leaf {s : String} {i : Nat}
    (h : s.toList.length = 92 ∧ verify s.toList i = true) : Good s i 1 :=
  ⟨h.1,h.2⟩

end EntryHex

end CertiFFI.Programs.Signer.Runtime.T3
