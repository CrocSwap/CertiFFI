/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.CTKernel.ECDSA.Facts.Num

/-! Pratt certificates for p and n of secp256k1. `tools/prime_rows.py` makes both tables from the two
   numbers alone; the kernel checks every row here. -/
@[expose] public section
namespace CertiFFI.Programs.Signer.Function.CTKernel.ECDSA.Facts.Primes
open CertiFFI.Programs.Signer.Function.CTKernel.ECDSA.Facts.Num
set_option autoImplicit false
set_option maxRecDepth 4000

/-- Primes up to 1000 are checked by trial, larger ones by a Lucas row over earlier entries. -/
theorem smalls : ∀ q ∈ [2,3,5,7,11,13,17,19,23,29,31,41,53,59,67,83,97,101,103,109,113,131,149,239,271,293,419,443,461,631,797,887,971],
    Pr q := by
  intro q hq
  have h : [2,3,5,7,11,13,17,19,23,29,31,41,53,59,67,83,97,101,103,109,113,131,149,239,271,293,419,443,461,631,797,887,971].all
    (fun q => Nat.blt 1 q && smallB q q) = true := by decide +kernel
  have := List.all_eq_true.mp h q hq
  simp only [Bool.and_eq_true] at this
  exact small (by simpa [Nat.blt_eq] using this.1) this.2

/-- Extend a list of known primes by one row. -/
theorem ext (ps : List Nat) (hp : ∀ q ∈ ps, Pr q) (p g : Nat) (fs : List Nat)
    (h : (fs.all (fun q => ps.any (Nat.beq q)) && rowB p g fs) = true) :
    (Pr p ∧ ∀ a, a % p ≠ 0 → a^(p-1) % p = 1) ∧ ∀ q ∈ p :: ps, Pr q := by
  simp only [Bool.and_eq_true] at h
  have hr := row p g fs (fun q hq => by
    obtain ⟨r, hr, e⟩ := List.any_eq_true.mp (List.all_eq_true.mp h.1 q hq)
    rw [Nat.eq_of_beq_eq_true e]; exact hp r hr) h.2
  exact ⟨hr, fun q hq => by
    rcases List.mem_cons.mp hq with e | e
    · rw [e]; exact hr.1
    · exact hp q e⟩

/-- All rows in one list: (p, primitive root, prime factors of p-1 with repetition). -/
def rowsOk (ps : List Nat) : List (Nat × Nat × List Nat) → Bool
  | [] => true
  | (p, g, fs) :: t => (fs.all (fun q => ps.any (Nat.beq q)) && rowB p g fs) && rowsOk (p :: ps) t

theorem rows : ∀ (rs : List (Nat × Nat × List Nat)) (ps : List Nat), (∀ q ∈ ps, Pr q) → rowsOk ps rs = true →
    ∀ r ∈ rs, Pr r.1 ∧ ∀ a, a % r.1 ≠ 0 → a^(r.1-1) % r.1 = 1
  | [], _, _, _, r, hr => by simp at hr
  | (p, g, fs) :: t, ps, hp, h, r, hr => by
    simp only [rowsOk, Bool.and_eq_true (_ && _)] at h
    have e := ext ps hp p g fs h.1
    rcases List.mem_cons.mp hr with c | c
    · subst c; exact e.1
    · exact rows t (p :: ps) e.2 h.2 r c

def P := 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffc2f
def N := 0xfffffffffffffffffffffffffffffffebaaedce6af48a03bbfd25e8cd0364141

def tableP : List (Nat × Nat × List Nat) := [
  (13441, 11, [2,2,2,2,2,2,2,3,5,7]),
  (7723, 3, [2,3,3,3,11,13]),
  (5323, 5, [2,3,887]),
  (2621, 2, [2,2,5,131]),
  (24809, 6, [2,2,2,7,443]),
  (1373, 2, [2,2,7,7,7]),
  (13331831, 13, [2,5,971,1373]),
  (173378833005251801, 6, [2,2,2,5,5,2621,24809,13331831]),
  (22149492674086928081353, 5, [2,2,2,3,5323,173378833005251801]),
  (132896956044521568488119, 6, [2,3,22149492674086928081353]),
  (1627, 3, [2,3,271]),
  (2657, 3, [2,2,2,2,2,83]),
  (4423, 3, [2,3,11,67]),
  (41201, 3, [2,2,2,2,5,5,103]),
  (96557, 2, [2,2,101,239]),
  (20113, 10, [2,2,2,2,3,419]),
  (1206781, 10, [2,2,3,5,20113]),
  (7240687, 3, [2,3,1206781]),
  (107590001, 3, [2,2,2,2,5,5,5,5,7,29,53]),
  (255515944373312847190720520512484175977, 3, [2,2,2,7,7,11,1627,2657,4423,41201,96557,7240687,107590001]),
  (205115282021455665897114700593932402728804164701536103180137503955397371, 10, [2,3,5,29,29,31,7723,132896956044521568488119,255515944373312847190720520512484175977]),
  (P, 3, [2,3,7,13441,205115282021455665897114700593932402728804164701536103180137503955397371])]

def tableN : List (Nat × Nat × List Nat) := [
  (16699, 3, [2,3,11,11,23]),
  (2861, 2, [2,2,5,11,13]),
  (85831, 3, [2,3,5,2861]),
  (2011, 3, [2,3,5,67]),
  (4681609, 23, [2,2,2,3,97,2011]),
  (107361793816595537, 3, [2,2,2,2,16699,85831,4681609]),
  (4051, 10, [2,3,3,3,3,5,5]),
  (120233, 3, [2,2,2,7,19,113]),
  (9349, 2, [2,2,3,19,41]),
  (44706919, 6, [2,3,797,9349]),
  (174723607534414371449, 3, [2,2,2,17,59,4051,120233,44706919]),
  (2731, 3, [2,3,5,7,13]),
  (305873, 3, [2,2,2,2,7,2731]),
  (1409, 3, [2,2,2,2,2,2,2,11]),
  (28181, 2, [2,2,5,1409]),
  (545358713, 5, [2,2,2,41,59,28181]),
  (1871, 14, [2,5,11,17]),
  (1627771, 3, [2,3,5,29,1871]),
  (297159362677, 2, [2,2,3,3,11,461,1627771]),
  (29047611873442575647497758179, 2, [2,293,305873,545358713,297159362677]),
  (341948486974166000522343609283189, 2, [2,2,3,3,3,109,29047611873442575647497758179]),
  (N, 7, [2,2,2,2,2,2,3,149,631,107361793816595537,174723607534414371449,341948486974166000522343609283189])]

theorem okP : rowsOk [2,3,5,7,11,13,17,19,23,29,31,41,53,59,67,83,97,101,103,109,113,131,149,239,271,293,419,443,461,631,797,887,971] tableP = true := by
  decide +kernel
theorem okN : rowsOk [2,3,5,7,11,13,17,19,23,29,31,41,53,59,67,83,97,101,103,109,113,131,149,239,271,293,419,443,461,631,797,887,971] tableN = true := by
  decide +kernel

theorem primeP : Pr P ∧ ∀ a, a % P ≠ 0 → a^(P-1) % P = 1 :=
  rows tableP _ smalls okP (P, _, _) (List.mem_of_getElem? (i := 21) (by rfl))
theorem primeN : Pr N ∧ ∀ a, a % N ≠ 0 → a^(N-1) % N = 1 :=
  rows tableN _ smalls okN (N, _, _) (List.mem_of_getElem? (i := 21) (by rfl))

end CertiFFI.Programs.Signer.Function.CTKernel.ECDSA.Facts.Primes
end
