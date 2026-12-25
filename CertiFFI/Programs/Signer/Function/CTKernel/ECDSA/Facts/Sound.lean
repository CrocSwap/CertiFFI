/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.CTKernel.ECDSA.Facts.Order
public import CertiFFI.Programs.Signer.Function.CTKernel.ECDSA.Facts.Primes

/-! VerifyKeySound from the order of G and Fermat modulo n. -/
@[expose] public section
namespace CertiFFI.Programs.Signer.Function.CTKernel.ECDSA.Facts.Sound
open CertiFFI.Math.WeierstrassJac CertiFFI.Programs.Signer.Function.CTKernel.EC
open CertiFFI.Programs.Signer.Function.Card.EcdsaSign
open CertiFFI.Programs.Signer.Function.CTKernel.ECDSA.Secp
set_option autoImplicit false

theorem smul_mul {α : Type} (M : AddMonoidLaw α) (a : Nat) (p : α) : ∀ b, smul M (a*b) p = smul M b (smul M a p)
  | 0 => rfl
  | b+1 => by rw [Nat.mul_succ, smul_add, smul_mul M a p b]; rfl

theorem smul_zero_pt {α : Type} (M : AddMonoidLaw α) : ∀ b, smul M b M.zero = M.zero
  | 0 => rfl
  | b+1 => by rw [smul_succ, smul_zero_pt M b, M.add_zero]

theorem primeN : Facts.Num.Pr n ∧ ∀ a, a % n ≠ 0 → a^(n-1) % n = 1 := by
  rw [Facts.Order.n_eq]; exact Facts.Primes.primeN

/-- w = s^(n-2) is the inverse of s modulo n. -/
theorem inv_n (s : Nat) (h0 : 0 < s) (h : s < n) : s * ((s % n)^(n-2) % n) % n = 1 := by
  have h1 := primeN.2 s (by rw [Nat.mod_eq_of_lt h]; omega)
  have hn := primeN.1.1
  rw [Nat.mod_eq_of_lt h, Nat.mul_mod_mod, ← h1]
  have : n - 1 = (n-2) + 1 := by omega
  rw [this, Nat.pow_succ, Nat.mul_comm]

variable (hp : CoprimeP) (cl : Closed hp) (ha : Assoc hp)

theorem G_ne : G ≠ (M hp cl ha).zero := by
  intro h
  have := congrArg embed h
  rw [Facts.Order.embedG] at this
  change AffPt.pt _ _ = AffPt.inf at this
  cases this

/-- 0 < d < n gives d·G ≠ O. -/
theorem key_ne (d : Nat) (h0 : 0 < d) (h : d < n) : smul (M hp cl ha) d G ≠ (M hp cl ha).zero := by
  intro hz
  apply G_ne hp cl ha
  have hi := inv_n d h0 h
  generalize (d % n)^(n-2) % n = w at hi
  have h1 : smul (M hp cl ha) (d*w) G = (M hp cl ha).zero := by rw [smul_mul, hz, smul_zero_pt]
  have h2 : d*w = n*(d*w/n) + 1 := by have := Nat.div_add_mod (d*w) n; rw [hi] at this; exact this.symm
  rw [h2, smul_add, smul_mul, Facts.Order.nG, smul_zero_pt, (M hp cl ha).zero_add] at h1
  have h3 : smul (M hp cl ha) 1 G = G := (M hp cl ha).zero_add G
  rw [h3] at h1; exact h1

/-- The check with its exponent named: a literal exponent of this size must never reach the kernel's `Nat.pow`. -/
theorem sound_aux (sk msg : Bytes 32) (sig : Bytes 64) (e : Nat) (he : n - 2 = e)
    (h : (canonical (Drbg.decode sk) && canonical (rOf sig) && canonical (sOf sig) && decide (sOf sig ≤ n / 2) &&
      matchX ((M hp cl ha).add (smul (M hp cl ha) (Drbg.decode msg % n * ((sOf sig % n)^e % n) % n) G)
        (smul (M hp cl ha) (rOf sig % n * ((sOf sig % n)^e % n) % n) (smul (M hp cl ha) (Drbg.decode sk % n) G)))
        (rOf sig)) = true) : verifySound hp cl ha sk msg sig := by
  unfold verifySound
  dsimp only
  generalize Drbg.decode sk = d at h ⊢
  generalize Drbg.decode msg = z at h ⊢
  generalize rOf sig = r at h ⊢
  generalize sOf sig = s at h ⊢
  simp only [Bool.and_eq_true, canonical, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨hd0, hd⟩, hr0, hr⟩, hs0, hs⟩, hlow⟩, hx⟩ := h
  have hw := inv_n s hs0 hs
  rw [he] at hw
  have hl : (s % n)^e % n < n := Nat.mod_lt _ (by omega)
  generalize (s % n)^e % n = w at hx hw hl
  refine ⟨hd0, hd, key_ne hp cl ha d hd0 hd, hr0, hr, hs0, hlow, w, hl, hw, ?_⟩
  rw [Nat.mod_eq_of_lt hd, Nat.mod_eq_of_lt hr, Nat.mod_mul_mod, Nat.mul_comm z w, Nat.mul_comm r w] at hx
  unfold matchX at hx
  split at hx
  · exact absurd hx (by decide)
  · next x y e => exact ⟨x, y, e, by simpa using hx⟩

theorem verifyKeySound : VerifyKeySound hp cl ha :=
  fun sk msg sig h => sound_aux hp cl ha sk msg sig (n-2) rfl h

end CertiFFI.Programs.Signer.Function.CTKernel.ECDSA.Facts.Sound
end
