/- SPDX-License-Identifier: Apache-2.0 -/
module

/-! Lucas/Pratt primality without Mathlib: one certificate gives coprimality AND Fermat's little theorem. -/
@[expose] public section
namespace CertiFFI.Programs.Signer.Function.CTKernel.ECDSA.Facts.Num
set_option autoImplicit false

/-- `a^e % m` by squaring; the kernel evaluates it with its fast Nat operations. -/
def powMod (m : Nat) : Nat → Nat → Nat → Nat
  | 0, _, _ => 1 % m
  | f+1, a, e => bif Nat.beq (e % 2) 1 then a * powMod m f (a*a % m) (e/2) % m else powMod m f (a*a % m) (e/2)

theorem powMod_eq (m : Nat) : ∀ f a e, e < 2^f → powMod m f a e = a^e % m
  | 0, a, e, h => by have : e = 0 := by simpa using h
                     subst this; simp [powMod]
  | f+1, a, e, h => by
    have ih := powMod_eq m f (a*a % m) (e/2) (by rw [Nat.pow_succ] at h; omega)
    have hs : (a*a % m)^(e/2) % m = a^(2*(e/2)) % m := by
      rw [← Nat.pow_mod, Nat.pow_mul, Nat.pow_two]
    unfold powMod
    rw [ih, hs]
    cases hb : Nat.beq (e % 2) 1
    · have : e % 2 ≠ 1 := by intro hh; rw [hh] at hb; exact absurd hb (by decide)
      have he : 2*(e/2) = e := by omega
      simp [he]
    · have h1 : e % 2 = 1 := Nat.eq_of_beq_eq_true hb
      have he : e = 2*(e/2) + 1 := by omega
      simp only [Bool.cond_true]
      rw [Nat.mul_mod_mod]
      conv => rhs; rw [he, Nat.pow_succ, Nat.mul_comm]

/-- Prime, said the way the claim needs it. -/
def Pr (q : Nat) : Prop := 1 < q ∧ ∀ a, 0 < a → a < q → Nat.gcd a q = 1

def smallB (q : Nat) : Nat → Bool
  | 0 => true
  | k+1 => (Nat.beq k 0 || Nat.beq (Nat.gcd k q) 1) && smallB q k

theorem smallB_ok (q : Nat) : ∀ k, smallB q k = true → ∀ a, 0 < a → a < k → Nat.gcd a q = 1
  | 0, _, a, _, h => by omega
  | k+1, hb, a, h0, h => by
    simp only [smallB, Bool.and_eq_true, Bool.or_eq_true] at hb
    by_cases e : a = k
    · subst e
      rcases hb.1 with z | z
      · have := Nat.eq_of_beq_eq_true z; omega
      · exact Nat.eq_of_beq_eq_true z
    · exact smallB_ok q k hb.2 a h0 (by omega)

theorem small {q : Nat} (h : 1 < q) (hb : smallB q q = true) : Pr q := ⟨h, smallB_ok q q hb⟩

theorem Pr.coprime_or_dvd {q : Nat} (h : Pr q) (m : Nat) : Nat.gcd q m = 1 ∨ q ∣ m := by
  by_cases z : m % q = 0
  · exact .inr (Nat.dvd_of_mod_eq_zero z)
  · left
    have := h.2 (m % q) (Nat.pos_of_ne_zero z) (Nat.mod_lt _ (by have := h.1; omega))
    rw [Nat.gcd_rec]; exact this

def prod : List Nat → Nat
  | [] => 1
  | q :: t => q * prod t

theorem factor : ∀ (fs : List Nat) (m : Nat), (∀ q ∈ fs, Pr q) → m ∣ prod fs → m ≠ 1 → ∃ q ∈ fs, q ∣ m
  | [], m, _, hd, h1 => absurd (Nat.dvd_one.mp hd) h1
  | q :: t, m, hp, hd, h1 => by
    rcases (hp q (by simp)).coprime_or_dvd m with hc | hq
    · have hc' : Nat.Coprime m q := by rw [Nat.Coprime, Nat.gcd_comm]; exact hc
      have : m ∣ prod t := hc'.dvd_of_dvd_mul_left hd
      obtain ⟨r, hr, hd⟩ := factor t m (fun r hr => hp r (by simp [hr])) this h1
      exact ⟨r, by simp [hr], hd⟩
    · exact ⟨q, by simp, hq⟩

/-- An injective map from {0..N-1} to itself hits everything. -/
theorem pigeon : ∀ (N : Nat) (f : Nat → Nat), (∀ i, i < N → f i < N) →
    (∀ i j, i < N → j < N → f i = f j → i = j) → ∀ y, y < N → ∃ i, i < N ∧ f i = y
  | 0, _, _, _, y, h => by omega
  | N+1, f, hf, hi, y, hy => by
    -- move the value N to the last place
    by_cases hN : ∃ k, k < N+1 ∧ f k = N
    · obtain ⟨k, hk, hfk⟩ := hN
      by_cases hyN : y = N
      · exact ⟨k, hk, by omega⟩
      let g := fun i => if i = k then f N else f i
      have hg : ∀ i, i < N → g i < N := by
        intro i h
        dsimp only [g]; split
        · next e =>
          have := hf N (by omega)
          have : f N ≠ N := fun h' => by have := hi N k (by omega) hk (by omega); omega
          omega
        · next e =>
          have := hf i (by omega)
          have : f i ≠ N := fun h' => e (hi i k (by omega) hk (by omega))
          omega
      have hgi : ∀ i j, i < N → j < N → g i = g j → i = j := by
        intro i j h1 h2 h
        dsimp only [g] at h
        split at h <;> split at h
        · omega
        · have := hi N j (by omega) (by omega) h; omega
        · have := hi i N (by omega) (by omega) h; omega
        · exact hi i j (by omega) (by omega) h
      obtain ⟨i, h1, h2⟩ := pigeon N g hg hgi y (by omega)
      dsimp only [g] at h2
      split at h2
      · exact ⟨N, by omega, h2⟩
      · exact ⟨i, by omega, h2⟩
    · -- N is not hit: then f maps N+1 values into N, impossible
      exfalso
      have hlt : ∀ i, i < N+1 → f i < N := fun i h => by
        have := hf i h
        have : f i ≠ N := fun e => hN ⟨i, h, e⟩
        omega
      obtain ⟨i, h1, h2⟩ := pigeon N f (fun i h => hlt i (by omega))
        (fun i j a b => hi i j (by omega) (by omega)) (f N) (hlt N (by omega))
      have := hi i N (by omega) (by omega) h2; omega

theorem mul_one_mod {p a b : Nat} (h : a % p = 1) : a * b % p = b % p := by
  rw [Nat.mul_mod, h, Nat.one_mul, Nat.mod_mod]

theorem pow_gcd {p g : Nat} (hp : 1 < p) (a b : Nat) :
    g^a % p = 1 → g^b % p = 1 → g^(Nat.gcd a b) % p = 1 := by
  induction a, b using Nat.gcd.induction with
  | H0 b => intro _ h; simpa using h
  | H1 a b ha ih =>
    intro h1 h2
    rw [Nat.gcd_rec]
    apply ih _ h1
    have e : g^b = (g^a)^(b/a) * g^(b%a) := by
      rw [← Nat.pow_mul, ← Nat.pow_add, Nat.div_add_mod]
    have h3 : (g^a)^(b/a) % p = 1 := by
      rw [Nat.pow_mod, h1, Nat.one_pow, Nat.mod_eq_of_lt hp]
    rw [e, mul_one_mod h3] at h2; exact h2

theorem gcd_of_mul {p a b : Nat} (h : a * b % p = 1) : Nat.gcd a p = 1 := by
  have h1 : Nat.gcd a p ∣ a * b % p :=
    (Nat.dvd_mod_iff (Nat.gcd_dvd_right a p)).mpr (Nat.dvd_mul_right_of_dvd (Nat.gcd_dvd_left a p) b)
  rw [h] at h1; exact Nat.dvd_one.mp h1

/-- Lucas: a primitive root gives primality in the form `Pr` and Fermat's little theorem. -/
theorem lucas (p g : Nat) (fs : List Nat) (hp : 1 < p) (hg : g^(p-1) % p = 1)
    (hf : p - 1 = prod fs) (hq : ∀ q ∈ fs, Pr q) (hn : ∀ q ∈ fs, g^((p-1)/q) % p ≠ 1) :
    Pr p ∧ ∀ a, a % p ≠ 0 → a^(p-1) % p = 1 := by
  have ord : ∀ d, 0 < d → d < p-1 → g^d % p ≠ 1 := by
    intro d h0 h1 hd
    have he := pow_gcd hp d (p-1) hd hg
    obtain ⟨m, hm⟩ := Nat.gcd_dvd_right d (p-1)
    have hle := Nat.gcd_le_left (p-1) h0
    generalize Nat.gcd d (p-1) = e at he hm hle
    have hm1 : m ≠ 1 := by intro h; subst h; omega
    obtain ⟨q, hqm, r, hr⟩ := factor fs m hq ⟨e, by rw [← hf, hm, Nat.mul_comm]⟩ hm1
    have q0 := (hq q hqm).1
    apply hn q hqm
    have : (p-1)/q = e*r := by
      rw [hm, hr, show e*(q*r) = q*(e*r) by rw [Nat.mul_left_comm], Nat.mul_div_cancel_left _ (by omega)]
    rw [this, Nat.pow_mul, Nat.pow_mod, he, Nat.one_pow, Nat.mod_eq_of_lt hp]
  have unit : ∀ i, i ≤ p-1 → g^i * g^(p-1-i) % p = 1 := by
    intro i h; rw [← Nat.pow_add, Nat.add_sub_cancel' h]; exact hg
  have nz : ∀ i, i < p-1 → g^i % p ≠ 0 := by
    intro i h hz
    have := unit i (by omega)
    rw [Nat.mul_mod, hz, Nat.zero_mul, Nat.zero_mod] at this; omega
  have inj : ∀ i j, i < j → j < p-1 → g^i % p ≠ g^j % p := by
    intro i j h1 h2 h
    apply ord (j-i) (by omega) (by omega)
    have a := unit i (by omega)
    have b : g^j * g^(p-1-i) % p = 1 := by rw [Nat.mul_mod, ← h, ← Nat.mul_mod]; exact a
    have c : g^j * g^(p-1-i) = g^(p-1) * g^(j-i) := by
      rw [← Nat.pow_add, ← Nat.pow_add]; congr 1; omega
    rw [c, mul_one_mod hg] at b; exact b
  have hit : ∀ a, 0 < a → a < p → ∃ i, i < p-1 ∧ g^i % p = a := by
    intro a h0 h1
    have lt : ∀ i, g^i % p < p := fun i => Nat.mod_lt _ (by omega)
    obtain ⟨i, hi, he⟩ := pigeon (p-1) (fun i => g^i % p - 1)
      (fun i h => by have := nz i h; have := lt i; show g^i % p - 1 < p - 1; omega)
      (fun i j h1 h2 h => by
        have a1 := nz i h1; have a2 := nz j h2
        have h' : g^i % p = g^j % p := by change g^i % p - 1 = g^j % p - 1 at h; omega
        rcases Nat.lt_trichotomy i j with c | c | c
        · exact absurd h' (inj i j c h2)
        · exact c
        · exact absurd h'.symm (inj j i c h1)) (a-1) (by omega)
    have := nz i hi
    exact ⟨i, hi, by change g^i % p - 1 = a - 1 at he; omega⟩
  refine ⟨⟨hp, fun a h0 h1 => ?_⟩, fun a ha => ?_⟩
  · obtain ⟨i, hi, he⟩ := hit a h0 h1
    have := unit i (by omega)
    apply gcd_of_mul (b := g^(p-1-i))
    rw [← he, Nat.mod_mul_mod]; exact this
  · obtain ⟨i, hi, he⟩ := hit (a % p) (Nat.pos_of_ne_zero ha) (Nat.mod_lt _ (by omega))
    rw [Nat.pow_mod, ← he, ← Nat.pow_mod, ← Nat.pow_mul, Nat.mul_comm, Nat.pow_mul,
      Nat.pow_mod, hg, Nat.one_pow, Nat.mod_eq_of_lt hp]

/-- The kernel check of one certificate row. -/
def rowB (p g : Nat) (fs : List Nat) : Bool :=
  Nat.blt 1 p && Nat.blt (p-1) (2^256) && Nat.beq (powMod p 256 g (p-1)) 1 && Nat.beq (p-1) (prod fs) &&
  fs.all fun q => !Nat.beq (powMod p 256 g ((p-1)/q)) 1

theorem row (p g : Nat) (fs : List Nat) (hq : ∀ q ∈ fs, Pr q) (hb : rowB p g fs = true) :
    Pr p ∧ ∀ a, a % p ≠ 0 → a^(p-1) % p = 1 := by
  simp only [rowB, Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true'] at hb
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := hb
  have h2 : p-1 < 2^256 := by simpa [Nat.blt_eq] using h2
  refine lucas p g fs (by simpa [Nat.blt_eq] using h1) ?_ (Nat.eq_of_beq_eq_true h4) hq ?_
  · rw [← powMod_eq p 256 g _ h2]; exact Nat.eq_of_beq_eq_true h3
  · intro q hq' h
    have := h5 q hq'
    rw [powMod_eq p 256 g _ (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) h2), h] at this
    exact absurd this (by decide)

end CertiFFI.Programs.Signer.Function.CTKernel.ECDSA.Facts.Num
end
