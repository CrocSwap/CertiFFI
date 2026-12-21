/- SPDX-License-Identifier: Apache-2.0 -/
module

/-!
# Generic Weierstrass (a = 0) Complete Jacobian & Windowed Scalar-Mult Soundness

Pure Layer-B algebraic soundness for `ct_ec.c`:
1. `ecmult4_sound`: 64×4-bit MSB→LSB fixed-window scalar multiplication (`ct_ecmult_gen`)
   over any additive monoid `(G, +, 0)` computes `(k % 2^(4*w)) • P`.
2. `ecmult1_sound`: 256-bit MSB→LSB double-and-add scalar multiplication (`ct_ecmult`)
   over any additive monoid `(G, +, 0)` computes `(k % 2^b) • P`.
3. `jacToAff_eq_toAff`, `jacDouble_sound`, `jacAddGe_sound`, `jacAdd_sound`:
   complete branch-free Jacobian formulas (`ct_gej_to_affine`, `ct_gej_double`,
   `ct_gej_add_ge`, `ct_gej_add`) over any field of characteristic ≠ 2.

Zero external imports (Lean 4 core only); standard axioms only.
-/

@[expose] public section
namespace CertiFFI.Math.WeierstrassJac

set_option autoImplicit false

/-! ## Part 1: Generic Scalar Multiplication Soundness (`ct_ecmult_gen`, `ct_ecmult`) -/

/-- Additive monoid laws needed for scalar multiplication soundness. -/
structure AddMonoidLaw (G : Type) where
  zero : G
  add : G → G → G
  add_zero : ∀ a, add a zero = a
  zero_add : ∀ a, add zero a = a
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)

/-- Repeated addition `n • P` in an additive monoid. -/
def smul {G : Type} (M : AddMonoidLaw G) : Nat → G → G
  | 0, _ => M.zero
  | n + 1, p => M.add (smul M n p) p

theorem smul_zero {G : Type} (M : AddMonoidLaw G) (p : G) :
    smul M 0 p = M.zero := rfl

theorem smul_succ {G : Type} (M : AddMonoidLaw G) (n : Nat) (p : G) :
    smul M (n + 1) p = M.add (smul M n p) p := rfl

theorem smul_add {G : Type} (M : AddMonoidLaw G) (m n : Nat) (p : G) :
    smul M (m + n) p = M.add (smul M m p) (smul M n p) := by
  induction n with
  | zero => simp [smul, M.add_zero]
  | succ k ih =>
    rw [Nat.add_succ, smul_succ, smul_succ, ih, M.add_assoc]

theorem smul_two_mul {G : Type} (M : AddMonoidLaw G) (n : Nat) (p : G) :
    smul M (2 * n) p = M.add (smul M n p) (smul M n p) := by
  rw [Nat.two_mul, smul_add]

/-- Doubling `dbl a = a + a`. -/
def dbl {G : Type} (M : AddMonoidLaw G) (a : G) : G := M.add a a

/-- Four consecutive doublings (`16 • a`), matching `ct_ecmult_gen`. -/
def dbl4 {G : Type} (M : AddMonoidLaw G) (a : G) : G :=
  dbl M (dbl M (dbl M (dbl M a)))

theorem dbl4_smul {G : Type} (M : AddMonoidLaw G) (n : Nat) (p : G) :
    dbl4 M (smul M n p) = smul M (16 * n) p := by
  unfold dbl4 dbl
  rw [← smul_two_mul, ← smul_two_mul, ← smul_two_mul, ← smul_two_mul]
  congr 1; omega

private theorem mod_mul_split (k base m : Nat) (hb : 0 < base) (hm : 0 < m) :
    k % (base * m) = base * ((k / base) % m) + k % base := by
  have h1 := Nat.div_add_mod k base
  have h2 := Nat.div_add_mod (k / base) m
  have hlt : base * ((k / base) % m) + k % base < base * m := by
    have hm1 : (k / base) % m < m := Nat.mod_lt _ hm
    have hm2 : k % base < base := Nat.mod_lt _ hb
    have hmul : base * ((k / base) % m) + base ≤ base * m := by
      rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left base hm1
    omega
  have hq : k = (base * m) * ((k / base) / m) + (base * ((k / base) % m) + k % base) := by
    calc k = base * (k / base) + k % base := h1.symm
      _ = base * (m * ((k / base) / m) + (k / base) % m) + k % base := by rw [h2]
      _ = (base * m) * ((k / base) / m) + (base * ((k / base) % m) + k % base) := by
          rw [Nat.mul_add, ← Nat.mul_assoc, Nat.add_assoc]
  calc k % (base * m)
      = ((base * m) * ((k / base) / m) + (base * ((k / base) % m) + k % base)) % (base * m) :=
        congrArg (· % (base * m)) hq
    _ = (base * ((k / base) % m) + k % base) % (base * m) := Nat.mul_add_mod _ _ _
    _ = base * ((k / base) % m) + k % base := Nat.mod_eq_of_lt hlt

/-- Fixed `w`-window 4-bit MSB→LSB scalar multiplication (`w = 64` for 256-bit `ct_ecmult_gen`). -/
def ecmult4 {G : Type} (M : AddMonoidLaw G) (tbl : Nat → G) (k : Nat) : Nat → G
  | 0 => M.zero
  | w + 1 =>
    let acc := ecmult4 M tbl (k / 16) w
    M.add (dbl4 M acc) (tbl (k % 16))

theorem ecmult4_sound {G : Type} (M : AddMonoidLaw G) (p : G) (tbl : Nat → G)
    (htbl : ∀ i, i < 16 → tbl i = smul M i p) (k w : Nat) :
    ecmult4 M tbl k w = smul M (k % (16 ^ w)) p := by
  induction w generalizing k with
  | zero =>
    simp [ecmult4, Nat.mod_one, smul]
  | succ w ih =>
    simp only [ecmult4]
    rw [ih (k / 16), dbl4_smul, htbl (k % 16) (Nat.mod_lt k (by omega)), ← smul_add]
    congr 1
    rw [Nat.pow_succ, Nat.mul_comm (16 ^ w) 16,
        mod_mul_split k 16 (16 ^ w) (by omega) (Nat.pow_pos (by omega))]

/-- Fixed `b`-bit MSB→LSB double-and-add (`b = 256` for `ct_ecmult`). -/
def ecmult1 {G : Type} (M : AddMonoidLaw G) (p : G) (k : Nat) : Nat → G
  | 0 => M.zero
  | b + 1 =>
    let acc := dbl M (ecmult1 M p (k / 2) b)
    if k % 2 = 1 then M.add acc p else acc

theorem ecmult1_sound {G : Type} (M : AddMonoidLaw G) (p : G) (k b : Nat) :
    ecmult1 M p k b = smul M (k % (2 ^ b)) p := by
  induction b generalizing k with
  | zero =>
    simp [ecmult1, Nat.mod_one, smul]
  | succ b ih =>
    simp only [ecmult1]
    rw [ih (k / 2)]
    unfold dbl
    rw [← smul_two_mul, Nat.pow_succ, Nat.mul_comm (2 ^ b) 2,
        mod_mul_split k 2 (2 ^ b) (by omega) (Nat.pow_pos (by omega))]
    by_cases hb : k % 2 = 1
    · simp only [hb, ↓reduceIte, ← smul_succ]
    · have hb0 : k % 2 = 0 := by omega
      rw [hb0]; simp

/-! ## Part 2: Complete Jacobian Formulas over Any Field of Characteristic ≠ 2 -/

/-- Minimal field axioms (characteristic ≠ 2; `inv 0 = 0` matching Fermat `0^(p-2) = 0`). -/
class FieldLaw (F : Type) where
  zero : F
  one : F
  add : F → F → F
  neg : F → F
  mul : F → F → F
  inv : F → F
  decEq : DecidableEq F
  add_comm : ∀ a b, add a b = add b a
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  zero_add : ∀ a, add zero a = a
  add_neg_cancel : ∀ a, add a (neg a) = zero
  mul_comm : ∀ a b, mul a b = mul b a
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a, mul one a = a
  left_distrib : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)
  mul_inv_cancel : ∀ a, a ≠ zero → mul a (inv a) = one
  inv_zero : inv zero = zero
  one_ne_zero : one ≠ zero
  two_ne_zero : add one one ≠ zero

section Field

variable {F : Type} [FL : FieldLaw F]

local instance : DecidableEq F := FL.decEq

def fsub (a b : F) : F := FL.add a (FL.neg b)
def fsqr (a : F) : F := FL.mul a a
def f2 (a : F) : F := FL.add a a
def f3 (a : F) : F := FL.add (f2 a) a
def f4 (a : F) : F := f2 (f2 a)
def f8 (a : F) : F := f2 (f4 a)

local notation "𝟎" => FL.zero
local notation "𝟏" => FL.one
local infixl:65 " ⊞ " => FL.add
local infixl:65 " ⊟ " => fsub
local infixl:70 " ⊠ " => FL.mul
local prefix:75 "⊖" => FL.neg

theorem add_zero_f (a : F) : a ⊞ 𝟎 = a := by rw [FL.add_comm, FL.zero_add]
theorem mul_one_f (a : F) : a ⊠ 𝟏 = a := by rw [FL.mul_comm, FL.one_mul]
theorem right_distrib_f (a b c : F) : (a ⊞ b) ⊠ c = (a ⊠ c) ⊞ (b ⊠ c) := by
  rw [FL.mul_comm, FL.left_distrib, FL.mul_comm c a, FL.mul_comm c b]
theorem neg_add_cancel_f (a : F) : (⊖a) ⊞ a = 𝟎 := by rw [FL.add_comm, FL.add_neg_cancel]
theorem add_left_cancel_f {a b c : F} (h : a ⊞ b = a ⊞ c) : b = c := by
  have h1 := congrArg (fun t => (⊖a) ⊞ t) h
  simpa only [← FL.add_assoc, neg_add_cancel_f, FL.zero_add] using h1
theorem mul_zero_f (a : F) : a ⊠ 𝟎 = 𝟎 := by
  have h : (a ⊠ 𝟎) ⊞ (a ⊠ 𝟎) = (a ⊠ 𝟎) ⊞ 𝟎 := by
    rw [← FL.left_distrib, FL.zero_add, add_zero_f]
  exact add_left_cancel_f h
theorem zero_mul_f (a : F) : 𝟎 ⊠ a = 𝟎 := by rw [FL.mul_comm, mul_zero_f]
theorem inv_mul_cancel_f {a : F} (h : a ≠ 𝟎) : FL.inv a ⊠ a = 𝟏 := by
  rw [FL.mul_comm]; exact FL.mul_inv_cancel a h
theorem mul_ne_zero_f {a b : F} (ha : a ≠ 𝟎) (hb : b ≠ 𝟎) : a ⊠ b ≠ 𝟎 := by
  intro h
  have h1 : FL.inv a ⊠ (a ⊠ b) = FL.inv a ⊠ 𝟎 := congrArg (fun t => FL.inv a ⊠ t) h
  rw [← FL.mul_assoc, inv_mul_cancel_f ha, FL.one_mul, mul_zero_f] at h1
  exact hb h1
theorem inv_eq_of_mul {a b : F} (h : a ⊠ b = 𝟏) : FL.inv a = b := by
  have ha : a ≠ 𝟎 := by
    intro h0; rw [h0, zero_mul_f] at h; exact FL.one_ne_zero h.symm
  calc FL.inv a = FL.inv a ⊠ 𝟏 := (mul_one_f _).symm
    _ = FL.inv a ⊠ (a ⊠ b) := by rw [h]
    _ = (FL.inv a ⊠ a) ⊠ b := by rw [FL.mul_assoc]
    _ = 𝟏 ⊠ b := by rw [inv_mul_cancel_f ha]
    _ = b := FL.one_mul b
theorem inv_mul_f {a b : F} (ha : a ≠ 𝟎) (hb : b ≠ 𝟎) :
    FL.inv (a ⊠ b) = FL.inv a ⊠ FL.inv b := by
  apply inv_eq_of_mul
  calc (a ⊠ b) ⊠ (FL.inv a ⊠ FL.inv b)
      = (a ⊠ FL.inv a) ⊠ (b ⊠ FL.inv b) := by
          rw [FL.mul_assoc, ← FL.mul_assoc b, FL.mul_comm b (FL.inv a), FL.mul_assoc (FL.inv a),
              ← FL.mul_assoc a]
    _ = 𝟏 ⊠ 𝟏 := by rw [FL.mul_inv_cancel a ha, FL.mul_inv_cancel b hb]
    _ = 𝟏 := FL.one_mul 𝟏
theorem neg_eq_of_add {a b : F} (h : a ⊞ b = 𝟎) : ⊖a = b := by
  apply add_left_cancel_f (a := a)
  rw [FL.add_neg_cancel, h]
theorem mul_neg_f (a b : F) : a ⊠ (⊖b) = ⊖(a ⊠ b) := by
  symm; apply neg_eq_of_add
  rw [← FL.left_distrib, FL.add_neg_cancel, mul_zero_f]
theorem neg_mul_f (a b : F) : (⊖a) ⊠ b = ⊖(a ⊠ b) := by
  rw [FL.mul_comm, mul_neg_f, FL.mul_comm]
theorem fsub_eq_zero_iff (a b : F) : a ⊟ b = 𝟎 ↔ a = b := by
  constructor
  · intro h
    have h1 := congrArg (fun t => t ⊞ b) h
    simp only [fsub, FL.add_assoc, neg_add_cancel_f, add_zero_f, FL.zero_add] at h1
    exact h1
  · intro h; subst h; exact FL.add_neg_cancel a

/-- Affine point on short Weierstrass curve (`inf` is point at infinity). -/
inductive AffPt (F : Type) where
  | inf : AffPt F
  | pt (x y : F) : AffPt F

/-- Jacobian point `(X : Y : Z)`; `Z = 0` represents infinity (matching `gej_t` in `ct_kernel.h`). -/
structure JacPt (F : Type) where
  x : F
  y : F
  z : F

/-- Abstraction map from Jacobian `(X, Y, Z)` to affine `(X/Z², Y/Z³)` (or `inf` when `Z = 0`). -/
def JacPt.toAff (a : JacPt F) : AffPt F :=
  if a.z = 𝟎 then .inf
  else
    let zi := FL.inv a.z
    let z2 := fsqr zi
    let z3 := z2 ⊠ zi
    .pt (a.x ⊠ z2) (a.y ⊠ z3)

/-- Exact mirror of `ct_gej_to_affine` in `ct_ec.c`. -/
def jacToAff (a : JacPt F) : AffPt F :=
  if a.z = 𝟎 then .inf
  else
    let zinv := FL.inv a.z
    let z2 := fsqr zinv
    let z3 := z2 ⊠ zinv
    .pt (a.x ⊠ z2) (a.y ⊠ z3)

theorem jacToAff_eq_toAff (a : JacPt F) : jacToAff a = a.toAff := rfl

/-- Exact mirror of `ct_gej_double` in `ct_ec.c` (for `y² = x³ + b`, `a = 0`). -/
def jacDouble (a : JacPt F) : JacPt F :=
  let z3 := f2 (a.y ⊠ a.z)
  let t1 := fsqr a.y
  let s  := f4 (a.x ⊠ t1)
  let m  := f3 (fsqr a.x)
  let x3 := (fsqr m ⊟ s) ⊟ s
  let y3 := (m ⊠ (s ⊟ x3)) ⊟ f8 (fsqr t1)
  ⟨x3, y3, z3⟩

/-- Affine doubling on `y² = x³ + b` (`a = 0`). -/
def affDouble : AffPt F → AffPt F
  | .inf => .inf
  | .pt x y =>
    if y = 𝟎 then .inf
    else
      let lam := f3 (fsqr x) ⊠ FL.inv (f2 y)
      let x3 := (fsqr lam ⊟ x) ⊟ x
      let y3 := (lam ⊠ (x ⊟ x3)) ⊟ y
      .pt x3 y3

/-- Affine addition on `y² = x³ + b` (`a = 0`). -/
def affAdd : AffPt F → AffPt F → AffPt F
  | .inf, q => q
  | p, .inf => p
  | .pt x1 y1, .pt x2 y2 =>
    if x1 = x2 then
      if y1 = y2 then affDouble (.pt x1 y1) else .inf
    else
      let lam := (y2 ⊟ y1) ⊠ FL.inv (x2 ⊟ x1)
      let x3 := (fsqr lam ⊟ x1) ⊟ x2
      let y3 := (lam ⊠ (x1 ⊟ x3)) ⊟ y1
      .pt x3 y3

/-- `jacDouble` preserves infinity (`Z = 0 => Z3 = 0`) and maps 2-torsion (`Y = 0`) to infinity. -/
theorem jacDouble_inf_of_z_zero (a : JacPt F) (hz : a.z = 𝟎) :
    (jacDouble a).toAff = .inf := by
  unfold jacDouble JacPt.toAff f2
  simp [hz, mul_zero_f, FL.zero_add]

theorem jacDouble_inf_of_y_zero (a : JacPt F) (hy : a.y = 𝟎) :
    (jacDouble a).toAff = .inf := by
  unfold jacDouble JacPt.toAff f2
  simp [hy, zero_mul_f, FL.zero_add]

/-- Exact mirror of `ct_gej_add_ge` in `ct_ec.c` (complete branch-free mixed addition). -/
def jacAddGe (a : JacPt F) (b : AffPt F) : JacPt F :=
  match b with
  | .inf => a
  | .pt bx by_ =>
    if a.z = 𝟎 then ⟨bx, by_, 𝟏⟩
    else
      let z1z1 := fsqr a.z
      let u2 := bx ⊠ z1z1
      let s2 := (by_ ⊠ a.z) ⊠ z1z1
      let h := u2 ⊟ a.x
      let rr := s2 ⊟ a.y
      if h = 𝟎 then
        if rr = 𝟎 then jacDouble a
        else ⟨𝟎, 𝟎, 𝟎⟩
      else
        let hh := fsqr h
        let hhh := h ⊠ hh
        let v := a.x ⊠ hh
        let x3 := ((fsqr rr ⊟ hhh) ⊟ v) ⊟ v
        let y3 := (rr ⊠ (v ⊟ x3)) ⊟ (a.y ⊠ hhh)
        let z3 := a.z ⊠ h
        ⟨x3, y3, z3⟩

/-- `jacAddGe` infinity cases match `affAdd` immediately. -/
theorem jacAddGe_inf_right (a : JacPt F) :
    (jacAddGe a .inf).toAff = affAdd a.toAff .inf := by
  cases ha : a.toAff <;> simp [jacAddGe, affAdd, ha]

theorem jacAddGe_inf_left (a : JacPt F) (b : AffPt F) (hz : a.z = 𝟎) :
    (jacAddGe a b).toAff = affAdd a.toAff b := by
  cases b with
  | inf => simp [jacAddGe, JacPt.toAff, hz, affAdd]
  | pt bx by_ =>
    have h1 : FL.inv 𝟏 = 𝟏 := inv_eq_of_mul (FL.one_mul 𝟏)
    simp [jacAddGe, JacPt.toAff, hz, affAdd, FL.one_ne_zero, h1, fsqr, mul_one_f]

/-! ### Algebraic scaling helpers for `jacDouble_sound`, `jacAddGe_sound`, `jacAdd_sound` -/

theorem fsub_mul_right (a b c : F) : (a ⊟ b) ⊠ c = (a ⊠ c) ⊟ (b ⊠ c) := by
  unfold fsub
  rw [right_distrib_f, neg_mul_f]

theorem mul_fsub_left (a b c : F) : a ⊠ (b ⊟ c) = (a ⊠ b) ⊟ (a ⊠ c) := by
  unfold fsub
  rw [FL.left_distrib, mul_neg_f]

theorem fsqr_mul (a b : F) : fsqr (a ⊠ b) = fsqr a ⊠ fsqr b := by
  unfold fsqr
  rw [FL.mul_assoc, ← FL.mul_assoc b, FL.mul_comm b a, FL.mul_assoc a, ← FL.mul_assoc a]

theorem f2_mul (a b : F) : f2 (a ⊠ b) = f2 a ⊠ b := by
  unfold f2; rw [right_distrib_f]

theorem f2_mul_right (a b : F) : f2 (a ⊠ b) = a ⊠ f2 b := by
  unfold f2; rw [FL.left_distrib]

theorem f3_mul (a b : F) : f3 (a ⊠ b) = f3 a ⊠ b := by
  unfold f3; rw [f2_mul, right_distrib_f]

theorem f4_mul (a b : F) : f4 (a ⊠ b) = f4 a ⊠ b := by
  unfold f4; rw [f2_mul, f2_mul]

theorem f8_mul (a b : F) : f8 (a ⊠ b) = f8 a ⊠ b := by
  unfold f8; rw [f4_mul, f2_mul]

theorem f2_eq_two_mul (a : F) : f2 a = (𝟏 ⊞ 𝟏) ⊠ a := by
  unfold f2; rw [right_distrib_f, FL.one_mul]

theorem f2_ne_zero {a : F} (ha : a ≠ 𝟎) : f2 a ≠ 𝟎 := by
  rw [f2_eq_two_mul]; exact mul_ne_zero_f FL.two_ne_zero ha

theorem f4_eq_f2_sqr_mul (a : F) : f4 a = fsqr (𝟏 ⊞ 𝟏) ⊠ a := by
  unfold f4 fsqr
  rw [f2_eq_two_mul, f2_eq_two_mul, ← FL.mul_assoc]

theorem f8_eq_f2_cube_mul (a : F) : f8 a = (fsqr (𝟏 ⊞ 𝟏) ⊠ (𝟏 ⊞ 𝟏)) ⊠ a := by
  unfold f8
  rw [f2_eq_two_mul, f4_eq_f2_sqr_mul, ← FL.mul_assoc, FL.mul_comm (𝟏 ⊞ 𝟏) (fsqr (𝟏 ⊞ 𝟏))]

theorem inv_f2 {a : F} (ha : a ≠ 𝟎) : FL.inv (f2 a) = FL.inv (𝟏 ⊞ 𝟏) ⊠ FL.inv a := by
  rw [f2_eq_two_mul]; exact inv_mul_f FL.two_ne_zero ha

theorem fsqr_inv_cancel {a : F} (ha : a ≠ 𝟎) : fsqr a ⊠ fsqr (FL.inv a) = 𝟏 := by
  rw [← fsqr_mul, FL.mul_inv_cancel a ha]; exact FL.one_mul 𝟏

theorem fcube_inv_cancel {a : F} (ha : a ≠ 𝟎) :
    (fsqr a ⊠ a) ⊠ (fsqr (FL.inv a) ⊠ FL.inv a) = 𝟏 := by
  calc (fsqr a ⊠ a) ⊠ (fsqr (FL.inv a) ⊠ FL.inv a)
      = (fsqr a ⊠ fsqr (FL.inv a)) ⊠ (a ⊠ FL.inv a) := by
          rw [FL.mul_assoc, ← FL.mul_assoc a, FL.mul_comm a (fsqr (FL.inv a)),
              FL.mul_assoc (fsqr (FL.inv a)), ← FL.mul_assoc (fsqr a)]
    _ = 𝟏 ⊠ 𝟏 := by rw [fsqr_inv_cancel ha, FL.mul_inv_cancel a ha]
    _ = 𝟏 := FL.one_mul 𝟏

/-- Complete soundness of `ct_gej_double`: `(jacDouble a).toAff = affDouble a.toAff`. -/
theorem jacDouble_sound (a : JacPt F) : (jacDouble a).toAff = affDouble a.toAff := by
  by_cases hz : a.z = 𝟎
  · rw [jacDouble_inf_of_z_zero a hz]; simp [JacPt.toAff, hz, affDouble]
  · by_cases hy : a.y = 𝟎
    · rw [jacDouble_inf_of_y_zero a hy]
      simp [JacPt.toAff, hz, hy, zero_mul_f, affDouble]
    · have hzi : FL.inv a.z ≠ 𝟎 := by
        intro h0
        have h1 := FL.mul_inv_cancel a.z hz
        rw [h0, mul_zero_f] at h1
        exact FL.one_ne_zero h1.symm
      have hyz : a.y ⊠ a.z ≠ 𝟎 := mul_ne_zero_f hy hz
      have hz3 : f2 (a.y ⊠ a.z) ≠ 𝟎 := f2_ne_zero hyz
      have haff_y : a.y ⊠ (fsqr (FL.inv a.z) ⊠ FL.inv a.z) ≠ 𝟎 :=
        mul_ne_zero_f hy (mul_ne_zero_f (mul_ne_zero_f hzi hzi) hzi)
      unfold jacDouble JacPt.toAff affDouble
      simp only [hz, hz3, haff_y, ↓reduceIte]
      let zi := FL.inv a.z
      let z2 := fsqr zi
      let z3 := z2 ⊠ zi
      let x := a.x ⊠ z2
      let y := a.y ⊠ z3
      let t1 := fsqr a.y
      let s := f4 (a.x ⊠ t1)
      let m := f3 (fsqr a.x)
      let x3j := (fsqr m ⊟ s) ⊟ s
      let y3j := (m ⊠ (s ⊟ x3j)) ⊟ f8 (fsqr t1)
      let z3j := f2 (a.y ⊠ a.z)
      let z3i := FL.inv z3j
      -- Relate Jacobian lambda `m * z3i` to affine `lam = f3 (fsqr x) * inv (f2 y)`
      have hlam : m ⊠ z3i = f3 (fsqr x) ⊠ FL.inv (f2 y) := by
        have h2y : f2 y ≠ 𝟎 := f2_ne_zero haff_y
        have hinv_z3 : FL.inv z3 = fsqr a.z ⊠ a.z := by
          apply inv_eq_of_mul
          rw [FL.mul_comm]; exact fcube_inv_cancel hz
        have hinv_2y : FL.inv (f2 y) = z3i ⊠ (fsqr a.z ⊠ a.z ⊠ a.z) := by
          have heq : f2 y = z3j ⊠ (z3 ⊠ zi) := by
            show f2 (a.y ⊠ (z2 ⊠ zi)) = f2 (a.y ⊠ a.z) ⊠ ((z2 ⊠ zi) ⊠ zi)
            rw [← f2_mul]
            congr 1
            calc a.y ⊠ (z2 ⊠ zi)
                = a.y ⊠ ((z2 ⊠ zi) ⊠ 𝟏) := by rw [mul_one_f]
              _ = a.y ⊠ ((z2 ⊠ zi) ⊠ (a.z ⊠ zi)) := by rw [FL.mul_inv_cancel a.z hz]
              _ = a.y ⊠ (a.z ⊠ ((z2 ⊠ zi) ⊠ zi)) := by
                  congr 1
                  rw [← FL.mul_assoc (z2 ⊠ zi), FL.mul_comm (z2 ⊠ zi) a.z, FL.mul_assoc a.z]
              _ = (a.y ⊠ a.z) ⊠ ((z2 ⊠ zi) ⊠ zi) := (FL.mul_assoc _ _ _).symm
          -- direct inverse check via inv_eq_of_mul
          apply inv_eq_of_mul
          have hstep : f2 y ⊠ (z3i ⊠ (fsqr a.z ⊠ a.z ⊠ a.z)) =
              (z3j ⊠ z3i) ⊠ ((z3 ⊠ zi) ⊠ (fsqr a.z ⊠ a.z ⊠ a.z)) := by
            rw [heq]
            rw [FL.mul_assoc, ← FL.mul_assoc (z3 ⊠ zi), FL.mul_comm (z3 ⊠ zi) z3i,
                FL.mul_assoc z3i, ← FL.mul_assoc z3j]
          rw [hstep, FL.mul_inv_cancel z3j hz3, FL.one_mul]
          have h4 : (z3 ⊠ zi) ⊠ (fsqr a.z ⊠ a.z ⊠ a.z) = 𝟏 := by
            calc ((z2 ⊠ zi) ⊠ zi) ⊠ ((fsqr a.z ⊠ a.z) ⊠ a.z)
                = ((z2 ⊠ zi) ⊠ (fsqr a.z ⊠ a.z)) ⊠ (zi ⊠ a.z) := by
                    rw [FL.mul_assoc, ← FL.mul_assoc zi, FL.mul_comm zi (fsqr a.z ⊠ a.z),
                        FL.mul_assoc (fsqr a.z ⊠ a.z), ← FL.mul_assoc (z2 ⊠ zi)]
              _ = 𝟏 ⊠ 𝟏 := by
                    rw [FL.mul_comm (z2 ⊠ zi), fcube_inv_cancel hz, inv_mul_cancel_f hz]
              _ = 𝟏 := FL.one_mul 𝟏
          exact h4
        rw [hinv_2y, fsqr_mul, f3_mul]
        calc m ⊠ z3i
            = (m ⊠ z3i) ⊠ 𝟏 := (mul_one_f _).symm
          _ = (m ⊠ z3i) ⊠ ((fsqr z2) ⊠ (fsqr a.z ⊠ a.z ⊠ a.z)) := by
              have h4 : fsqr z2 ⊠ (fsqr a.z ⊠ a.z ⊠ a.z) = 𝟏 := by
                have hzz : fsqr z2 = (z2 ⊠ zi) ⊠ zi := by
                  show z2 ⊠ (zi ⊠ zi) = (z2 ⊠ zi) ⊠ zi
                  rw [FL.mul_assoc]
                rw [hzz]
                calc ((z2 ⊠ zi) ⊠ zi) ⊠ ((fsqr a.z ⊠ a.z) ⊠ a.z)
                    = ((z2 ⊠ zi) ⊠ (fsqr a.z ⊠ a.z)) ⊠ (zi ⊠ a.z) := by
                        rw [FL.mul_assoc, ← FL.mul_assoc zi, FL.mul_comm zi (fsqr a.z ⊠ a.z),
                            FL.mul_assoc (fsqr a.z ⊠ a.z), ← FL.mul_assoc (z2 ⊠ zi)]
                  _ = 𝟏 ⊠ 𝟏 := by
                        rw [FL.mul_comm (z2 ⊠ zi), fcube_inv_cancel hz, inv_mul_cancel_f hz]
                  _ = 𝟏 := FL.one_mul 𝟏
              rw [h4]
          _ = (m ⊠ fsqr z2) ⊠ (z3i ⊠ (fsqr a.z ⊠ a.z ⊠ a.z)) := by
              rw [FL.mul_assoc, ← FL.mul_assoc z3i, FL.mul_comm z3i (fsqr z2),
                  FL.mul_assoc (fsqr z2), ← FL.mul_assoc m]
      -- Relate `s * z3i^2 = x`
      have hs : s ⊠ fsqr z3i = x := by
        have hz3_sq : fsqr z3j = f4 (fsqr a.y ⊠ fsqr a.z) := by
          unfold z3j
          rw [f2_eq_two_mul, fsqr_mul, fsqr_mul, ← f4_eq_f2_sqr_mul]
        calc s ⊠ fsqr z3i
            = (f4 (a.x ⊠ fsqr a.y)) ⊠ fsqr z3i := rfl
          _ = (a.x ⊠ f4 (fsqr a.y)) ⊠ fsqr z3i := by rw [FL.mul_comm a.x, f4_mul, FL.mul_comm (f4 _)]
          _ = (a.x ⊠ z2) ⊠ ((f4 (fsqr a.y) ⊠ fsqr a.z) ⊠ fsqr z3i) := by
              rw [← FL.mul_assoc (a.x ⊠ z2), FL.mul_assoc a.x z2,
                  FL.mul_comm z2 (f4 (fsqr a.y) ⊠ fsqr a.z),
                  FL.mul_assoc (f4 (fsqr a.y)) (fsqr a.z) z2,
                  fsqr_inv_cancel hz, mul_one_f]
          _ = x ⊠ (fsqr z3j ⊠ fsqr z3i) := by
              rw [hz3_sq, f4_mul]
          _ = x ⊠ 𝟏 := by rw [fsqr_inv_cancel hz3]
          _ = x := mul_one_f x
      -- Relate `f8 (fsqr t1) * z3i^3 = y`
      have hy8 : f8 (fsqr t1) ⊠ (fsqr z3i ⊠ z3i) = y := by
        have hz3_cube : fsqr z3j ⊠ z3j = f8 ((fsqr a.y ⊠ a.y) ⊠ (fsqr a.z ⊠ a.z)) := by
          unfold z3j
          rw [f2_eq_two_mul, fsqr_mul, fsqr_mul, FL.mul_assoc, ← FL.mul_assoc (fsqr a.y ⊠ fsqr a.z),
              FL.mul_comm (fsqr a.y ⊠ fsqr a.z) (𝟏 ⊞ 𝟏), FL.mul_assoc (𝟏 ⊞ 𝟏),
              ← FL.mul_assoc (fsqr (𝟏 ⊞ 𝟏)), ← f8_eq_f2_cube_mul]
          congr 1
          rw [FL.mul_assoc, ← FL.mul_assoc (fsqr a.z), FL.mul_comm (fsqr a.z) a.y,
              FL.mul_assoc a.y, ← FL.mul_assoc (fsqr a.y)]
        have ht1_sq : fsqr t1 = a.y ⊠ (fsqr a.y ⊠ a.y) := by
          show (a.y ⊠ a.y) ⊠ (a.y ⊠ a.y) = a.y ⊠ ((a.y ⊠ a.y) ⊠ a.y)
          rw [FL.mul_assoc a.y a.y, ← FL.mul_assoc a.y a.y a.y]
        calc f8 (fsqr t1) ⊠ (fsqr z3i ⊠ z3i)
            = (a.y ⊠ f8 (fsqr a.y ⊠ a.y)) ⊠ (fsqr z3i ⊠ z3i) := by
                rw [ht1_sq, FL.mul_comm a.y, f8_mul, FL.mul_comm (f8 _)]
          _ = (a.y ⊠ z3) ⊠ ((f8 (fsqr a.y ⊠ a.y) ⊠ (fsqr a.z ⊠ a.z)) ⊠ (fsqr z3i ⊠ z3i)) := by
                rw [← FL.mul_assoc (a.y ⊠ z3), FL.mul_assoc a.y z3,
                    FL.mul_comm z3 (f8 (fsqr a.y ⊠ a.y) ⊠ (fsqr a.z ⊠ a.z)),
                    FL.mul_assoc (f8 _) (fsqr a.z ⊠ a.z) z3,
                    fcube_inv_cancel hz, mul_one_f]
          _ = y ⊠ ((fsqr z3j ⊠ z3j) ⊠ (fsqr z3i ⊠ z3i)) := by
                rw [hz3_cube, ← f8_mul, ← f8_mul]
          _ = y ⊠ 𝟏 := by rw [fcube_inv_cancel hz3]
          _ = y := mul_one_f y
      -- Now both x3 and y3 follow in 2 lines each!
      have hx3 : x3j ⊠ fsqr z3i = (fsqr (f3 (fsqr x) ⊠ FL.inv (f2 y)) ⊟ x) ⊟ x := by
        unfold x3j
        rw [fsub_mul_right, fsub_mul_right, ← fsqr_mul, hlam, hs]
      have hy3 : y3j ⊠ (fsqr z3i ⊠ z3i) =
          ((f3 (fsqr x) ⊠ FL.inv (f2 y)) ⊠ (x ⊟ (x3j ⊠ fsqr z3i))) ⊟ y := by
        unfold y3j
        rw [fsub_mul_right, hy8]
        congr 1
        calc (m ⊠ (s ⊟ x3j)) ⊠ (fsqr z3i ⊠ z3i)
            = (m ⊠ z3i) ⊠ ((s ⊟ x3j) ⊠ fsqr z3i) := by
                rw [FL.mul_comm (fsqr z3i) z3i, FL.mul_assoc m,
                    ← FL.mul_assoc (s ⊟ x3j), FL.mul_comm (s ⊟ x3j) z3i,
                    FL.mul_assoc z3i, ← FL.mul_assoc m]
          _ = (f3 (fsqr x) ⊠ FL.inv (f2 y)) ⊠ ((s ⊠ fsqr z3i) ⊟ (x3j ⊠ fsqr z3i)) := by
                rw [hlam, fsub_mul_right]
          _ = (f3 (fsqr x) ⊠ FL.inv (f2 y)) ⊠ (x ⊟ (x3j ⊠ fsqr z3i)) := by rw [hs]
      congr 1
      rw [hy3, hx3]

theorem neg_add_f (a b : F) : ⊖(a ⊞ b) = (⊖a) ⊞ (⊖b) := by
  apply neg_eq_of_add
  calc (a ⊞ b) ⊞ ((⊖a) ⊞ (⊖b))
      = (a ⊞ (⊖a)) ⊞ (b ⊞ (⊖b)) := by
          rw [FL.add_assoc, ← FL.add_assoc b, FL.add_comm b (⊖a), FL.add_assoc (⊖a), ← FL.add_assoc a]
    _ = 𝟎 ⊞ 𝟎 := by rw [FL.add_neg_cancel, FL.add_neg_cancel]
    _ = 𝟎 := FL.zero_add 𝟎

theorem neg_neg_f (a : F) : ⊖(⊖a) = a :=
  neg_eq_of_add (neg_add_cancel_f a)

theorem fsub_shift_x3 (L x1 x2 : F) : ((L ⊟ (x2 ⊟ x1)) ⊟ x1) ⊟ x1 = (L ⊟ x1) ⊟ x2 := by
  unfold fsub
  rw [neg_add_f, neg_neg_f, FL.add_assoc L ((⊖x2) ⊞ x1) (⊖x1),
      FL.add_assoc (⊖x2) x1 (⊖x1), FL.add_neg_cancel x1, add_zero_f,
      FL.add_assoc L (⊖x2) (⊖x1), FL.add_comm (⊖x2) (⊖x1), ← FL.add_assoc L (⊖x1) (⊖x2)]

theorem inv_ne_zero_f {a : F} (ha : a ≠ 𝟎) : FL.inv a ≠ 𝟎 := by
  intro h0
  have h1 := FL.mul_inv_cancel a ha
  rw [h0, mul_zero_f] at h1
  exact FL.one_ne_zero h1.symm

/-- Complete soundness of `ct_gej_add_ge`: `(jacAddGe a b).toAff = affAdd a.toAff b`. -/
theorem jacAddGe_sound (a : JacPt F) (b : AffPt F) :
    (jacAddGe a b).toAff = affAdd a.toAff b := by
  cases b with
  | inf => exact jacAddGe_inf_right a
  | pt bx by_ =>
    by_cases hz : a.z = 𝟎
    · exact jacAddGe_inf_left a (.pt bx by_) hz
    · have hzi : FL.inv a.z ≠ 𝟎 := inv_ne_zero_f hz
      let zi := FL.inv a.z
      let z2 := fsqr zi
      let z3 := z2 ⊠ zi
      let x1 := a.x ⊠ z2
      let y1 := a.y ⊠ z3
      let z1z1 := fsqr a.z
      let u2 := bx ⊠ z1z1
      let s2 := (by_ ⊠ a.z) ⊠ z1z1
      let h := u2 ⊟ a.x
      let rr := s2 ⊟ a.y
      have hz2_ne : z2 ≠ 𝟎 := mul_ne_zero_f hzi hzi
      have hz3_ne : z3 ≠ 𝟎 := mul_ne_zero_f hz2_ne hzi
      have hh_scale : h ⊠ z2 = bx ⊟ x1 := by
        show (bx ⊠ fsqr a.z ⊟ a.x) ⊠ z2 = bx ⊟ (a.x ⊠ z2)
        rw [fsub_mul_right, FL.mul_assoc bx (fsqr a.z) z2, fsqr_inv_cancel hz, mul_one_f]
      have hrr_scale : rr ⊠ z3 = by_ ⊟ y1 := by
        show ((by_ ⊠ a.z) ⊠ fsqr a.z ⊟ a.y) ⊠ z3 = by_ ⊟ (a.y ⊠ z3)
        rw [fsub_mul_right]
        congr 1
        calc ((by_ ⊠ a.z) ⊠ fsqr a.z) ⊠ z3
            = by_ ⊠ ((fsqr a.z ⊠ a.z) ⊠ z3) := by
                rw [FL.mul_assoc by_ a.z (fsqr a.z), FL.mul_comm a.z (fsqr a.z), FL.mul_assoc by_]
          _ = by_ ⊠ 𝟏 := by rw [fcube_inv_cancel hz]
          _ = by_ := mul_one_f by_
      have hx_iff : h = 𝟎 ↔ x1 = bx := by
        constructor
        · intro hh0
          have h1 : bx ⊟ x1 = 𝟎 := by rw [← hh_scale, hh0, zero_mul_f]
          exact ((fsub_eq_zero_iff bx x1).mp h1).symm
        · intro hxeq
          have h1 : h ⊠ z2 = 𝟎 := by rw [hh_scale, hxeq]; exact (fsub_eq_zero_iff bx bx).mpr rfl
          by_cases hh0 : h = 𝟎
          · exact hh0
          · exact False.elim (mul_ne_zero_f hh0 hz2_ne h1)
      have hy_iff : rr = 𝟎 ↔ y1 = by_ := by
        constructor
        · intro hr0
          have h1 : by_ ⊟ y1 = 𝟎 := by rw [← hrr_scale, hr0, zero_mul_f]
          exact ((fsub_eq_zero_iff by_ y1).mp h1).symm
        · intro hyeq
          have h1 : rr ⊠ z3 = 𝟎 := by rw [hrr_scale, hyeq]; exact (fsub_eq_zero_iff by_ by_).mpr rfl
          by_cases hr0 : rr = 𝟎
          · exact hr0
          · exact False.elim (mul_ne_zero_f hr0 hz3_ne h1)
      by_cases hh : h = 𝟎
      · have hxeq : x1 = bx := hx_iff.mp hh
        by_cases hrr : rr = 𝟎
        · have hyeq : y1 = by_ := hy_iff.mp hrr
          have hstep : jacAddGe a (.pt bx by_) = jacDouble a := by
            unfold jacAddGe; simp only [hz, ↓reduceIte]
            change (if h = 𝟎 then if rr = 𝟎 then jacDouble a else ⟨𝟎, 𝟎, 𝟎⟩ else _) = jacDouble a
            simp only [hh, hrr, ↓reduceIte]
          rw [hstep, jacDouble_sound a]
          unfold JacPt.toAff affAdd
          simp only [hz, ↓reduceIte]
          change affDouble (.pt x1 y1) = if x1 = bx then if y1 = by_ then affDouble (.pt x1 y1) else .inf else _
          simp only [hxeq, hyeq, ↓reduceIte]
        · have hyne : y1 ≠ by_ := fun heq => hrr (hy_iff.mpr heq)
          have hstep : jacAddGe a (.pt bx by_) = ⟨𝟎, 𝟎, 𝟎⟩ := by
            unfold jacAddGe; simp only [hz, ↓reduceIte]
            change (if h = 𝟎 then if rr = 𝟎 then jacDouble a else ⟨𝟎, 𝟎, 𝟎⟩ else _) = ⟨𝟎, 𝟎, 𝟎⟩
            simp only [hh, hrr, ↓reduceIte]
          rw [hstep]
          unfold JacPt.toAff affAdd
          simp only [hz, ↓reduceIte]
          change .inf = if x1 = bx then if y1 = by_ then affDouble (.pt x1 y1) else .inf else _
          simp only [hxeq, hyne, ↓reduceIte]
      · have hxne : x1 ≠ bx := fun heq => hh (hx_iff.mpr heq)
        have hz3j_ne : a.z ⊠ h ≠ 𝟎 := mul_ne_zero_f hz hh
        have hstep : (jacAddGe a (.pt bx by_)).toAff =
            .pt ((((fsqr rr ⊟ (h ⊠ fsqr h)) ⊟ (a.x ⊠ fsqr h)) ⊟ (a.x ⊠ fsqr h)) ⊠ fsqr (FL.inv (a.z ⊠ h)))
                (((rr ⊠ ((a.x ⊠ fsqr h) ⊟ (((fsqr rr ⊟ (h ⊠ fsqr h)) ⊟ (a.x ⊠ fsqr h)) ⊟ (a.x ⊠ fsqr h)))) ⊟ (a.y ⊠ (h ⊠ fsqr h))) ⊠ (fsqr (FL.inv (a.z ⊠ h)) ⊠ FL.inv (a.z ⊠ h))) := by
          have hj : jacAddGe a (.pt bx by_) =
              ⟨((fsqr rr ⊟ (h ⊠ fsqr h)) ⊟ (a.x ⊠ fsqr h)) ⊟ (a.x ⊠ fsqr h),
               (rr ⊠ ((a.x ⊠ fsqr h) ⊟ (((fsqr rr ⊟ (h ⊠ fsqr h)) ⊟ (a.x ⊠ fsqr h)) ⊟ (a.x ⊠ fsqr h)))) ⊟ (a.y ⊠ (h ⊠ fsqr h)),
               a.z ⊠ h⟩ := by
            unfold jacAddGe; simp only [hz, ↓reduceIte]
            change (if h = 𝟎 then _ else _) = _
            simp only [hh, ↓reduceIte]
            rfl
          rw [hj]
          unfold JacPt.toAff
          simp only [hz3j_ne, ↓reduceIte]
        rw [hstep]
        unfold JacPt.toAff affAdd
        simp only [hz, ↓reduceIte]
        change AffPt.pt _ _ =
          if x1 = bx then _ else
            .pt ((fsqr ((by_ ⊟ y1) ⊠ FL.inv (bx ⊟ x1)) ⊟ x1) ⊟ bx)
                ((((by_ ⊟ y1) ⊠ FL.inv (bx ⊟ x1)) ⊠ (x1 ⊟ ((fsqr ((by_ ⊟ y1) ⊠ FL.inv (bx ⊟ x1)) ⊟ x1) ⊟ bx))) ⊟ y1)
        simp only [hxne, ↓reduceIte]
        let hi := FL.inv h
        let z3i := FL.inv (a.z ⊠ h)
        have hz3i_eq : z3i = zi ⊠ hi := inv_mul_f hz hh
        have hbx_ne : bx ⊟ x1 ≠ 𝟎 := by
          intro h0; exact hxne ((fsub_eq_zero_iff bx x1).mp h0).symm
        have hlam : rr ⊠ z3i = (by_ ⊟ y1) ⊠ FL.inv (bx ⊟ x1) := by
          have hinv_bx : FL.inv (bx ⊟ x1) = hi ⊠ fsqr a.z := by
            rw [← hh_scale, inv_mul_f hh hz2_ne]
            congr 1
            apply inv_eq_of_mul
            rw [FL.mul_comm]; exact fsqr_inv_cancel hz
          rw [← hrr_scale, hinv_bx, hz3i_eq]
          calc rr ⊠ (zi ⊠ hi)
              = (rr ⊠ (zi ⊠ hi)) ⊠ 𝟏 := (mul_one_f _).symm
            _ = (rr ⊠ (zi ⊠ hi)) ⊠ (z2 ⊠ fsqr a.z) := by
                rw [FL.mul_comm z2, fsqr_inv_cancel hz]
            _ = (rr ⊠ z3) ⊠ (hi ⊠ fsqr a.z) := by
                show (rr ⊠ (zi ⊠ hi)) ⊠ (z2 ⊠ fsqr a.z) = (rr ⊠ (z2 ⊠ zi)) ⊠ (hi ⊠ fsqr a.z)
                rw [FL.mul_assoc rr, FL.mul_assoc rr, ← FL.mul_assoc (zi ⊠ hi),
                    FL.mul_assoc zi hi z2, FL.mul_comm hi z2, ← FL.mul_assoc zi z2 hi,
                    FL.mul_comm zi z2, FL.mul_assoc (z2 ⊠ zi)]
        have hv_scale : (a.x ⊠ fsqr h) ⊠ fsqr z3i = x1 := by
          rw [hz3i_eq, fsqr_mul]
          calc (a.x ⊠ fsqr h) ⊠ (z2 ⊠ fsqr hi)
              = (a.x ⊠ z2) ⊠ (fsqr h ⊠ fsqr hi) := by
                  rw [FL.mul_assoc, ← FL.mul_assoc (fsqr h), FL.mul_comm (fsqr h) z2,
                      FL.mul_assoc z2, ← FL.mul_assoc a.x]
            _ = x1 ⊠ 𝟏 := by rw [fsqr_inv_cancel hh]
            _ = x1 := mul_one_f x1
        have hhh_scale : (h ⊠ fsqr h) ⊠ fsqr z3i = bx ⊟ x1 := by
          rw [hz3i_eq, fsqr_mul]
          calc (h ⊠ fsqr h) ⊠ (z2 ⊠ fsqr hi)
              = (h ⊠ z2) ⊠ (fsqr h ⊠ fsqr hi) := by
                  rw [FL.mul_assoc, ← FL.mul_assoc (fsqr h), FL.mul_comm (fsqr h) z2,
                      FL.mul_assoc z2, ← FL.mul_assoc h]
            _ = (bx ⊟ x1) ⊠ 𝟏 := by rw [hh_scale, fsqr_inv_cancel hh]
            _ = bx ⊟ x1 := mul_one_f _
        have hy_hhh : (a.y ⊠ (h ⊠ fsqr h)) ⊠ (fsqr z3i ⊠ z3i) = y1 := by
          have hz3i_cube : fsqr z3i ⊠ z3i = z3 ⊠ (fsqr hi ⊠ hi) := by
            rw [hz3i_eq, fsqr_mul]
            show (z2 ⊠ fsqr hi) ⊠ (zi ⊠ hi) = (z2 ⊠ zi) ⊠ (fsqr hi ⊠ hi)
            rw [FL.mul_assoc, ← FL.mul_assoc (fsqr hi), FL.mul_comm (fsqr hi) zi,
                FL.mul_assoc zi, ← FL.mul_assoc z2]
          rw [hz3i_cube]
          calc (a.y ⊠ (h ⊠ fsqr h)) ⊠ (z3 ⊠ (fsqr hi ⊠ hi))
              = (a.y ⊠ z3) ⊠ ((fsqr h ⊠ h) ⊠ (fsqr hi ⊠ hi)) := by
                  rw [FL.mul_comm h (fsqr h), FL.mul_assoc, ← FL.mul_assoc (fsqr h ⊠ h),
                      FL.mul_comm (fsqr h ⊠ h) z3, FL.mul_assoc z3, ← FL.mul_assoc a.y]
            _ = y1 ⊠ 𝟏 := by rw [fcube_inv_cancel hh]
            _ = y1 := mul_one_f y1
        let x3j := ((fsqr rr ⊟ (h ⊠ fsqr h)) ⊟ (a.x ⊠ fsqr h)) ⊟ (a.x ⊠ fsqr h)
        have hx3 : x3j ⊠ fsqr z3i = (fsqr ((by_ ⊟ y1) ⊠ FL.inv (bx ⊟ x1)) ⊟ x1) ⊟ bx := by
          show (((fsqr rr ⊟ (h ⊠ fsqr h)) ⊟ (a.x ⊠ fsqr h)) ⊟ (a.x ⊠ fsqr h)) ⊠ fsqr z3i = _
          rw [fsub_mul_right, fsub_mul_right, fsub_mul_right, ← fsqr_mul, hlam, hhh_scale, hv_scale]
          exact fsub_shift_x3 _ x1 bx
        have hy3 : ((rr ⊠ ((a.x ⊠ fsqr h) ⊟ x3j)) ⊟ (a.y ⊠ (h ⊠ fsqr h))) ⊠ (fsqr z3i ⊠ z3i) =
            (((by_ ⊟ y1) ⊠ FL.inv (bx ⊟ x1)) ⊠ (x1 ⊟ (x3j ⊠ fsqr z3i))) ⊟ y1 := by
          rw [fsub_mul_right, hy_hhh]
          congr 1
          calc (rr ⊠ ((a.x ⊠ fsqr h) ⊟ x3j)) ⊠ (fsqr z3i ⊠ z3i)
              = (rr ⊠ z3i) ⊠ (((a.x ⊠ fsqr h) ⊟ x3j) ⊠ fsqr z3i) := by
                  rw [FL.mul_comm (fsqr z3i) z3i, FL.mul_assoc rr,
                      ← FL.mul_assoc ((a.x ⊠ fsqr h) ⊟ x3j), FL.mul_comm ((a.x ⊠ fsqr h) ⊟ x3j) z3i,
                      FL.mul_assoc z3i, ← FL.mul_assoc rr]
            _ = ((by_ ⊟ y1) ⊠ FL.inv (bx ⊟ x1)) ⊠ (((a.x ⊠ fsqr h) ⊠ fsqr z3i) ⊟ (x3j ⊠ fsqr z3i)) := by
                  rw [hlam]; congr 1; exact fsub_mul_right _ _ _
            _ = ((by_ ⊟ y1) ⊠ FL.inv (bx ⊟ x1)) ⊠ (x1 ⊟ (x3j ⊠ fsqr z3i)) := by rw [hv_scale]
        congr 1
        rw [hy3, hx3]

/-- Exact mirror of `ct_gej_add` in `ct_ec.c` (complete branch-free Jacobian + Jacobian addition). -/
def jacAdd (a b : JacPt F) : JacPt F :=
  if a.z = 𝟎 then b
  else if b.z = 𝟎 then a
  else
    let z1z1 := fsqr a.z
    let z2z2 := fsqr b.z
    let u1 := a.x ⊠ z2z2
    let u2 := b.x ⊠ z1z1
    let s1 := (a.y ⊠ b.z) ⊠ z2z2
    let s2 := (b.y ⊠ a.z) ⊠ z1z1
    let h := u2 ⊟ u1
    let rr := s2 ⊟ s1
    if h = 𝟎 then
      if rr = 𝟎 then jacDouble a
      else ⟨𝟎, 𝟎, 𝟎⟩
    else
      let hh := fsqr h
      let hhh := h ⊠ hh
      let v := u1 ⊠ hh
      let x3 := ((fsqr rr ⊟ hhh) ⊟ v) ⊟ v
      let y3 := (rr ⊠ (v ⊟ x3)) ⊟ (s1 ⊠ hhh)
      let z3 := (a.z ⊠ b.z) ⊠ h
      ⟨x3, y3, z3⟩

/-- Rescaling a Jacobian point by any non-zero factor `c` preserves its affine projection. -/
theorem jacScale_toAff (a : JacPt F) {c : F} (hc : c ≠ 𝟎) :
    (⟨a.x ⊠ fsqr c, (a.y ⊠ c) ⊠ fsqr c, a.z ⊠ c⟩ : JacPt F).toAff = a.toAff := by
  by_cases hz : a.z = 𝟎
  · simp [JacPt.toAff, hz, zero_mul_f]
  · have hzc : a.z ⊠ c ≠ 𝟎 := mul_ne_zero_f hz hc
    unfold JacPt.toAff
    simp only [hz, hzc, ↓reduceIte]
    rw [inv_mul_f hz hc, fsqr_mul]
    congr 1
    · calc (a.x ⊠ fsqr c) ⊠ (fsqr (FL.inv a.z) ⊠ fsqr (FL.inv c))
          = (a.x ⊠ fsqr (FL.inv a.z)) ⊠ (fsqr c ⊠ fsqr (FL.inv c)) := by
              rw [FL.mul_assoc, ← FL.mul_assoc (fsqr c), FL.mul_comm (fsqr c) (fsqr (FL.inv a.z)),
                  FL.mul_assoc (fsqr (FL.inv a.z)), ← FL.mul_assoc a.x]
        _ = (a.x ⊠ fsqr (FL.inv a.z)) ⊠ 𝟏 := by rw [fsqr_inv_cancel hc]
        _ = a.x ⊠ fsqr (FL.inv a.z) := mul_one_f _
    · have hcube : (fsqr (FL.inv a.z) ⊠ fsqr (FL.inv c)) ⊠ (FL.inv a.z ⊠ FL.inv c) =
          (fsqr (FL.inv a.z) ⊠ FL.inv a.z) ⊠ (fsqr (FL.inv c) ⊠ FL.inv c) := by
        rw [FL.mul_assoc, ← FL.mul_assoc (fsqr (FL.inv c)),
            FL.mul_comm (fsqr (FL.inv c)) (FL.inv a.z), FL.mul_assoc (FL.inv a.z),
            ← FL.mul_assoc (fsqr (FL.inv a.z))]
      rw [hcube]
      calc ((a.y ⊠ c) ⊠ fsqr c) ⊠ ((fsqr (FL.inv a.z) ⊠ FL.inv a.z) ⊠ (fsqr (FL.inv c) ⊠ FL.inv c))
          = (a.y ⊠ (fsqr (FL.inv a.z) ⊠ FL.inv a.z)) ⊠ ((fsqr c ⊠ c) ⊠ (fsqr (FL.inv c) ⊠ FL.inv c)) := by
              rw [FL.mul_assoc a.y c (fsqr c), FL.mul_comm c (fsqr c),
                  FL.mul_assoc, ← FL.mul_assoc (fsqr c ⊠ c),
                  FL.mul_comm (fsqr c ⊠ c) (fsqr (FL.inv a.z) ⊠ FL.inv a.z),
                  FL.mul_assoc (fsqr (FL.inv a.z) ⊠ FL.inv a.z), ← FL.mul_assoc a.y]
        _ = (a.y ⊠ (fsqr (FL.inv a.z) ⊠ FL.inv a.z)) ⊠ 𝟏 := by rw [fcube_inv_cancel hc]
        _ = a.y ⊠ (fsqr (FL.inv a.z) ⊠ FL.inv a.z) := mul_one_f _

/-- Complete soundness of `ct_gej_add`: `(jacAdd a b).toAff = affAdd a.toAff b.toAff`. -/
theorem jacAdd_sound (a b : JacPt F) :
    (jacAdd a b).toAff = affAdd a.toAff b.toAff := by
  by_cases ha : a.z = 𝟎
  · unfold jacAdd JacPt.toAff affAdd
    simp only [ha, ↓reduceIte]
  · by_cases hb : b.z = 𝟎
    · unfold jacAdd JacPt.toAff affAdd
      simp only [ha, hb, ↓reduceIte]
    · -- Reduce to `jacAddGe_sound` on rescaled `a' = scale(a, b.z)` and `b.toAff`!
      let a' : JacPt F := ⟨a.x ⊠ fsqr b.z, (a.y ⊠ b.z) ⊠ fsqr b.z, a.z ⊠ b.z⟩
      have ha'_toAff : a'.toAff = a.toAff := jacScale_toAff a hb
      have hkey := jacAddGe_sound a' b.toAff
      rw [ha'_toAff] at hkey
      rw [← hkey]
      have ha'z : a'.z ≠ 𝟎 := mul_ne_zero_f ha hb
      have hb_aff : b.toAff = .pt (b.x ⊠ fsqr (FL.inv b.z)) (b.y ⊠ (fsqr (FL.inv b.z) ⊠ FL.inv b.z)) := by
        unfold JacPt.toAff; simp only [hb, ↓reduceIte]
      rw [hb_aff]
      have hu2 : (b.x ⊠ fsqr (FL.inv b.z)) ⊠ fsqr (a.z ⊠ b.z) = b.x ⊠ fsqr a.z := by
        rw [fsqr_mul]
        calc (b.x ⊠ fsqr (FL.inv b.z)) ⊠ (fsqr a.z ⊠ fsqr b.z)
            = (b.x ⊠ fsqr a.z) ⊠ (fsqr b.z ⊠ fsqr (FL.inv b.z)) := by
                rw [FL.mul_assoc, ← FL.mul_assoc (fsqr (FL.inv b.z)),
                    FL.mul_comm (fsqr (FL.inv b.z)) (fsqr a.z), FL.mul_assoc (fsqr a.z),
                    FL.mul_comm (fsqr (FL.inv b.z)) (fsqr b.z), ← FL.mul_assoc b.x]
          _ = (b.x ⊠ fsqr a.z) ⊠ 𝟏 := by rw [fsqr_inv_cancel hb]
          _ = b.x ⊠ fsqr a.z := mul_one_f _
      have hs2 : ((b.y ⊠ (fsqr (FL.inv b.z) ⊠ FL.inv b.z)) ⊠ (a.z ⊠ b.z)) ⊠ fsqr (a.z ⊠ b.z) =
          (b.y ⊠ a.z) ⊠ fsqr a.z := by
        rw [fsqr_mul]
        have hbz_cube : (a.z ⊠ b.z) ⊠ (fsqr a.z ⊠ fsqr b.z) = (a.z ⊠ fsqr a.z) ⊠ (fsqr b.z ⊠ b.z) := by
          rw [FL.mul_assoc, ← FL.mul_assoc b.z, FL.mul_comm b.z (fsqr a.z),
              FL.mul_assoc (fsqr a.z), FL.mul_comm b.z (fsqr b.z), ← FL.mul_assoc a.z]
        calc ((b.y ⊠ (fsqr (FL.inv b.z) ⊠ FL.inv b.z)) ⊠ (a.z ⊠ b.z)) ⊠ (fsqr a.z ⊠ fsqr b.z)
            = (b.y ⊠ (fsqr (FL.inv b.z) ⊠ FL.inv b.z)) ⊠ ((a.z ⊠ b.z) ⊠ (fsqr a.z ⊠ fsqr b.z)) := by
                rw [FL.mul_assoc]
          _ = (b.y ⊠ (fsqr (FL.inv b.z) ⊠ FL.inv b.z)) ⊠ ((a.z ⊠ fsqr a.z) ⊠ (fsqr b.z ⊠ b.z)) := by
                rw [hbz_cube]
          _ = (b.y ⊠ (a.z ⊠ fsqr a.z)) ⊠ ((fsqr b.z ⊠ b.z) ⊠ (fsqr (FL.inv b.z) ⊠ FL.inv b.z)) := by
                rw [FL.mul_assoc b.y, ← FL.mul_assoc (fsqr (FL.inv b.z) ⊠ FL.inv b.z),
                    FL.mul_comm (fsqr (FL.inv b.z) ⊠ FL.inv b.z) (a.z ⊠ fsqr a.z),
                    FL.mul_assoc (a.z ⊠ fsqr a.z),
                    FL.mul_comm (fsqr (FL.inv b.z) ⊠ FL.inv b.z) (fsqr b.z ⊠ b.z),
                    ← FL.mul_assoc b.y]
          _ = (b.y ⊠ (a.z ⊠ fsqr a.z)) ⊠ 𝟏 := by rw [fcube_inv_cancel hb]
          _ = (b.y ⊠ a.z) ⊠ fsqr a.z := by rw [mul_one_f, ← FL.mul_assoc]
      unfold jacAdd jacAddGe
      simp only [ha, hb, ha'z, ↓reduceIte]
      dsimp only [a']
      rw [hu2, hs2]
      by_cases hh : b.x ⊠ fsqr a.z ⊟ a.x ⊠ fsqr b.z = 𝟎
      · by_cases hrr : (b.y ⊠ a.z) ⊠ fsqr a.z ⊟ (a.y ⊠ b.z) ⊠ fsqr b.z = 𝟎
        · simp only [hh, hrr, ↓reduceIte]
          rw [jacDouble_sound a, jacDouble_sound a', ha'_toAff]
        · simp only [hh, hrr, ↓reduceIte]
      · simp only [hh, ↓reduceIte]

end Field

end CertiFFI.Math.WeierstrassJac
end
