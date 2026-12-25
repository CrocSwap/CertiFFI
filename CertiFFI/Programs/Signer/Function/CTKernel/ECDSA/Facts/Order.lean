/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.CTKernel.ECDSA.Secp

/-! n·G = O, checked by the kernel with Jacobian coordinates on plain numbers (no Mathlib).
   Correctness of the Jacobian steps is CertiFFI's own `jacDouble_sound` and `jacAddGe_sound`. -/
@[expose] public section
namespace CertiFFI.Programs.Signer.Function.CTKernel.ECDSA.Facts.Order
open CertiFFI.Math.WeierstrassJac CertiFFI.Programs.Signer.Function.CTKernel.EC
open CertiFFI.Programs.Signer.Function.CTKernel.EC.Secp256k1Table CertiFFI.Programs.Signer.Function.CTKernel.ECDSA.Secp
set_option autoImplicit false

def ad (a b : Nat) : Nat := (a + b) % secpP
def sb (a b : Nat) : Nat := (a + (secpP - b % secpP)) % secpP
def mu (a b : Nat) : Nat := a * b % secpP

/-- Same steps as `jacDouble`. -/
def dblN : Nat × Nat × Nat → Nat × Nat × Nat
  | (x, y, z) =>
    let yz := mu y z
    let t1 := mu y y
    let xt := mu x t1
    let s2 := ad xt xt
    let s := ad s2 s2
    let xx := mu x x
    let m := ad (ad xx xx) xx
    let x3 := sb (sb (mu m m) s) s
    let q := mu t1 t1
    let q2 := ad q q
    let q4 := ad q2 q2
    (x3, sb (mu m (sb s x3)) (ad q4 q4), ad yz yz)

/-- Same steps as `jacAddGe` with a finite second point. -/
def addN (bx by_ : Nat) : Nat × Nat × Nat → Nat × Nat × Nat
  | (x, y, z) =>
    bif Nat.beq (z % secpP) 0 then (bx, by_, 1) else
    let zz := mu z z
    let h := sb (mu bx zz) x
    let rr := sb (mu (mu by_ z) zz) y
    bif Nat.beq (h % secpP) 0 then (bif Nat.beq (rr % secpP) 0 then dblN (x, y, z) else (0,0,0)) else
    let hh := mu h h
    let hhh := mu h hh
    let v := mu x hh
    let x3 := sb (sb (sb (mu rr rr) hhh) v) v
    (x3, sb (mu rr (sb v x3)) (mu y hhh), mu z h)

def mulN (bx by_ k : Nat) : Nat → Nat × Nat × Nat
  | 0 => (0, 0, 0)
  | b+1 => bif Nat.beq (k % 2) 1 then addN bx by_ (dblN (mulN bx by_ (k/2) b)) else dblN (mulN bx by_ (k/2) b)

def F (a : Nat) : Fp := ⟨a % secpP, Nat.mod_lt _ secpP_pos⟩

section
variable (hp : CoprimeP)
@[reducible] def J (t : Nat × Nat × Nat) : JacPt Fp := ⟨F t.1, F t.2.1, F t.2.2⟩

theorem F_ad (a b : Nat) : F (ad a b) = (fpFieldLaw hp).add (F a) (F b) := by
  apply Fin.ext; show (a+b) % secpP % secpP = (a % secpP + b % secpP) % secpP
  rw [Nat.mod_mod, ← Nat.add_mod]
theorem F_mu (a b : Nat) : F (mu a b) = (fpFieldLaw hp).mul (F a) (F b) := by
  apply Fin.ext; show a*b % secpP % secpP = (a % secpP * (b % secpP)) % secpP
  rw [Nat.mod_mod, ← Nat.mul_mod]
theorem F_sb (a b : Nat) : F (sb a b) = @fsub Fp (fpFieldLaw hp) (F a) (F b) := by
  apply Fin.ext
  show (a + (secpP - b % secpP)) % secpP % secpP = (a % secpP + (secpP - b % secpP) % secpP) % secpP
  rw [Nat.mod_mod, ← Nat.add_mod]
theorem F_zero (a : Nat) : F a = (fpFieldLaw hp).zero ↔ Nat.beq (a % secpP) 0 = true := by
  constructor
  · intro h; have := congrArg Fin.val h; change a % secpP = 0 at this; rw [this]; rfl
  · intro h; exact Fin.ext (Nat.eq_of_beq_eq_true h)

theorem dbl_ok (t : Nat × Nat × Nat) : J (dblN t) = @jacDouble Fp (fpFieldLaw hp) (J t) := by
  obtain ⟨x, y, z⟩ := t
  simp only [J, dblN, jacDouble, F_ad hp, F_mu hp, F_sb hp, fsqr, f2, f3, f4, f8]

theorem F_one : F 1 = (fpFieldLaw hp).one := Fin.ext (show 1 % secpP = 1 by decide)
theorem F_0 : F 0 = (fpFieldLaw hp).zero := Fin.ext (show 0 % secpP = 0 by decide)

theorem add_ok (bx by_ : Nat) (t : Nat × Nat × Nat) :
    J (addN bx by_ t) = @jacAddGe Fp (fpFieldLaw hp) (J t) (.pt (F bx) (F by_)) := by
  have hd := dbl_ok hp t
  obtain ⟨x, y, z⟩ := t
  unfold addN jacAddGe
  dsimp only
  have hz := F_zero hp z
  have hh := F_zero hp (sb (mu bx (mu z z)) x)
  have hr := F_zero hp (sb (mu (mu by_ z) (mu z z)) y)
  simp only [F_mu hp, F_sb hp] at hh hr
  simp only [fsqr]
  cases h1 : Nat.beq (z % secpP) 0
  · rw [h1] at hz; have hz := (not_congr hz).mpr Bool.false_ne_true
    simp only [hz, ite_false, Bool.cond_false]
    cases h2 : Nat.beq (sb (mu bx (mu z z)) x % secpP) 0
    · rw [h2] at hh; have hh := (not_congr hh).mpr Bool.false_ne_true
      simp only [hh, ite_false, Bool.cond_false, J, F_mu hp, F_sb hp]
    · have hh := hh.mpr h2; simp only [hh, ite_true, Bool.cond_true]
      cases h3 : Nat.beq (sb (mu (mu by_ z) (mu z z)) y % secpP) 0
      · rw [h3] at hr; have hr := (not_congr hr).mpr Bool.false_ne_true
        simp only [hr, ite_false, Bool.cond_false, J, F_0 hp]
      · have hr := hr.mpr h3; simp only [hr, ite_true, Bool.cond_true]; exact hd
  · have hz := hz.mpr h1
    simp only [hz, ite_true, Bool.cond_true, J, F_one hp]

theorem double_eq (a : AffPt Fp) : @affDouble Fp (fpFieldLaw hp) a = plus hp a a := by
  cases a
  · rfl
  · simp [plus, affAdd]

variable (cl : Closed hp) (ha : Assoc hp)

theorem mul_ok (p : Point) (bx by_ : Nat) (hb : embed p = .pt (F bx) (F by_)) : ∀ b k,
    @JacPt.toAff Fp (fpFieldLaw hp) (J (mulN bx by_ k b)) = embed (ecmult1 (M hp cl ha) p k b)
  | 0, k => by
    show @JacPt.toAff Fp (fpFieldLaw hp) ⟨F 0, F 0, F 0⟩ = .inf
    unfold JacPt.toAff
    exact ite_eq_left (F_0 hp)
  | b+1, k => by
    have ih := mul_ok p bx by_ hb b (k/2)
    have hd : @JacPt.toAff Fp (fpFieldLaw hp) (J (dblN (mulN bx by_ (k/2) b))) =
        embed (dbl (M hp cl ha) (ecmult1 (M hp cl ha) p (k/2) b)) := by
      rw [dbl_ok hp, @jacDouble_sound Fp (fpFieldLaw hp), ih, double_eq]; rfl
    unfold mulN ecmult1
    cases h : Nat.beq (k % 2) 1
    · have h' : k % 2 ≠ 1 := fun e => by rw [e] at h; exact absurd h (by decide)
      simp only [Bool.cond_false, ite_eq_right h']; exact hd
    · have h' : k % 2 = 1 := Nat.eq_of_beq_eq_true h
      simp only [Bool.cond_true, ite_eq_left h']
      rw [add_ok hp, @jacAddGe_sound Fp (fpFieldLaw hp), hd, ← hb]; rfl

theorem chain : Nat.beq ((mulN secpGx secpGy 0xfffffffffffffffffffffffffffffffebaaedce6af48a03bbfd25e8cd0364141 256).2.2 % secpP) 0 = true := by
  decide +kernel

theorem n_eq : n = 0xfffffffffffffffffffffffffffffffebaaedce6af48a03bbfd25e8cd0364141 := by decide +kernel

theorem embedG : embed G = .pt (F secpGx) (F secpGy) := by
  have h : ((ctGTableGeVal 1).inf &&& 1#64 == 1#64) = false := by decide +kernel
  show (ctGTableGeVal 1).toAffPt = _
  unfold GeVal.toAffPt
  simp only [h, Bool.false_eq_true, ite_false]
  congr 1 <;> decide +kernel

/-- The generator is killed by n. -/
theorem nG : smul (M hp cl ha) n G = (M hp cl ha).zero := by
  apply embed_injective
  have h := mul_ok hp cl ha G _ _ embedG 256 n
  rw [ecmult1_sound, Nat.mod_eq_of_lt (by rw [n_eq]; decide)] at h
  rw [← h]
  show _ = AffPt.inf
  unfold JacPt.toAff
  exact ite_eq_left ((F_zero hp _).mpr (by rw [n_eq]; exact chain))
end
end CertiFFI.Programs.Signer.Function.CTKernel.ECDSA.Facts.Order
end
