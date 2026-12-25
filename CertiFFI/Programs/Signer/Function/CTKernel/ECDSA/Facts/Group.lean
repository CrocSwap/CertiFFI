/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.CTKernel.ECDSA.Facts.Core
public import CertiFFI.Programs.Signer.Function.CTKernel.ECDSA.Facts.Primes
public import CertiFFI.Programs.Signer.Function.CTKernel.ECDSA.Secp

/-! Closure and associativity of CertiFFI's affine addition on y²=x³+7 over Fp, without Mathlib.
   Method: a sum with slope l is described by two equations that hold for chord and tangent alike (`Slope`). -/
@[expose] public section
namespace CertiFFI.Programs.Signer.Function.CTKernel.ECDSA.Facts.Group
open CertiFFI.Math.WeierstrassJac CertiFFI.Programs.Signer.Function.CTKernel.EC
open CertiFFI.Programs.Signer.Function.CTKernel.EC.Secp256k1Table CertiFFI.Programs.Signer.Function.CTKernel.ECDSA.Secp
open CertiFFI.Programs.Signer.Function.CTKernel.ECDSA.Facts.Core
set_option autoImplicit false

local instance : NeZero secpP := ⟨by decide⟩

section
variable (hp : CoprimeP)

theorem e_add (a b : Fp) : (fpFieldLaw hp).add a b = a + b := rfl
theorem e_mul (a b : Fp) : (fpFieldLaw hp).mul a b = a * b := rfl
theorem e_sub (a b : Fp) : @fsub Fp (fpFieldLaw hp) a b = a - b := by
  apply Fin.ext
  show (a.val + (secpP - b.val) % secpP) % secpP = (a - b).val
  rw [Fin.val_sub, Nat.add_mod_mod, Nat.add_comm]
theorem v0 : fpZero = (0 : Fp) := by decide
theorem v1 : fpOne = (1 : Fp) := by decide
theorem e_zero : (fpFieldLaw hp).zero = (0 : Fp) := v0

include hp in
theorem inv_ok {a : Fp} (h : a ≠ 0) : a * fpInv a = 1 := by
  have := fpMul_inv_cancel hp a (by rw [v0]; exact h)
  rw [v1] at this; exact this

include hp in
theorem nzd : NZD Fp := by
  intro a b h
  by_cases z : a = 0
  · exact .inl z
  · right
    have := inv_ok hp z
    grind

theorem two : (2 : Fp) ≠ 0 := by decide
theorem three : (3 : Fp) ≠ 0 := by decide

theorem curve_iff (x y : Fp) : OnCurve (.pt x y) ↔ y*y = x*x*x+7 := by
  have h7 : (7 : Fp).val = 7 := by decide
  have e : (y*y).val = y.val^2 % secpP ∧ (x*x*x+7).val = (x.val^3+7) % secpP := by
    constructor
    · rw [Fin.val_mul, Nat.pow_two]
    · rw [Fin.val_add, Fin.val_mul, Fin.val_mul, h7, Nat.mod_mul_mod, Nat.mod_add_mod, Nat.pow_succ, Nat.pow_two]
  constructor
  · intro h; apply Fin.ext; rw [e.1, e.2]; exact h
  · intro h; have := congrArg Fin.val h; rw [e.1, e.2] at this; exact this

theorem seven : Nat.beq (Facts.Num.powMod Facts.Primes.P 256 (Facts.Primes.P-7) ((Facts.Primes.P-1)/3)) 1 = false := by
  decide +kernel

/-- No point with y = 0: -7 is not a cube modulo p. -/
theorem y_ne {x y : Fp} (h : OnCurve (.pt x y)) : y ≠ 0 := by
  intro hy
  subst hy
  have h : (0 : Fp).val^2 % secpP = (x.val^3+7) % secpP := h
  have h0 : (0 : Fp).val^2 % secpP = 0 := by decide
  rw [h0] at h
  have hP : secpP = Facts.Primes.P := by decide
  have lt := x.isLt
  generalize x.val = t at h lt
  rw [hP] at h lt
  have p1 : Facts.Primes.P = 115792089237316195423570985008687907853269984665640564039457584007908834671663 := by decide
  have hc : t^3 % Facts.Primes.P = Facts.Primes.P - 7 := by rw [p1] at h ⊢; omega
  have nz : t % Facts.Primes.P ≠ 0 := by
    intro z; rw [Nat.pow_mod, z] at hc; exact absurd hc (by decide)
  have f := Facts.Primes.primeP.2 t nz
  have s := seven
  rw [Facts.Num.powMod_eq _ _ _ _ (by decide), ← hc, ← Nat.pow_mod, ← Nat.pow_mul,
    show 3 * ((Facts.Primes.P-1)/3) = Facts.Primes.P-1 by decide, f] at s
  exact absurd s (by decide)

/-! ### Addition by slope -/

def Opp (x1 y1 x2 y2 : Fp) : Prop := x1 = x2 ∧ y1 + y2 = 0
local instance (x1 y1 x2 y2 : Fp) : Decidable (Opp x1 y1 x2 y2) := inferInstanceAs (Decidable (_ ∧ _))

theorem add_opp {x1 y1 x2 y2 : Fp} (h : Opp x1 y1 x2 y2) : plus hp (.pt x1 y1) (.pt x2 y2) = .inf := by
  obtain ⟨rfl, h⟩ := h
  unfold plus affAdd
  simp only [ite_true]
  split
  · next e =>
    subst e
    have : y1 = 0 := by
      have h2 : (2:Fp) * y1 = 0 := by grind
      exact (nzd hp _ _ h2).resolve_left two
    unfold affDouble; rw [e_zero hp]; exact ite_eq_left this
  · rfl

theorem add_slope {x1 y1 x2 y2 l : Fp} (s : Slope x1 y1 x2 y2 l) (n : ¬ Opp x1 y1 x2 y2) :
    plus hp (.pt x1 y1) (.pt x2 y2) = .pt (l*l-x1-x2) (l*(x1-(l*l-x1-x2))-y1) := by
  obtain ⟨hS, hT⟩ := s
  unfold plus affAdd
  by_cases hx : x1 = x2
  · subst hx
    have hy : y1 = y2 := by grind
    subst hy
    have hy : y1 ≠ 0 := fun z => n ⟨rfl, by subst z; decide⟩
    have h2 : y1 + y1 ≠ 0 := fun z => n ⟨rfl, z⟩
    simp only [ite_true]
    unfold affDouble
    simp only [e_zero hp, ite_eq_right hy, f3, f2, fsqr, e_add, e_mul, e_sub]
    have hl : (x1*x1+x1*x1+x1*x1) * (fpFieldLaw hp).inv (y1+y1) = l := by
      have := inv_ok hp h2
      change _ * fpInv (y1+y1) = l
      grind
    rw [hl]
  · have hd : x2 - x1 ≠ 0 := by intro z; apply hx; grind
    simp only [ite_eq_right hx, fsqr, e_mul, e_sub]
    have hl : (y2-y1) * (fpFieldLaw hp).inv (x2-x1) = l := by
      have := inv_ok hp hd
      change _ * fpInv (x2-x1) = l
      grind
    rw [hl]

include hp in
theorem ex_slope {x1 y1 x2 y2 : Fp} (c1 : y1*y1 = x1*x1*x1+7) (c2 : y2*y2 = x2*x2*x2+7)
    (n : ¬ Opp x1 y1 x2 y2) : ∃ l, Slope x1 y1 x2 y2 l := by
  by_cases hx : x1 = x2
  · subst hx
    have hs : y1 + y2 ≠ 0 := fun z => n ⟨rfl, z⟩
    have hy : y1 = y2 := by
      have h : (y1+y2)*(y1-y2) = 0 := by grind
      have := (nzd hp _ _ h).resolve_left hs
      grind
    have := inv_ok hp hs
    exact ⟨(x1*x1+x1*x1+x1*x1) * fpInv (y1+y2), by grind, by grind⟩
  · have hd : x1 - x2 ≠ 0 := by intro z; apply hx; grind
    have := inv_ok hp hd
    exact ⟨(y1-y2) * fpInv (x1-x2), by grind, by grind⟩

/-- Every sum of two finite curve points is one of two cases. -/
theorem cases2 {x1 y1 x2 y2 : Fp} (c1 : y1*y1 = x1*x1*x1+7) (c2 : y2*y2 = x2*x2*x2+7) :
    (Opp x1 y1 x2 y2 ∧ plus hp (.pt x1 y1) (.pt x2 y2) = .inf) ∨
    (¬ Opp x1 y1 x2 y2 ∧ ∃ l, Slope x1 y1 x2 y2 l ∧
      plus hp (.pt x1 y1) (.pt x2 y2) = .pt (l*l-x1-x2) (l*(x1-(l*l-x1-x2))-y1)) := by
  by_cases n : Opp x1 y1 x2 y2
  · exact .inl ⟨n, add_opp hp n⟩
  · obtain ⟨l, s⟩ := ex_slope hp c1 c2 n
    exact .inr ⟨n, l, s, add_slope hp s n⟩

theorem inf_l (a : AffPt Fp) : plus hp .inf a = a := rfl
theorem inf_r (a : AffPt Fp) : plus hp a .inf = a := by cases a <;> rfl

theorem closed' {a b : AffPt Fp} (ha : OnCurve a) (hb : OnCurve b) : OnCurve (plus hp a b) := by
  cases a with
  | inf => exact hb
  | pt x1 y1 => cases b with
    | inf => exact ha
    | pt x2 y2 =>
      have c1 := (curve_iff _ _).mp ha
      have c2 := (curve_iff _ _).mp hb
      rcases cases2 hp c1 c2 with ⟨_, e⟩ | ⟨_, l, s, e⟩
      · rw [e]; trivial
      · rw [e]; exact (curve_iff _ _).mpr (Core.closed c1 s)

theorem comm {a b : AffPt Fp} (ha : OnCurve a) (hb : OnCurve b) : plus hp a b = plus hp b a := by
  cases a with
  | inf => rw [inf_r]; rfl
  | pt x1 y1 => cases b with
    | inf => rfl
    | pt x2 y2 =>
      have c1 := (curve_iff _ _).mp ha
      have c2 := (curve_iff _ _).mp hb
      rcases cases2 hp c1 c2 with ⟨o, e⟩ | ⟨o, l, s, e⟩
      · rw [e, add_opp hp ⟨o.1.symm, by have := o.2; grind⟩]
      · have s' : Slope x2 y2 x1 y1 l := by obtain ⟨h1, h2⟩ := s; exact ⟨by grind, by grind⟩
        rw [e, add_slope hp s' (fun o' => o ⟨o'.1.symm, by have := o'.2; grind⟩)]
        obtain ⟨h1, h2⟩ := s
        congr 1 <;> grind

def neg : AffPt Fp → AffPt Fp
  | .inf => .inf
  | .pt x y => .pt x (-y)

theorem neg_neg (a : AffPt Fp) : neg (neg a) = a := by cases a <;> simp only [neg]; congr 1; grind

theorem neg_curve {a : AffPt Fp} (h : OnCurve a) : OnCurve (neg a) := by
  cases a with
  | inf => trivial
  | pt x y => have := (curve_iff _ _).mp h; exact (curve_iff _ _).mpr (by grind)

theorem add_neg {a : AffPt Fp} : plus hp a (neg a) = .inf := by
  cases a with
  | inf => rfl
  | pt x y => exact add_opp hp ⟨rfl, by grind⟩

theorem neg_add {a b : AffPt Fp} (ha : OnCurve a) (hb : OnCurve b) :
    neg (plus hp a b) = plus hp (neg a) (neg b) := by
  cases a with
  | inf => rfl
  | pt x1 y1 => cases b with
    | inf => rfl
    | pt x2 y2 =>
      rcases cases2 hp ((curve_iff _ _).mp ha) ((curve_iff _ _).mp hb) with ⟨o, e⟩ | ⟨o, l, s, e⟩
      · rw [e]; exact (add_opp hp ⟨o.1, by have := o.2; grind⟩).symm
      · rw [e]; obtain ⟨h1, h2⟩ := s
        have s' : Slope x1 (-y1) x2 (-y2) (-l) := ⟨by grind, by grind⟩
        simp only [neg]
        rw [add_slope hp s' (fun o' => o ⟨o'.1, by have := o'.2; grind⟩)]
        congr 1 <;> grind

/-- (A+B)-B = A. -/
theorem cancel {a b : AffPt Fp} (ha : OnCurve a) (hb : OnCurve b) : plus hp (plus hp a b) (neg b) = a := by
  cases a with
  | inf => exact add_neg hp
  | pt x1 y1 => cases b with
    | inf => rfl
    | pt x2 y2 =>
      have y2n := y_ne hb
      rcases cases2 hp ((curve_iff _ _).mp ha) ((curve_iff _ _).mp hb) with ⟨o, e⟩ | ⟨o, l, s, e⟩
      · rw [e]; obtain ⟨rfl, h⟩ := o
        show AffPt.pt _ _ = _
        congr 1; grind
      · rw [e]; obtain ⟨h1, h2⟩ := s
        have s' : Slope (l*l-x1-x2) (l*(x1-(l*l-x1-x2))-y1) x2 (-y2) (-l) := ⟨by grind, by grind⟩
        simp only [neg]
        rw [add_slope hp s' (fun o' => ?_)]
        · congr 1 <;> grind
        · obtain ⟨o1, o2⟩ := o'
          have : (2:Fp) * y2 = 0 := by grind
          exact y2n ((nzd hp _ _ this).resolve_left two)

/-- A+B = -C gives B+C = -A. -/
theorem rot {a b c : AffPt Fp} (ha : OnCurve a) (hb : OnCurve b) (h : plus hp a b = neg c) : plus hp b c = neg a := by
  have hc : c = neg (plus hp a b) := by rw [h, neg_neg]
  rw [hc, neg_add hp ha hb, comm hp hb (closed' hp (neg_curve ha) (neg_curve hb))]
  have := cancel hp (neg_curve ha) (neg_curve hb)
  rw [neg_neg] at this; exact this

theorem opp_iff {x1 y1 x2 y2 : Fp} : Opp x1 y1 x2 y2 ↔ (.pt x1 y1 : AffPt Fp) = neg (.pt x2 y2) := by
  constructor
  · rintro ⟨rfl, h⟩; simp only [neg]; congr 1; grind
  · intro h; simp only [neg, AffPt.pt.injEq] at h; exact ⟨h.1, by have := h.2; grind⟩

theorem assoc {a b c : AffPt Fp} (ha : OnCurve a) (hb : OnCurve b) (hc : OnCurve c) :
    plus hp (plus hp a b) c = plus hp a (plus hp b c) := by
  have hab := closed' hp ha hb
  have hbc := closed' hp hb hc
  by_cases i : plus hp a b = neg c
  · rw [i, rot hp ha hb i, add_neg hp, comm hp (neg_curve hc) hc, add_neg hp]
  have j : plus hp b c ≠ neg a := fun h => i (rot hp hc ha (rot hp hb hc h))
  cases a with
  | inf => rfl
  | pt x1 y1 => cases b with
    | inf => rw [inf_r]; rfl
    | pt b y => cases c with
      | inf => rw [inf_r, inf_r]
      | pt x3 y3 =>
        have c1 := (curve_iff _ _).mp ha
        have c2 := (curve_iff _ _).mp hb
        have c3 := (curve_iff _ _).mp hc
        rw [comm hp ha hb] at i hab ⊢
        rcases cases2 hp c2 c1 with ⟨o, e⟩ | ⟨o, l, s, e⟩
        · -- B = -A
          have o' : (.pt b y : AffPt Fp) = neg (.pt x1 y1) := opp_iff.mp o
          rw [e, inf_l, o', comm hp (neg_curve ha) hc, comm hp ha (closed' hp hc (neg_curve ha))]
          have := cancel hp hc (neg_curve ha); rw [neg_neg] at this; exact this.symm
        rcases cases2 hp c2 c3 with ⟨o1, e1⟩ | ⟨o1, m, s1, e1⟩
        · -- C = -B
          have o' : (.pt x3 y3 : AffPt Fp) = neg (.pt b y) :=
            opp_iff.mp ⟨o1.1.symm, by have := o1.2; grind⟩
          rw [e1, inf_r, o', comm hp hb ha]; exact cancel hp ha hb
        rw [e] at i hab ⊢
        rw [e1] at j hbc ⊢
        have cD := (curve_iff _ _).mp hab
        have cE := (curve_iff _ _).mp hbc
        have n1 := fun o => i (opp_iff.mp o)
        have n2 := fun o => j (opp_iff.mp o)
        have n2' : ¬ Opp x1 y1 (m*m-b-x3) (m*(b-(m*m-b-x3))-y) :=
          fun o => n2 ⟨o.1.symm, by have := o.2; grind⟩
        obtain ⟨u, su⟩ := ex_slope hp cD c3 n1
        obtain ⟨v, sv⟩ := ex_slope hp c1 cE n2'
        rw [add_slope hp su n1, add_slope hp sv n2']
        have r := Core.main (nzd hp) two three (y_ne hb) (y_ne ha) (y_ne hc) s s1 su sv
        rw [r.2, r.1]
end

end CertiFFI.Programs.Signer.Function.CTKernel.ECDSA.Facts.Group
end
