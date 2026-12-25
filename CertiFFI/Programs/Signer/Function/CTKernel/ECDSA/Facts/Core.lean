/- SPDX-License-Identifier: Apache-2.0 -/
module

/-! The polynomial heart of associativity, over any commutative ring without zero divisors. No Mathlib.
   B=(b,y) is the common point; the line through A and B has slope l, the line through B and C has slope m. -/
@[expose] public section
namespace CertiFFI.Programs.Signer.Function.CTKernel.ECDSA.Facts.Core
set_option autoImplicit false
open Lean.Grind
variable {F : Type} [CommRing F]

def NZD (F : Type) [CommRing F] : Prop := ∀ a b : F, a*b = 0 → a = 0 ∨ b = 0

/-- l is the slope of the chord, or of the tangent when the points are equal. -/
def Slope (x1 y1 x2 y2 l : F) : Prop := y1-y2 = l*(x1-x2) ∧ x1*x1+x1*x2+x2*x2 = l*(y1+y2)

theorem closed {x1 y1 x2 y2 l : F} (c1 : y1*y1 = x1*x1*x1+7) (s : Slope x1 y1 x2 y2 l) :
    (l*(x1-(l*l-x1-x2))-y1)*(l*(x1-(l*l-x1-x2))-y1) =
      (l*l-x1-x2)*(l*l-x1-x2)*(l*l-x1-x2)+7 := by
  obtain ⟨hS, hT⟩ := s; grind

/-- Data shared by all cases, in coordinates centred at B: a, d, c, e are the x-distances of A, A+B, C, B+C. -/
structure Lines (b y l m a d c e : F) : Prop where
  l2 : l*l = a+d+3*b
  ad : a*d = 3*b*b-2*(l*y)
  m2 : m*m = c+e+3*b
  ce : c*e = 3*b*b-2*(m*y)

theorem pre {b y l m a d c e : F} (h : Lines b y l m a d c e) :
    2*y*(l-m) = c*e-a*d ∧ (l-m)*(l+m) = a+d-c-e := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  constructor
  · clear h1 h3; grind
  · clear h2 h4; grind

/-- The key relation: the four slopes satisfy u + l = v + m. General case. -/
theorem genW {b y l m a d c e u v : F} (h : Lines b y l m a d c e)
    (hu : u*(c-d) = 2*y+m*c+l*d) (hv : v*(a-e) = 2*y+l*a+m*e) :
    ((c-d)*(a-e))*((u-v)-(m-l)) = 0 := by
  obtain ⟨k1, k2⟩ := pre h; clear h
  have k3 : 2*y*(a+d-c-e) = (l+m)*(c*e-a*d) := by rw [← k2, ← k1]; grind
  have k4 : ((c-d)*(a-e))*((u-v)-(m-l)) = (u*(c-d))*(a-e)-(v*(a-e))*(c-d)-(c-d)*(a-e)*(m-l) := by grind
  rw [k4, hu, hv]; clear hu hv k1 k2 k4; grind

theorem genX {b y l m a d c e u v : F} (h : Lines b y l m a d c e)
    (hv : v*(a-e) = 2*y+l*a+m*e) (w : u-v = m-l) :
    (a-e)*((u*u-d-c)-(v*v-a-e)) = 0 := by
  obtain ⟨k1, k2⟩ := pre h; clear h
  have hu : u = v+(m-l) := by grind
  have k3 : (a-e)*((u*u-d-c)-(v*v-a-e)) = (m-l)*(2*(v*(a-e))+(m-l)*(a-e)) - (a-e)*(c+d-a-e) := by
    rw [hu]; clear hu w hv k1 k2; grind
  have k4 : (m-l)*(2*(2*y+l*a+m*e)+(m-l)*(a-e)) = -(2*(2*y*(l-m))) - (l-m)*(l+m)*(a+e) := by
    clear k3 hu w hv k1 k2; grind
  rw [k3, hv, k4, k1, k2]; clear k3 k4 hu w hv k1 k2; grind

theorem genY {b y l m a d c e u v : F} (h : Lines b y l m a d c e)
    (hv : v*(a-e) = 2*y+l*a+m*e) (w : u-v = m-l) (hX : u*u-d-c = v*v-a-e) :
    (a-e)*((u*(d-(u*u-d-c-3*b))+(y+l*d))-(v*(a-(v*v-a-e-3*b))-(y+l*a))) = 0 := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  have hu : u = v+m-l := by grind
  rw [hX]; subst hu; grind

/-- The case A+B = C: u is a tangent slope. -/
theorem tanW {b y l m a c e u v : F} (h : Lines b y l m a c c e) (k : 2*y+m*c+l*c = 0)
    (hu : 3*((b+c)*(b+c)) = 2*(u*(y+m*c))) (hv : v*(a-e) = 2*y+l*a+m*e) :
    ((y+m*c)*(a-e))*(6*((u-v)-(m-l))) = 0 := by
  have k1 := (pre h).2
  obtain ⟨h1, h2, _, _⟩ := h
  have k2 : 2*(y+m*c) = (m-l)*c := by clear hu hv h1 h2 k1; grind
  have k3 : c*(l*m) = a*c-3*(b*b)-l*l*c := by clear hu hv h1 k1 k2; grind
  have k4 : 9*((b+c)*(b+c)) + 3*c*(a-c-l*l+l*m) = 0 := by clear hu hv h2 k1 k2 k; grind
  have k5 : ((y+m*c)*(a-e))*(6*((u-v)-(m-l))) =
      3*(2*(u*(y+m*c)))*(a-e) - 3*(2*(y+m*c))*(v*(a-e)) - 3*(2*(y+m*c))*((a-e)*(m-l)) := by grind
  have e1 : e = a-(l-m)*(l+m) := by clear k5 k4 k3 k2 hu hv k h1 h2; grind
  have y1 : 2*y = -(m*c+l*c) := by clear k5 k4 k3 k2 hu hv h1 h2 e1 k1; grind
  rw [k5, ← hu, k2, hv, y1]
  clear k5 hu k2 hv y1 k k1 k3 h1 h2
  subst e1
  have k6 := congrArg (fun t => (l-m)*(l+m)*t) k4
  clear k4; grind

/-- Both second sums cannot be doublings at once. -/
theorem both {b y l m a c : F} (z : NZD F) (h2 : (2:F) ≠ 0) (hy : y ≠ 0) (ha : y+l*a ≠ 0) (h : Lines b y l m a c c a)
    (k : 2*y+m*c+l*c = 0) (k' : 2*y+l*a+m*a = 0) : False := by
  obtain ⟨e1, e2, e3, e4⟩ := h
  have f : (l-m)*(l+m) = 0 := by grind
  rcases z _ _ f with f | f
  · have : 2*(y+l*a) = 0 := by grind
    rcases z _ _ this with g | g
    · exact h2 g
    · exact ha g
  · have : 2*y = 0 := by grind
    rcases z _ _ this with g | g
    · exact h2 g
    · exact hy g

theorem drop {a b : F} (z : NZD F) (h : a ≠ 0) (e : a*b = 0) : b = 0 := (z _ _ e).resolve_left h
theorem mul_ne {a b : F} (z : NZD F) (h : a ≠ 0) (k : b ≠ 0) : a*b ≠ 0 := fun e => k (drop z h e)

theorem eq0 {a b : F} (h : a-b = 0) : a = b := by grind
theorem ne0 {a b : F} (h : ¬ a = b) : a-b ≠ 0 := fun g => h (eq0 g)
theorem k_of {u c d r : F} (p : c = d) (h : u*(c-d) = r) : r = 0 := by rw [← h, p]; grind
theorem Lines.swap {b y l m a d c e : F} (h : Lines b y l m a d c e) : Lines b y m l c e a d := ⟨h.3, h.4, h.1, h.2⟩

/-- The two third points agree, in centred coordinates. -/
theorem centred {b y l m a d c e u v : F} (z : NZD F) (h2 : (2:F) ≠ 0) (h3 : (3:F) ≠ 0) (hy : y ≠ 0)
    (ha : y+l*a ≠ 0) (hc : y+m*c ≠ 0) (h : Lines b y l m a d c e)
    (hu : u*(c-d) = 2*y+m*c+l*d) (hv : v*(a-e) = 2*y+l*a+m*e)
    (hu' : c = d → 3*((b+c)*(b+c)) = 2*(u*(y+m*c))) (hv' : a = e → 3*((b+a)*(b+a)) = 2*(v*(y+l*a))) :
    u*u-d-c = v*v-a-e ∧ u*(d-(u*u-d-c-3*b))+(y+l*d) = v*(a-(v*v-a-e-3*b))-(y+l*a) := by
  have h6 : (6:F) ≠ 0 := by
    have h := mul_ne z h2 h3
    have e : (2:F)*3 = 6 := by clear hu hv hu' hv' h; grind
    rw [e] at h; exact h
  by_cases q : a = e
  · by_cases p : c = d
    · subst p; subst q
      exact (both z h2 hy ha h (k_of rfl hu) (k_of rfl hv)).elim
    · have k := hv' q
      have k0 := k_of q hv
      subst q
      have p := ne0 p
      have w : v-u = l-m := eq0 (drop z h6 (drop z (mul_ne z ha p) (tanW h.swap k0 k hu)))
      have hX : v*v-a-a = u*u-c-d := eq0 (drop z p (genX h.swap hu w))
      have hY := eq0 (drop z p (genY h.swap hu w hX))
      clear hv hu' hv' k w h h2 h3 h6 ha hc hy p z
      constructor
      · clear hY hu k0; grind
      · have hX' : u*u-d-c = v*v-a-a := by clear hY hu k0; grind
        have hX2 : u*u-c-d = v*v-a-a := by clear hY hu k0; grind
        rw [hX']; rw [hX2] at hY; clear hX hX' hX2
        generalize v*v-a-a-3*b = X at hY ⊢
        grind
  · have q := ne0 q
    have w : u-v = m-l := by
      by_cases p : c = d
      · have k := hu' p
        have k0 := k_of p hu
        subst p
        exact eq0 (drop z h6 (drop z (mul_ne z hc q) (tanW h k0 k hv)))
      · exact eq0 (drop z (mul_ne z (ne0 p) q) (genW h hu hv))
    have hX : u*u-d-c = v*v-a-e := eq0 (drop z q (genX h hv w))
    exact ⟨hX, eq0 (drop z q (genY h hv w hX))⟩

theorem tangent {x y x' y' u : F} (e : x' = x) (s : Slope x' y' x y u) : 3*(x*x) = 2*(u*y) := by
  obtain ⟨h1, h2⟩ := s; subst e
  have : y' = y := by clear h2; grind
  subst this; clear h1; grind
theorem tangent' {x y x' y' u : F} (e : x = x') (s : Slope x y x' y' u) : 3*(x*x) = 2*(u*y) := by
  obtain ⟨h1, h2⟩ := s; subst e
  have : y = y' := by clear h2; grind
  subst this; clear h1; grind
theorem at_line {b y x1 y1 l : F} (s : Slope b y x1 y1 l) : y+l*(x1-b) = y1 := by have := s.1; clear s; grind
theorem root {b y x1 y1 l x4 : F} (s : Slope b y x1 y1 l) (h : l*l-b-x1 = x4) :
    l*l = (x1-b)+(x4-b)+3*b ∧ (x1-b)*(x4-b) = 3*b*b-2*(l*y) := by
  have e := at_line s
  have t := s.2
  clear s; subst e; subst h
  exact ⟨by clear t; grind, by grind⟩
theorem chord {x3 x4 b y y3 l m u : F} (e : y+m*(x3-b) = y3) (h : l*(b-x4)-y-y3 = u*(x4-x3)) :
    u*((x3-b)-(x4-b)) = 2*y+m*(x3-b)+l*(x4-b) := by subst e; grind
theorem chord' {x1 x5 b y y1 l m v : F} (e : y+l*(x1-b) = y1) (h : y1-(m*(b-x5)-y) = v*(x1-x5)) :
    v*((x1-b)-(x5-b)) = 2*y+l*(x1-b)+m*(x5-b) := by subst e; grind
theorem back (b x : F) : b+(x-b) = x := by grind
theorem sub_inj {b x x' : F} (h : x-b = x'-b) : x = x' := by grind

theorem main {b y x1 y1 x3 y3 l m u v : F} (z : NZD F) (h2 : (2:F) ≠ 0) (h3 : (3:F) ≠ 0) (hy : y ≠ 0) (ha : y1 ≠ 0) (hc : y3 ≠ 0)
    (s : Slope b y x1 y1 l) (t : Slope b y x3 y3 m)
    (su : Slope (l*l-b-x1) (l*(b-(l*l-b-x1))-y) x3 y3 u)
    (sv : Slope x1 y1 (m*m-b-x3) (m*(b-(m*m-b-x3))-y) v) :
    u*u-(l*l-b-x1)-x3 = v*v-x1-(m*m-b-x3) ∧
    u*((l*l-b-x1)-(u*u-(l*l-b-x1)-x3))-(l*(b-(l*l-b-x1))-y) = v*(x1-(v*v-x1-(m*m-b-x3)))-y1 := by
  generalize e4 : l*l-b-x1 = x4 at su ⊢
  generalize e5 : m*m-b-x3 = x5 at sv ⊢
  have r1 := root s e4
  have r3 := root t e5
  have ea := at_line s
  have ec := at_line t
  have r := centred (b := b) (y := y) (l := l) (m := m) (a := x1-b) (d := x4-b) (c := x3-b) (e := x5-b)
    (u := u) (v := v) z h2 h3 hy (by rw [ea]; exact ha) (by rw [ec]; exact hc) ⟨r1.1, r1.2, r3.1, r3.2⟩
    (chord ec su.1) (chord' ea sv.1)
    (fun g => by rw [back, ec]; exact tangent (sub_inj g).symm su)
    (fun g => by rw [back, ea]; exact tangent' (sub_inj g) sv)
  clear r1 r3 ec su sv s t ha hc hy h2 h3 z e4 e5
  obtain ⟨q1, q2⟩ := r
  subst ea
  exact ⟨by clear q2; grind, by clear q1; grind⟩

end CertiFFI.Programs.Signer.Function.CTKernel.ECDSA.Facts.Core
end
