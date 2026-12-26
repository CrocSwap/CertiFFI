/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Entry.InterruptedTwinJoin

/-! Places for the tables and the pages of a finite list: one after the other above 4 GiB, away from the start table.
The devices of the model are below 4 GiB. -/
@[expose] public noncomputable section
namespace CertiFFI.Card.Entry.Interrupted.TwinPlan
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Translate TwinWalk TwinKeys
set_option autoImplicit false

/-- The position of the first page of the list whose part `f` is `κ`. -/
def first (ps : List Nat) (f : Nat → Nat) (κ : Nat) : Nat := ps.findIdx fun n => f n == κ

theorem first_lt {ps : List Nat} {f : Nat → Nat} {n : Nat} (h : n ∈ ps) : first ps f (f n) < ps.length :=
  List.findIdx_lt_length_of_exists ⟨n, h, by simp⟩

theorem first_inj {ps : List Nat} {f : Nat → Nat} {n n' : Nat} (h : n ∈ ps) (h' : n' ∈ ps)
    (e : first ps f (f n) = first ps f (f n')) : f n = f n' := by
  have a := List.findIdx_getElem (w := first_lt (f := f) h)
  have b := List.findIdx_getElem (w := first_lt (f := f) h')
  simp only [beq_iff_eq] at a b
  unfold first at e
  rw [← a, ← b]
  simp only [e]
  rfl

theorem step_inj {G j j' a a' : Nat} (ha : a < G) (ha' : a' < G) (e : j * G + a = j' * G + a') : j = j' ∧ a = a' := by
  have key : ∀ {x y p q : Nat}, p < G → x * G + p = y * G + q → ¬ x < y := by
    intro x y p q hp h lt
    have := Nat.mul_le_mul_right G (show x + 1 ≤ y from lt)
    rw [Nat.succ_mul] at this
    omega
  have x := key ha e
  have y := key ha' e.symm
  have : j = j' := by omega
  subst this
  exact ⟨rfl, by omega⟩

theorem step_le {G j n : Nat} (h : j < n) : j * G + G ≤ n * G := by
  have := Nat.mul_le_mul_right G (show j + 1 ≤ n from h)
  rwa [Nat.succ_mul] at this

/-- The plan for a list of pages, from the address `A` on. -/
def places (c : Cfg) (ps : List Nat) (A kind : Nat) (w x gp : Nat → Bool) : Plan c where
  Page n := n ∈ ps
  table l κ := A + (l * ps.length + first ps (key c l) κ) * 2 ^ granuleBits c.tgx
  frame n := A + first ps id n * 2 ^ granuleBits c.tgx
  kind := kind
  w := w
  x := x
  gp := gp

/-- The zone from `A` on is free. -/
structure Zone (c : Cfg) (ps : List Nat) (A : Nat) : Prop where
  aligned : A % 2 ^ granuleBits c.tgx = 0
  above : 2 ^ 32 ≤ A
  below : A + 4 * ps.length * 2 ^ granuleBits c.tgx ≤ 2 ^ 48
  out : A + 4 * ps.length * 2 ^ granuleBits c.tgx ≤ 2 ^ c.oaBits
  start : c.tableBase0 + 2 ^ granuleBits c.tgx ≤ A ∨ A + 4 * ps.length * 2 ^ granuleBits c.tgx ≤ c.tableBase0

/-- The start table of the real start is ordinary memory in the output range. -/
structure StartTable (c : Cfg) : Prop where
  below : c.tableBase0 + 2 ^ rootBits c ≤ 2 ^ 48
  out : c.tableBase0 + 2 ^ rootBits c ≤ 2 ^ c.oaBits
  ram : ∀ j < 2 ^ rootBits c, isMMIO (c.tableBase0 + j) = false

variable {c : Cfg} {ps : List Nat} {A kind : Nat} {w x gp : Nat → Bool}

theorem inside {a : Nat} (h : a < 2 ^ c.oaBits) : c.oaOutOfRange a = false := by
  simp [Cfg.oaOutOfRange, Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt h]

theorem no_device {a : Nat} (h : 2 ^ 32 ≤ a) : isMMIO a = false := by
  have e1 : ArmFull.Functions.GIC_BASE.toNat = 11264 := by decide
  have e2 : ArmFull.Functions.UART_BASE.toNat = 15360 := by decide
  simp only [isMMIO, e1, e2, Nat.shiftRight_eq_div_pow, Bool.or_eq_false_iff, beq_eq_false_iff_ne]
  omega

theorem slots_granule {σ : Nat} (h : σ < 2 ^ stride c.tgx) : 8 * σ + 8 ≤ 2 ^ granuleBits c.tgx := by
  cases e : c.tgx <;> simp only [e, stride, granuleBits] at h ⊢ <;> omega

/-- A table below the start level has a number of its own. -/
theorem table_number {l κ : Nat} (t : (places c ps A kind w x gp).Tab l κ) (ne : l ≠ c.startLevel) :
    1 ≤ l ∧ l ≤ 3 ∧ (∃ n ∈ ps, key c l n = κ) ∧ ps.length ≤ l * ps.length + first ps (key c l) κ ∧
      l * ps.length + first ps (key c l) κ < 4 * ps.length := by
  rcases t with ⟨e, _⟩ | ⟨lo, hi, n, on, rfl⟩
  · exact absurd e ne
  · have f := first_lt (f := key c l) (show n ∈ ps from on)
    refine ⟨by omega, hi, ⟨n, on, rfl⟩, ?_, ?_⟩
    · have := Nat.mul_le_mul_right ps.length (show 1 ≤ l by omega)
      omega
    · have := Nat.mul_le_mul_right ps.length hi
      omega

theorem places_good (z : Zone c ps A) (st : StartTable c) (k : kind < 8)
    (small : ∀ n ∈ ps, n < 2 ^ (c.iaBits - granuleBits c.tgx)) : (places c ps A kind w x gp).Good := by
  have bt {l κ} (e : l = c.startLevel) : (places c ps A kind w x gp).base l κ = c.tableBase0 := by
    unfold Plan.base; rw [ite_eq_left e]
  have bn {l κ} (e : l ≠ c.startLevel) : (places c ps A kind w x gp).base l κ =
      A + (l * ps.length + first ps (key c l) κ) * 2 ^ granuleBits c.tgx := by
    unfold Plan.base; rw [ite_eq_right e]; rfl
  have mod (j : Nat) : (A + j * 2 ^ granuleBits c.tgx) % 2 ^ granuleBits c.tgx = 0 := by
    rw [Nat.add_mul_mod_self_right]; exact z.aligned
  have zb := z.below
  have zo := z.out
  constructor
  · exact small
  · intro l κ _ _; exact mod _
  · intro l κ t ne
    have n := step_le (G := 2 ^ granuleBits c.tgx) (table_number t ne).2.2.2.2
    have p := Nat.two_pow_pos (granuleBits c.tgx)
    change A + _ * _ < _
    omega
  · intro l κ σ l' κ' σ' t t' s s' e
    have g := slots_granule s
    have g' := slots_granule s'
    by_cases a : l = c.startLevel <;> by_cases b : l' = c.startLevel
    · rw [bt a, bt b] at e
      rcases t with ⟨_, rfl⟩ | ⟨lo, _⟩
      · rcases t' with ⟨_, rfl⟩ | ⟨lo, _⟩
        · exact ⟨a.trans b.symm, rfl, by omega⟩
        · omega
      · omega
    · rw [bt a, bn b] at e
      have n := step_le (G := 2 ^ granuleBits c.tgx) (table_number t' b).2.2.2.2
      rcases z.start with y | y <;> omega
    · rw [bn a, bt b] at e
      have n := step_le (G := 2 ^ granuleBits c.tgx) (table_number t a).2.2.2.2
      rcases z.start with y | y <;> omega
    · rw [bn a, bn b] at e
      obtain ⟨_, _, ⟨n, on, rfl⟩, _, _⟩ := table_number t a
      obtain ⟨_, _, ⟨n', on', rfl⟩, _, _⟩ := table_number t' b
      have e2 : (l * ps.length + first ps (key c l) (key c l n)) * 2 ^ granuleBits c.tgx + 8 * σ =
          (l' * ps.length + first ps (key c l') (key c l' n')) * 2 ^ granuleBits c.tgx + 8 * σ' := by omega
      obtain ⟨num, off⟩ := step_inj (by omega) (by omega) e2
      obtain ⟨rfl, i⟩ := step_inj (G := ps.length) (first_lt (f := key c l) on) (first_lt (f := key c l') on') num
      exact ⟨rfl, first_inj on on' i, by omega⟩
  · intro l κ σ t s
    have g := slots_granule s.1
    apply inside
    by_cases a : l = c.startLevel
    · rw [bt a]; have := st.out; have := s.2 a; omega
    · rw [bn a]
      have n := step_le (G := 2 ^ granuleBits c.tgx) (table_number t a).2.2.2.2
      omega
  · intro n _; exact mod _
  · intro n on
    have f := first_lt (f := id) (show n ∈ ps from on)
    have q := step_le (G := 2 ^ granuleBits c.tgx) (show first ps id n < 4 * ps.length by simp only [id] at f; omega)
    have p := Nat.two_pow_pos (granuleBits c.tgx)
    change A + _ * _ < _
    omega
  · exact k

theorem granule_split (c : Cfg) : ∃ q, 2 ^ granuleBits c.tgx = 4096 * q := Nat.pow_dvd_pow 2 (granule_ge (c := c))

theorem places_roomy (z : Zone c ps A) (st : StartTable c) : (places c ps A kind w x gp).Roomy := by
  have zb := z.below
  have zo := z.out
  have za := z.above
  have p := Nat.two_pow_pos (granuleBits c.tgx)
  obtain ⟨q, hq⟩ := granule_split c
  have a12 : A % 4096 = 0 := by
    have := z.aligned
    rw [hq] at this
    exact Nat.mod_eq_zero_of_dvd (Nat.dvd_trans ⟨q, rfl⟩ (Nat.dvd_of_mod_eq_zero this))
  have pg {n : Nat} (on : n ∈ ps) : first ps id n * 2 ^ granuleBits c.tgx + 2 ^ granuleBits c.tgx ≤
      ps.length * 2 ^ granuleBits c.tgx := step_le (first_lt (f := id) on)
  have four : 4 * ps.length * 2 ^ granuleBits c.tgx = 4 * (ps.length * 2 ^ granuleBits c.tgx) := Nat.mul_assoc _ _ _
  have tb {l κ : Nat} (t : (places c ps A kind w x gp).Tab l κ) (ne : l ≠ c.startLevel) :
      ∃ j, (places c ps A kind w x gp).base l κ = A + j * 2 ^ granuleBits c.tgx ∧
        ps.length * 2 ^ granuleBits c.tgx ≤ j * 2 ^ granuleBits c.tgx ∧
        j * 2 ^ granuleBits c.tgx + 2 ^ granuleBits c.tgx ≤ 4 * ps.length * 2 ^ granuleBits c.tgx := by
    have n := table_number t ne
    refine ⟨l * ps.length + first ps (key c l) κ, ?_, Nat.mul_le_mul_right _ n.2.2.2.1, step_le n.2.2.2.2⟩
    unfold Plan.base; rw [ite_eq_right ne]; rfl
  have fr (n : Nat) : (places c ps A kind w x gp).frame n = A + first ps id n * 2 ^ granuleBits c.tgx := rfl
  constructor
  · intro n on j hj
    have := pg (show n ∈ ps from on)
    apply inside
    rw [fr]; omega
  · intro n n' on on' e
    rw [fr, fr] at e
    have e2 : first ps id n * 2 ^ granuleBits c.tgx + 0 = first ps id n' * 2 ^ granuleBits c.tgx + 0 := by omega
    exact first_inj (f := id) on on' (step_inj p p e2).1
  · intro n on j hj
    have := pg (show n ∈ ps from on)
    rw [fr]
    exact ⟨by omega, no_device (by omega)⟩
  · rintro a ⟨l, κ, σ, i, t, s, hi, rfl⟩
    have g := slots_granule s.1
    by_cases b : l = c.startLevel
    · have e : (places c ps A kind w x gp).base l κ = c.tableBase0 := by unfold Plan.base; rw [ite_eq_left b]
      rw [e]
      have fit := s.2 b
      exact ⟨by have := st.below; omega, by rw [Nat.add_assoc]; exact st.ram _ (by omega)⟩
    · obtain ⟨j, e, x, y⟩ := tb t b
      rw [e]
      exact ⟨by omega, no_device (by omega)⟩
  · rintro a ⟨l, κ, σ, i, t, s, hi, rfl⟩ n on j hj
    have g := slots_granule s.1
    have f := pg (show n ∈ ps from on)
    rw [fr]
    have whole : (ps.length * 2 ^ granuleBits c.tgx) % 4096 = 0 := by
      rw [hq, Nat.mul_left_comm]; exact Nat.mul_mod_right _ _
    unfold pageBase
    by_cases b : l = c.startLevel
    · have e : (places c ps A kind w x gp).base l κ = c.tableBase0 := by unfold Plan.base; rw [ite_eq_left b]
      rw [e]
      rcases z.start with y | y <;> omega
    · obtain ⟨m, e, x, y⟩ := tb t b
      rw [e]
      omega

/-- There is a free zone if twice the needed room fits: the start table can touch only one of two zones. -/
theorem zone_exists (c : Cfg) (ps : List Nat)
    (room : 2 ^ 32 + (8 * ps.length + 1) * 2 ^ granuleBits c.tgx ≤ 2 ^ min 48 c.oaBits) : ∃ A, Zone c ps A := by
  have p := Nat.two_pow_pos (granuleBits c.tgx)
  have le1 : 2 ^ min 48 c.oaBits ≤ 2 ^ 48 := Nat.pow_le_pow_right (by omega) (Nat.min_le_left _ _)
  have le2 : 2 ^ min 48 c.oaBits ≤ 2 ^ c.oaBits := Nat.pow_le_pow_right (by omega) (Nat.min_le_right _ _)
  have e : (8 * ps.length + 1) * 2 ^ granuleBits c.tgx =
      4 * ps.length * 2 ^ granuleBits c.tgx + 4 * ps.length * 2 ^ granuleBits c.tgx + 2 ^ granuleBits c.tgx := by
    rw [← Nat.add_mul, Nat.succ_mul]; congr 2; omega
  have al : 2 ^ 32 % 2 ^ granuleBits c.tgx = 0 := by cases c.tgx <;> decide
  rw [e] at room
  by_cases h : c.tableBase0 + 2 ^ granuleBits c.tgx ≤ 2 ^ 32 ∨
      2 ^ 32 + 4 * ps.length * 2 ^ granuleBits c.tgx ≤ c.tableBase0
  · exact ⟨2 ^ 32, al, Nat.le_refl _, by omega, by omega, h⟩
  · refine ⟨2 ^ 32 + (4 * ps.length + 1) * 2 ^ granuleBits c.tgx, ?_, by omega, ?_, ?_, .inl ?_⟩
    · rw [Nat.add_mul_mod_self_right]; exact al
    all_goals rw [Nat.succ_mul]; omega

end CertiFFI.Card.Entry.Interrupted.TwinPlan
end
