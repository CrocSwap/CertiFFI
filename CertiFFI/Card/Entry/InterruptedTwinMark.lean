/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Entry.InterruptedTwinSettings

/-! All addresses of a page have the same mark for branch targets (BTI), whatever tables the real start has. -/
@[expose] public noncomputable section
namespace CertiFFI.Card.Entry.Interrupted.TwinPlan
open OSWitness.Machine
open IsaWitness.Std IsaWitness.Std.Translate IsaWitness.Std.UserView TwinWalk TwinKeys
set_option autoImplicit false

variable {c : Cfg} {m : Translate.PhysMem} {v u : BitVec 64} {s : State}

/-- Two addresses on one page: bits from the granule up to the top byte agree. -/
def OnePage (c : Cfg) (v u : BitVec 64) : Prop :=
  ∀ i, granuleBits c.tgx ≤ i → i < 56 → v.toNat.testBit i = u.toNat.testBit i

theorem OnePage.field (h : OnePage c v u) {hi lo : Nat} (g : granuleBits c.tgx ≤ lo) (b : hi < 56) :
    Translate.field v.toNat hi lo = Translate.field u.toNat hi lo := by
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [Translate.field, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]
  by_cases k : i < hi + 1 - lo
  · rw [h (lo + i) (by omega) (by omega)]
  · simp [k]

theorem onePage (hv : v.toNat % 2 ^ 56 < 2 ^ c.iaBits) (hu : u.toNat % 2 ^ 56 < 2 ^ c.iaBits)
    (e : pageNo c v = pageNo c u) : OnePage c v u := by
  intro i g b
  by_cases k : i < c.iaBits
  · have := congrArg (fun n => n.testBit (i - granuleBits c.tgx)) e
    simp only [pageNo, Nat.testBit_div_two_pow, Nat.testBit_mod_two_pow] at this
    rw [show i - granuleBits c.tgx + granuleBits c.tgx = i by omega] at this
    simpa [k] using this
  · have high : ∀ {x : BitVec 64}, x.toNat % 2 ^ 56 < 2 ^ c.iaBits → x.toNat.testBit i = false := by
      intro x hx
      have z := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hx (Nat.pow_le_pow_right (by omega) (show c.iaBits ≤ i by omega)))
      rw [Nat.testBit_mod_two_pow] at z
      simpa [b] using z
    rw [high hv, high hu]

/-- The levels that a walk visits stay inside the input range. -/
theorem level_top (geometry : Geometry c) {l : Nat} (lo : c.startLevel < l) (hi : l ≤ 3) :
    (3 - l) * stride c.tgx + granuleBits c.tgx + stride c.tgx ≤ c.iaBits - 1 := by
  have big := geometry.big
  unfold Cfg.startLevel at lo
  have d : 3 - l + 1 ≤ (c.iaBits - 1 - granuleBits c.tgx) / stride c.tgx := by omega
  have := Nat.le_trans (Nat.mul_le_mul_right (stride c.tgx) d) (Nat.div_mul_le_self _ _)
  rw [Nat.add_mul, Nat.one_mul] at this
  omega

theorem desc_page (geometry : Geometry c) (short : c.iaBits ≤ 55) (h : OnePage c v u) {l base : Nat}
    (lo : c.startLevel ≤ l) (hi : l ≤ 3) : c.descAddr l base v = c.descAddr l base u := by
  have big := geometry.big
  unfold Cfg.descAddr
  dsimp only
  by_cases e : l = c.startLevel
  · simp only [e, beq_self_eq_true, ite_true]
    rw [h.field (by omega) (by omega)]
  · have t := level_top geometry (by omega : c.startLevel < l) hi
    simp only [beq_iff_eq, e, ite_false]
    rw [h.field (by omega) (by omega)]

theorem size_small (short : c.iaBits ≤ 55) {l : Nat} (lo : c.startLevel ≤ l) (d : Nat) :
    granuleBits c.tgx + stride c.tgx * (3 - l) + (if c.contiguous l d then contiguousLog c.tgx l else 0) ≤ 56 := by
  have log : (if c.contiguous l d then contiguousLog c.tgx l else 0) ≤ 7 := by
    split
    · unfold contiguousLog; split <;> (try split) <;> decide
    · decide
  have size : granuleBits c.tgx + stride c.tgx * (3 - l) ≤ 49 := by
    unfold Cfg.startLevel at lo
    have k : 3 - l ≤ 3 := Nat.sub_le _ _
    cases e : c.tgx <;> simp only [e, stride, granuleBits] at lo ⊢ <;> omega
  omega

theorem out_page (short : c.iaBits ≤ 55) (h : OnePage c v u) (wide : granuleBits c.tgx ≤ c.oaBits) {l : Nat}
    (lo : c.startLevel ≤ l) (base d : Nat) :
    c.oaOutOfRange (c.outputAddr l base d v) = c.oaOutOfRange (c.outputAddr l base d u) := by
  have e : c.outputAddr l base d v >>> c.oaBits = c.outputAddr l base d u >>> c.oaBits := by
    have z := size_small short lo d
    unfold Cfg.outputAddr
    dsimp only
    generalize granuleBits c.tgx + stride c.tgx * (3 - l) + (if c.contiguous l d then contiguousLog c.tgx l else 0) = n at z ⊢
    apply Nat.eq_of_testBit_eq
    intro i
    simp only [Nat.testBit_shiftRight, Nat.testBit_or, Nat.testBit_mod_two_pow]
    by_cases k : c.oaBits + i < n
    · rw [h (c.oaBits + i) (by omega) (by omega)]
    · simp [k]
  unfold Cfg.oaOutOfRange
  rw [e]

theorem walk_page (geometry : Geometry c) (short : c.iaBits ≤ 55) (h : OnePage c v u) (wide : granuleBits c.tgx ≤ c.oaBits) :
    ∀ (fuel l base : Nat) (t : TablePerms), c.startLevel ≤ l → l ≤ 3 →
      c.walkFrom m v fuel l base t = c.walkFrom m u fuel l base t
  | 0, _, _, _, _, _ => rfl
  | fuel + 1, l, base, t, lo, hi => by
    unfold Cfg.walkFrom
    dsimp only
    rw [desc_page geometry short h lo hi]
    split
    · rfl
    · split
      · rfl
      · split
        · rename_i more
          have ne : l ≠ 3 := by
            simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at more; exact more.2
          rw [walk_page geometry short h wide fuel (l + 1) _ _ (by omega) (by omega)]
        · split
          · rw [out_page short h wide lo]
          · rfl

/-- On one page the only answer of the walk carries the same mark. -/
theorem guard_page (geometry : Geometry c) (short : c.iaBits ≤ 55) (h : OnePage c v u) (wide : granuleBits c.tgx ≤ c.oaBits)
    (a : Translate.Access) (rv : c.vaOutOfRange a v = false) (ru : c.vaOutOfRange a u = false) :
    okGuarded (translate c m a v) = okGuarded (translate c m a u) := by
  have w := walk_page (m := m) geometry short h wide 4 c.startLevel c.tableBase0 {} (Nat.le_refl _) (Nat.sub_le _ _)
  unfold translate
  rw [rv, ru]
  split
  · rfl
  · rw [w]
    generalize c.walkFrom m u 4 c.startLevel c.tableBase0 {} = r
    obtain ⟨reads, e | ⟨l, a', d, t⟩⟩ := r
    · rfl
    · dsimp only
      repeat' (first | rfl | contradiction | split)

/-- The mark of an address is the mark of its page. -/
theorem mark_page (cv : cfgAt s v = some c) (cu : cfgAt s u = some c) (wide : granuleBits c.tgx ≤ c.oaBits)
    (hv : v.toNat % 2 ^ 56 < 2 ^ c.iaBits) (hu : u.toNat % 2 ^ 56 < 2 ^ c.iaBits)
    (rv : c.vaOutOfRange fetchAccess v = false) (ru : c.vaOutOfRange fetchAccess u = false)
    (e : pageNo c v = pageNo c u) : fetchGuarded s v = fetchGuarded s u := by
  have z := (sizes cv).2.2
  have g := guard_page (m := memOf s) (geometry cv) (by omega) (onePage hv hu e) wide fetchAccess rv ru
  unfold fetchGuarded el0FetchGuarded?
  rw [cv, cu]
  exact congrArg (fun o => Option.getD o false) g

end CertiFFI.Card.Entry.Interrupted.TwinPlan
end
