/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Runtime.Defs.T3Seal

public section
set_option autoImplicit false
namespace CertiFFI.Programs.Signer.Runtime.T3
open CertiFFI.Programs.Signer.Function.Card.LessThanBit
open OSWitness.Contract
open IsaWitness.Std (State)
open IsaWitness.Std.UserView.Abi (read64)

/-- B21–25. The dimensions use natural subtraction. Neither width validity nor
the actual runtime max-address word follows from this calculation. -/
theorem layout_fields (r : LaunchRecord) (bits : Nat) :
    (layout r bits).pageMap = r.base + BitVec.ofNat 64 Facts.miPageMapOff ∧
    (layout r bits).l1Len = 2 ^ (bits - SealFacts.l1Shift) ∧
    (layout r bits).l2Len = 2 ^ SealFacts.l2Bits ∧
    (layout r bits).abandoned = (List.range (SealFacts.lastBin + 1)).map
      (fun i => r.base + BitVec.ofNat 64 (Facts.mi.processHeapMain + SealFacts.counterOff +
        SealFacts.stride * i)) ∧ (layout r bits).WF := by
  refine ⟨rfl, rfl, rfl, rfl, Nat.pow_pos (by decide), Nat.pow_pos (by decide), ?_⟩
  simp [layout]

/-- The count is fixed before reducing any pointer arithmetic modulo 2^64. -/
theorem counter_coverage (r : LaunchRecord) (bits : Nat) (a : BitVec 64) :
    a ∈ (layout r bits).abandoned ↔ ∃ i, i ≤ SealFacts.lastBin ∧
      r.base + BitVec.ofNat 64 (Facts.mi.processHeapMain + SealFacts.counterOff +
        SealFacts.stride * i) = a := by
  simp [layout, Nat.lt_succ_iff]

theorem dimension_span {r : LaunchRecord} {bits : Nat} {s : State}
    (h : dimensions r bits s) :
    SealFacts.l1Shift ≤ bits ∧ bits < 64 ∧
      2 ^ SealFacts.minBits ≤ 2 ^ bits ∧ 2 ^ bits < (2 ^ 64 : Nat) := by
  have lo := Nat.le_trans (by decide : SealFacts.l1Shift ≤ SealFacts.minBits) h.1
  have hi := Nat.lt_of_le_of_lt h.2.1 (by decide : SealFacts.maxBits < 64)
  exact ⟨lo, hi, Nat.pow_le_pow_right (by decide) h.1, Nat.pow_lt_pow_right (by decide) hi⟩

/-- One runtime reading forces the bit count, without wrapping a 64-bit power. -/
theorem dimensions_unique {r : LaunchRecord} {b c : Nat} {s : State}
    (hb : dimensions r b s) (hc : dimensions r c s) : b = c := by
  have eq := congrArg BitVec.toNat (Option.some.inj (hb.2.2.symm.trans hc.2.2))
  simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (dimension_span hb).2.2.2,
    Nat.mod_eq_of_lt (dimension_span hc).2.2.2] at eq
  rcases Nat.lt_trichotomy b c with lt | h | gt
  · exact (Nat.ne_of_lt (Nat.pow_lt_pow_right (by decide : 1 < 2) lt) eq).elim
  · exact h
  · exact (Nat.ne_of_lt (Nat.pow_lt_pow_right (by decide : 1 < 2) gt) eq.symm).elim

/-- Two otherwise admissible hits at different widths defeat any choice of one
layout outside the execution quantifier. -/
theorem reject_mixed_width {r : LaunchRecord} {s t : State} {b c : Nat}
    (hs : dimensions r b s) (ht : dimensions r c t) (diff : b ≠ c) :
    s ≠ t ∧ ¬ ∃ bits, dimensions r bits s ∧ dimensions r bits t := by
  constructor
  · rintro rfl
    exact diff (dimensions_unique hs ht)
  · rintro ⟨_, h, h'⟩
    exact diff ((dimensions_unique hs h).trans (dimensions_unique h' ht))

end CertiFFI.Programs.Signer.Runtime.T3
