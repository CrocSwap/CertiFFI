/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Rep.RCSpecDefs
public import CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Rep.Base
/-!
# `CalleeSummary.Rep.RCSpec`: lean.h 4.35 inline RC dispatch (pure)

Copied from lean-runtime `RC/Spec` (D2309). Pure `BitVec` lemmas; shared atomic and huge
increments are named exits (`IncExit.atomicSubtract`, `.huge`), handled by OPEN obligations.
-/
public section

namespace CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Rep.RCSpec
set_option autoImplicit false

open Header

theorem inc_persistent (amount : Nat) (inline : amount ≤ incMax) :
    incRefN 0#32 amount = .count 0#32 := by
  simp [incRefN, Nat.not_lt.mpr inline, sticky]

theorem inc_plain (rc : BitVec 32) (amount : Nat)
    (inline : amount ≤ incMax) (plain : singleThreaded rc) :
    incRefN rc amount = .count (rc + BitVec.ofNat 32 amount) := by
  simp only [incRefN, Nat.not_lt.mpr inline, ite_false,
    show 0 < rc.toNat ∧ rc.toNat < 2^31 from plain, and_self, ite_true]

theorem inc_frozen (rc : BitVec 32) (amount : Nat) (inline : amount ≤ incMax)
    (negative : 2^31 ≤ rc.toNat) (frozen : rc.toNat ≤ sticky.toNat) :
    incRefN rc amount = .count rc := by
  have notPlain : ¬ (0 < rc.toNat ∧ rc.toNat < 2^31) := by omega
  simp [incRefN, Nat.not_lt.mpr inline, notPlain, Nat.not_lt.mpr frozen]

theorem inc_shared (rc : BitVec 32) (amount : Nat) (inline : amount ≤ incMax)
    (shared : unstuckMT rc) : incRefN rc amount = .atomicSubtract amount := by
  have negative : 2^31 ≤ rc.toNat := by
    have : 0x90000000 < rc.toNat := shared
    omega
  have notPlain : ¬ (0 < rc.toNat ∧ rc.toNat < 2^31) := by omega
  simp only [incRefN, Nat.not_lt.mpr inline, notPlain,
    show sticky.toNat < rc.toNat from shared, ite_false, ite_true]

theorem inc_huge (rc : BitVec 32) (amount : Nat) (large : incMax < amount) :
    incRefN rc amount = .huge amount := by simp [incRefN, large]

theorem dec_plain (rc : BitVec 32) (nonlast : 1 < rc.toNat ∧ rc.toNat < 2^31) :
    decRef rc = .count (rc - 1#32) := by simp [decRef, nonlast]

theorem dec_persistent : decRef 0#32 = .count 0#32 := by decide
theorem dec_last : decRef 1#32 = .cold := by decide
theorem dec_two : decRef 2#32 = .count 1#32 := by decide

theorem dec_negative (rc : BitVec 32) (negative : 2^31 ≤ rc.toNat) :
    decRef rc = .cold := by
  have notPlain : ¬ (1 < rc.toNat ∧ rc.toNat < 2^31) := by omega
  have nonzero : rc ≠ 0#32 := by
    intro zero
    rw [zero] at negative
    simp at negative
  simp [decRef, notPlain, nonzero]

/-- The first positive overflow enters the frozen band in 4.35. -/
theorem plain_overflow_sticks :
    incRefN 0x7fffffff#32 1 = .count 0x80000000#32 ∧
    ¬ unstuckMT 0x80000000#32 ∧ neverFreed 0x80000000#32 := by
  simp [incRefN, incMax, unstuckMT, neverFreed, sticky, stickyDrop]

end CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Rep.RCSpec
