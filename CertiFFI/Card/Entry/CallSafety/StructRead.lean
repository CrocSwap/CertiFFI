/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Entry.CallSafety.AccessWindow
public import CertiFFI.Card.Entry.CallSafety.StructClaim
public import CertiFFI.Card.Entry.CallSafety.TransferOps
public import CertiFFI.Card.Entry.CallSafety.Saved
public import CertiFFI.Card.Interrupt.SpanAt
public import CertiFFI.Card.Walk.Pair32.LdpW

/-! From a struct that the caller supplies to the facts that a load needs: the place, the permission and the value. -/
@[expose] public noncomputable section
namespace CertiFFI.Card.Entry.CallSafety.Claim
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep
open CertiFFI.Card.Interrupt
open CertiFFI.Card.Rules.Release.Export
open IsaWitness.Std IsaWitness.Std.Cycle
set_option autoImplicit false

variable {b : Block} {s : State} {x : Contents b.parts}

/-- Permission and value of a load of `n` bytes at offset `off`. -/
theorem BlockGiven.load (h : BlockGiven b s x) {off n : Nat} {d : BitVec (n * 8)} (fit : off + n ≤ b.size)
    (view : Versions.wordView (memory s) (arg 64 s b.reg + BitVec.ofNat 64 off) n d) :
    ReadOK s (memory s) (arg 64 s b.reg + BitVec.ofNat 64 off) n d :=
  (h.read.sub off n fit).readOK view

/-- The load lies in the struct and is aligned to `a`. -/
theorem BlockGiven.span (h : BlockGiven b s x) {P : BitVec 64 → Prop}
    (inside : ∀ p, bytes (arg 64 s b.reg) b.size p → P p) {off n a : Nat}
    (fit : off + n ≤ b.size) (whole : a ∣ b.align) (place : a ∣ off) :
    SpanAt P (arg 64 s b.reg + BitVec.ofNat 64 off) n a := by
  have low := h.read.low
  have sum : (arg 64 s b.reg + BitVec.ofNat 64 off).toNat = (arg 64 s b.reg).toNat + off := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  refine ⟨by rw [sum]; omega, ?_, fun j hj => inside _ ⟨off + j, by omega, ?_⟩⟩
  · rw [sum]
    exact Nat.mod_eq_zero_of_dvd
      (Nat.dvd_add (Nat.dvd_trans whole (Nat.dvd_of_mod_eq_zero h.aligned)) place)
  · rw [BitVec.add_assoc, ← BitVec.ofNat_add]

/-- A part of a field: `n` bytes, `k` bytes behind its start. -/
theorem part {V : Bytes} {p : BitVec 64} {off size : Nat} {d : BitVec (size * 8)}
    (h : Versions.wordView V (p + BitVec.ofNat 64 off) size d) (k n : Nat) (fit : k + n ≤ size) :
    Versions.wordView V (p + BitVec.ofNat 64 (off + k)) n (d.extractLsb' (8 * k) (n * 8)) := by
  have lane := Versions.wordView.lane h k n fit
  rwa [BitVec.add_assoc, ← BitVec.ofNat_add] at lane

/-- Two neighbours of 4 bytes, as LDP reads them into W registers. -/
theorem pairW {V : Bytes} {p : BitVec 64} {off : Nat} {lo hi : BitVec 32}
    (l : Versions.wordView V (p + BitVec.ofNat 64 off) 4 lo)
    (h : Versions.wordView V (p + BitVec.ofNat 64 (off + 4)) 4 hi) :
    Versions.wordView V (p + BitVec.ofNat 64 off) 8 (Pair32.pair8 lo hi) := by
  rw [BitVec.ofNat_add, ← BitVec.add_assoc] at h
  have split (z : BitVec 64) (at' j : Nat) (hj : j < 4) :
      (z.extractLsb' (8 * at') 32).extractLsb' (8 * j) 8 = z.extractLsb' (8 * (at' + j)) 8 := by
    apply BitVec.eq_of_getLsbD_eq
    intro k hk
    simp only [BitVec.getLsbD_extractLsb', show 8 * j + k < 32 by omega,
      decide_true, Bool.true_and, Nat.mul_add, Nat.add_assoc]
  have first : (Pair32.pair8 lo hi).extractLsb' 0 32 = lo := BitVec.extractLsb'_append_eq_right
  have second : (Pair32.pair8 lo hi).extractLsb' 32 32 = hi := BitVec.extractLsb'_append_eq_left
  intro j hj
  change V _ = some ((Pair32.pair8 lo hi).extractLsb' (8 * j) 8)
  by_cases low : j < 4
  · have e := split (Pair32.pair8 lo hi) 0 j low
    rw [Nat.mul_zero, first, Nat.zero_add] at e
    rw [← e]; exact l j low
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (show 4 ≤ j by omega)
    rw [← split _ 4 k (by omega), BitVec.ofNat_add, ← BitVec.add_assoc]
    change _ = some (((Pair32.pair8 lo hi).extractLsb' 32 32).extractLsb' (8 * k) 8)
    rw [second]; exact h k (by omega)

/-- Two neighbours of 8 bytes, as LDP reads them into X registers. -/
theorem pairX {V : Bytes} {p : BitVec 64} {off : Nat} {lo hi : BitVec 64}
    (l : Versions.wordView V (p + BitVec.ofNat 64 off) 8 lo)
    (h : Versions.wordView V (p + BitVec.ofNat 64 (off + 8)) 8 hi) :
    Versions.wordView V (p + BitVec.ofNat 64 off) 16 (IsaWitness.Release.Export.SvebM1b.pair16 lo hi) := by
  rw [BitVec.ofNat_add, ← BitVec.add_assoc] at h
  exact Saved.Spill.pair l h

end CertiFFI.Card.Entry.CallSafety.Claim
end
