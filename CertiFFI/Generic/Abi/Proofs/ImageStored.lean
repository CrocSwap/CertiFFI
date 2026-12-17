/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Generic.Abi.Defs.ImageStored
/-!
# `imageStored` returns each segment's bytes (ImageAtLaunch witness, boss 00:41Z)

`imageStored_seg`: for pairwise-disjoint segments that fit below `2 ^ 64`, the content at
`base + (off + j)` for `j < memsz` is the segment's file byte (`j < filesz`) or zero. Any `base`:
`(base + x) - base = x` in `BitVec 64`, so no wrap side condition.
-/
@[expose] public section
set_option autoImplicit false
namespace CertiFFI.Generic.Abi

private theorem find_hit {α : Type} {o : Nat} {seg : SegOf α} :
    ∀ segs : List (SegOf α), SegsDisjoint segs → seg ∈ segs → segHit o seg = true →
      segs.find? (segHit o) = some seg
  | [], _, hs, _ => by simp at hs
  | a :: t, hD, hs, hh => by
    have hD' : (∀ b ∈ t, SegDisjoint a b) ∧ SegsDisjoint t := List.pairwise_cons.mp hD
    rcases List.mem_cons.mp hs with rfl | ht
    · simp [List.find?, hh]
    · have ha : segHit o a = false := by
        have hab := hD'.1 seg ht
        unfold segHit at hh ⊢
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hh
        unfold SegDisjoint at hab
        simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]
        omega
      simp only [List.find?, ha]
      exact find_hit t hD'.2 ht hh

/-- **The stored content of a segment byte.** -/
theorem imageStored_seg {α : Type} (byteAt : α → Nat → Option (BitVec 8)) (base : BitVec 64)
    (segs : List (SegOf α)) (hD : SegsDisjoint segs) (hF : SegsFit segs) {seg : SegOf α}
    (hs : seg ∈ segs)
    {j : Nat} (hj : j < seg.2.2.1) :
    imageStored byteAt base segs (base + BitVec.ofNat 64 (seg.1 + j)) =
      if j < seg.2.1 then byteAt seg.2.2.2 j else some 0 := by
  have hfit := hF seg hs
  have ho : ((base + BitVec.ofNat 64 (seg.1 + j)) - base).toNat = seg.1 + j := by
    rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (by omega)
  have hh : segHit (seg.1 + j) seg = true := by
    unfold segHit; simp only [Bool.and_eq_true, decide_eq_true_eq]; omega
  unfold imageStored
  simp only [ho, find_hit segs hD hs hh, Nat.add_sub_cancel_left]

/-- The stored content is base-relative: the content at `base + v` is the content at `v` for
base 0. -/
theorem imageStored_shift {α : Type} (byteAt : α → Nat → Option (BitVec 8)) (base v : BitVec 64)
    (segs : List (SegOf α)) :
    imageStored byteAt base segs (base + v) = imageStored byteAt 0 segs v := by
  have h : base + v - base = v - 0 := by
    rw [BitVec.add_comm, BitVec.add_sub_cancel]; exact (BitVec.sub_zero v).symm
  simp only [imageStored, h]

end CertiFFI.Generic.Abi
