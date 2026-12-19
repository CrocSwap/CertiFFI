/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Rep.HeaderWordDefs
public import CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Rep.Base
/-!
# `CalleeSummary.Rep.HeaderWord`

Ported from lean-runtime cfc6ef4c `Header/Word.lean` (D2309).
-/
public section

namespace CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Rep
set_option autoImplicit true
universe u
namespace Header

theorem word_slices (header : Header) :
    BitVec.extractLsb' 0 32 header.word = header.rc ∧
      BitVec.extractLsb' 32 16 header.word = header.size ∧
      BitVec.extractLsb' 48 8 header.word = header.other ∧
      BitVec.extractLsb' 56 8 header.word = header.tag := by
  unfold word
  refine ⟨?_, ?_, ?_, ?_⟩ <;> apply BitVec.eq_of_getLsbD_eq <;> intro i hi <;>
    simp only [BitVec.getLsbD_extractLsb', BitVec.append_eq, BitVec.getLsbD_append, hi, decide_true,
        Bool.true_and] <;>
    (repeat' split) <;> first | rfl | omega | (congr 1; omega)

theorem read_of_word (base : BitVec 64) (state : Mach) (_bounds : base.toNat + 8 ≤ 2^64)
    (header : Header) (same : readLE state.mem base 8 = header.word) :
    Header.read base state = header := by
  have sl := fun (count offset : Nat) (h : offset + count ≤ 8) =>
    readLE_slice state.mem 8 count offset base h
  have rc := sl 4 0 (by decide)
  have size := sl 2 4 (by decide)
  have other := sl 1 6 (by decide)
  have tag := sl 1 7 (by decide)
  simp only [same, Nat.reduceMul, Nat.zero_mul] at rc size other tag
  rw [(word_slices header).1] at rc
  rw [(word_slices header).2.1] at size
  rw [(word_slices header).2.2.1] at other
  rw [(word_slices header).2.2.2] at tag
  have rc' : readLE state.mem base 4 = header.rc := by simpa using rc
  cases header
  simp only [Header.read, rc', size, other, tag]

end Header
end CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Rep
