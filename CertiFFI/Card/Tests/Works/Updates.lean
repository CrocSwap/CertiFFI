/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Entry.CallSafety.WorksRules

/-! A store into a part of one element: the third case of `Updated`, on an example. -/
@[expose] public noncomputable section
open CertiFFI.Card.Entry.CallSafety CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep
open CertiFFI.Card.Walk.CalleeFrame CertiFFI.Card.Rules.Release.Export
open IsaWitness.Std IsaWitness.Std.Cycle
set_option autoImplicit false
namespace CertiFFI.Card.Entry.CallSafety.Claim.Memory
variable {V U : Bytes}
/-! ## Test of case 3: one byte of a word with bit fields
`struct { uint32_t n; uint32_t kind : 8, tag : 8, rest : 16; }`, `s->tag = v;` is `strb w1, [x0, #5]`. -/
namespace PartTest
abbrev parts : List Part := [⟨0, 4, 1, []⟩, ⟨4, 4, 1, []⟩]
/-- `x` above `y`. Under its own name, because the library and the machine model both have a `++` for numbers. -/
def glue {n m : Nat} (x : BitVec n) (y : BitVec m) : BitVec (n + m) := BitVec.append x y
theorem append_bit {n m : Nat} (x : BitVec n) (y : BitVec m) (i : Nat) :
    (glue x y).getLsbD i = if i < m then y.getLsbD i else x.getLsbD (i - m) := BitVec.getLsbD_append
/-- The word with its byte 1 replaced: what the author writes. -/
def withTag (w : BitVec 32) (v : BitVec 8) : BitVec 32 :=
  glue (glue (w.extractLsb' 16 16) v) (w.extractLsb' 0 8)
theorem withTag_example : withTag 0x11223344 0xAA = 0x1122AA44 := by decide +kernel
theorem tag_new (w : BitVec 32) (v : BitVec 8) : (withTag w v).extractLsb' 8 8 = v := by
  unfold withTag
  ext b hb
  simp [BitVec.getElem_extractLsb', append_bit, show ¬ 8 + b < 8 by omega, hb]
theorem tag_others (w : BitVec 32) (v : BitVec 8) : ∀ j < 4, j < 1 ∨ 1 + 1 ≤ j →
    (withTag w v).extractLsb' (8 * j) 8 = w.extractLsb' (8 * j) 8 := by
  intro j hj away
  unfold withTag
  ext b hb
  rcases (show j = 0 ∨ j = 2 ∨ j = 3 by omega) with rfl | rfl | rfl
  · simp [BitVec.getElem_extractLsb', append_bit, hb]
  · simp [BitVec.getElem_extractLsb', append_bit, show ¬ 16 + b < 8 by omega, show ¬ 16 + b - 8 < 8 by omega,
      show 16 + b - 8 - 8 < 16 by omega, show 16 + (16 + b - 8 - 8) = 16 + b by omega]
  · simp [BitVec.getElem_extractLsb', append_bit, show ¬ 24 + b < 8 by omega, show ¬ 24 + b - 8 < 8 by omega,
      show 24 + b - 8 - 8 < 16 by omega, show 16 + (24 + b - 8 - 8) = 24 + b by omega]
theorem updated (n w : BitVec 32) (v : BitVec 8) :
    Updated (4 + 1) 1 v parts (#v[n], #v[w], ()) (#v[n], #v[withTag w v], ()) := by
  refine Updated.miss (by decide) (Updated.part (by decide) ?_ (tag_others w v) trivial)
  intro j hj
  obtain rfl : j = 0 := Nat.lt_one_iff.mp hj
  exact (tag_new w v).trans (extract_all v).symm
/-- And so the whole struct after the store, from its contents before. -/
theorem stored {base : BitVec 64} {n w : BitVec 32} {v : BitVec 8} (old : Holds V base parts (#v[n], #v[w], ()))
    (eff : Versions.Effect V U (base + BitVec.ofNat 64 (4 + 1)) 1) (new : Versions.wordView U (base + BitVec.ofNat 64 (4 + 1)) 1 v) :
    Holds U base parts (#v[n], #v[withTag w v], ()) :=
  Holds.store eff new (size := 8) (by decide) (by decide) parts _ _ (by decide) old (updated n w v)
end PartTest

end CertiFFI.Card.Entry.CallSafety.Claim.Memory
end
