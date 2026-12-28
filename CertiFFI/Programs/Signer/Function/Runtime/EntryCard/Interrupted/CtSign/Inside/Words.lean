/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Runtime.SealWitness.Arch.Slots
import CertiFFI.Card.Rules.Release.TwoRun.TranslatePres

/-! A table word and its eight bytes in memory. -/

open IsaWitness.Release.TwoRun (testBit_readDesc_applyUpdate_hit)
@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Runtime.EntryCard.Interrupted.CtSign.Inside
open IsaWitness.Std IsaWitness.Std.Translate
open CertiFFI.Card.Rules.Release.TwoRun IsaWitness.Release.TwoRun
open CertiFFI.Programs.Signer.Runtime.Seal CertiFFI.Programs.Signer.Runtime.Seal.ArchWitness ProgramWitness
set_option autoImplicit false

private theorem extDesc {m n : PhysMem} {a : Nat} (h : ∀ i < 8, m (a + i) = n (a + i)) :
    readDesc m false a = readDesc n false a := by
  unfold readDesc
  rw [show List.range 8 = [0,1,2,3,4,5,6,7] from rfl]
  simp only [List.foldl_cons, List.foldl_nil, h 0 (by decide), h 1 (by decide),
    h 2 (by decide), h 3 (by decide), h 4 (by decide), h 5 (by decide),
    h 6 (by decide), h 7 (by decide)]

/-- Eight bytes in memory give the word. -/
theorem assemble (m : PhysMem) (a : Nat) (w : BitVec 64)
    (h : ∀ i < 8, m (a + i) = w.extractLsb' (8 * i) 8) : readDesc m false a = w := by
  let u : LeafUpdate := ⟨a, 0, w⟩
  refine Eq.trans (extDesc ?_) (testBit_readDesc_applyUpdate_hit false (initial .seal ∅) u)
  intro i hi
  exact (h i hi).trans (applyUpdate_memOf_hit (s := initial .seal ∅) (ee := false) (u := u) hi).symm

/-- The word of eight bytes. -/
def join (b : Nat → BitVec 8) : BitVec 64 :=
  (b 0).setWidth 64 ||| (b 1).setWidth 64 <<< 8 ||| (b 2).setWidth 64 <<< 16 |||
  (b 3).setWidth 64 <<< 24 ||| (b 4).setWidth 64 <<< 32 ||| (b 5).setWidth 64 <<< 40 |||
  (b 6).setWidth 64 <<< 48 ||| (b 7).setWidth 64 <<< 56

theorem join_byte (b : Nat → BitVec 8) : ∀ j < 8, b j = (join b).extractLsb' (8 * j) 8 := by
  intro j hj
  apply BitVec.eq_of_getLsbD_eq
  intro k hk
  have c : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 := by omega
  have d : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 := by omega
  rcases c with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases d with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [join]

/-- A byte of a table word. -/
theorem byteOfWord (m : PhysMem) (d i : Nat) (hi : i < 8) :
    m (d + i) = (readDesc m false d).extractLsb' (8 * i) 8 := by
  rw [assemble m d _ (join_byte fun j => m (d + j))]
  exact join_byte (fun j => m (d + j)) i hi
end CertiFFI.Programs.Signer.Runtime.EntryCard.Interrupted.CtSign.Inside
end
