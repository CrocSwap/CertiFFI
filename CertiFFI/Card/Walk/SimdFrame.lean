/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.TwoRunSimdBank

/-! What a call keeps of the vector registers. This is the calling convention, not the processor. -/
open IsaWitness.Std.Simd (Bank lane read)
@[expose] public noncomputable section
namespace CertiFFI.Card.Walk.Simd
open IsaWitness.Std
open Sail ArmFull
set_option autoImplicit false

/-- Base AAPCS64. At a call boundary only D8 through D15 must agree. -/
def Frame (v w : Bank) : Prop :=
  ∀ i : Fin 32, 8 ≤ i.val → i.val < 16 → lane 64 (w i) 0 = lane 64 (v i) 0

theorem Frame.refl (v : Bank) : Frame v v := fun _ _ _ => rfl

theorem Frame.trans {u v w : Bank} (a : Frame u v) (b : Frame v w) : Frame u w :=
  fun i l h => (b i l h).trans (a i l h)

theorem Frame.put {v w : Bank} (h : Frame v w) (r : BitVec 5) (x : BitVec 128)
    (saved : 8 ≤ r.toNat → r.toNat < 16 → lane 64 x 0 = lane 64 (read v r) 0) :
    Frame v (IsaWitness.Std.Simd.put w r x) := by
  intro i lo hi
  unfold IsaWitness.Std.Simd.put
  split
  · subst i; exact saved lo hi
  · exact h i lo hi

end CertiFFI.Card.Walk.Simd
end
