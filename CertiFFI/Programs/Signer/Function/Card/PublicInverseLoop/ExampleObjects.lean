/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Card.PublicInverseLoop.ExampleHeapDefs

public section
namespace CertiFFI.Programs.Signer.Function.Card.PublicInverseLoop.Example
open CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary
open CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Rep
set_option autoImplicit false
set_option maxRecDepth 5000
set_option maxHeartbeats 3000000

theorem cells (c : Cell (Fin 32 → BitVec 8)) (hc : c ∈ objects) :
    c.Related incoming (machOf initial reading) := by
  simp only [objects, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl <;>
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first
    | exact Eq.refl _
    | unfold LiveObject.WellFormed; decide +kernel
    | simp only [Cell.CountsRelated, objectAt, Bool.false_eq_true, ↓reduceIte]; decide +kernel
    | rfl

private theorem at_root (r : Fin 31) (i : Nat) (a : BitVec 64) (b : Bool) (mode : RootMode)
    (hc : objectAt i a b ∈ objects) (hr : initial.regs.gpr[r] = a)
    (hm : mode = .owned ∨ mode = .borrowed) :
    RootRelated objects (root r i mode) (machOf initial reading) := by
  refine ⟨objectAt i a b, hc, rfl, hr, ?_⟩
  cases b <;> exact hm

theorem roots (r : Root) (hr : r ∈ incoming) : RootRelated objects r (machOf initial reading) := by
  simp only [incoming, retained, List.cons_append, List.nil_append, List.mem_cons,
    List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact at_root _ _ 0x10000 false _ (by simp [objects]) rfl (by decide)
  · exact at_root _ _ 0x10040 false _ (by simp [objects]) rfl (by decide)
  · exact at_root _ _ 0x10080 false _ (by simp [objects]) rfl (by decide)
  · exact at_root _ _ 0x10000 false _ (by simp [objects]) rfl (by decide)
  · exact at_root _ _ (BitVec.ofNat 64 x5Off) true _ (by simp [objects]) rfl (by decide)
  · exact at_root _ _ (BitVec.ofNat 64 x6Off) true _ (by simp [objects]) rfl (by decide)
  · exact at_root _ _ 0x10000 false _ (by simp [objects]) rfl (by decide)
  · exact at_root _ _ 0x10040 false _ (by simp [objects]) rfl (by decide)
  · exact at_root _ _ 0x10080 false _ (by simp [objects]) rfl (by decide)

end CertiFFI.Programs.Signer.Function.Card.PublicInverseLoop.Example
