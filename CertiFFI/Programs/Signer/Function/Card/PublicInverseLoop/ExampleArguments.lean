/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Card.PublicInverseLoop.ExampleMirror
public import CertiFFI.Programs.Signer.Function.Card.PublicInverseLoop.ABIDefs

public section
namespace CertiFFI.Programs.Signer.Function.Card.PublicInverseLoop.Example
open CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary
open CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Rep
open CertiFFI.Programs.Signer.Function.Evidence.Release.Export.CalleeSummary
set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 3000000

private theorem owned_at (r : Fin 31) (i : Nat) (a : BitVec 64) (b : Bool) (mode : RootMode)
    (hr : root r i mode ∈ incoming) (hc : objectAt i a b ∈ objects)
    (ha : a.toNat % 8 = 0) : rooted heap r mode := by
  refine ⟨root r i mode, hr, rfl, rfl, objectAt i a b, hc, rfl, rfl, rfl, ha, ?_⟩
  cases b
  · exact ⟨_, .inl rfl⟩
  · exact ⟨_, .inr rfl⟩

theorem global_view : globals 0 initial := by
  intro i
  have at5 : Push.bytesOf' heap (0 + BitVec.ofNat 64 (x5Off + i.val)) := by
    refine .inl ⟨objectAt 3 (BitVec.ofNat 64 x5Off) true, by simp [heap, objects], ?_⟩
    simp [InRegion, objectAt, ctor, x5Off]; omega
  have at6 : Push.bytesOf' heap (0 + BitVec.ofNat 64 (x6Off + i.val)) := by
    refine .inl ⟨objectAt 4 (BitVec.ofNat 64 x6Off) true, by simp [heap, objects], ?_⟩
    simp [InRegion, objectAt, ctor, x6Off]; omega
  rw [heap_at.2.1 _ at5, heap_at.2.1 _ at6]
  exact (show ∀ j : Fin 40,
    some (reading (0 + BitVec.ofNat 64 (x5Off + j.val))) = x5Data[j.val]? ∧
    some (reading (0 + BitVec.ofNat 64 (x6Off + j.val))) = x6Data[j.val]? from by decide +kernel) i

theorem args : arguments 0 heap initial := by
  refine ⟨by decide +kernel, rfl, rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, global_view, ?_⟩
  · exact owned_at 1 0 0x10000 false .borrowed (by simp [incoming, retained]) (by simp [objects]) (by decide)
  · exact owned_at 2 1 0x10040 false .borrowed (by simp [incoming, retained]) (by simp [objects]) (by decide)
  · exact owned_at 3 2 0x10080 false .owned (by simp [incoming, retained]) (by simp [objects]) (by decide)
  · exact owned_at 4 0 0x10000 false .owned (by simp [incoming, retained]) (by simp [objects]) (by decide)
  · exact owned_at 5 3 (BitVec.ofNat 64 x5Off) true .owned (by simp [incoming, retained]) (by simp [objects]) (by decide)
  · exact owned_at 6 4 (BitVec.ofNat 64 x6Off) true .owned (by simp [incoming, retained]) (by simp [objects]) (by decide)
  · exact owned_at 19 0 0x10000 false .owned (by simp [incoming, retained]) (by simp [objects]) (by decide)
  · exact owned_at 21 1 0x10040 false .owned (by simp [incoming, retained]) (by simp [objects]) (by decide)
  · intro r hr
    simp only [heap, incoming, retained, List.cons_append, List.nil_append, List.mem_cons,
      List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [root, survivor] <;> decide
  · refine ⟨objectAt 1 0x10040 false, by simp [heap, objects], ⟨_,rfl⟩,
      ⟨root 21 1 .owned, by simp [heap, incoming, retained], rfl, rfl⟩, ?_, ?_⟩ <;> decide +kernel

end CertiFFI.Programs.Signer.Function.Card.PublicInverseLoop.Example
