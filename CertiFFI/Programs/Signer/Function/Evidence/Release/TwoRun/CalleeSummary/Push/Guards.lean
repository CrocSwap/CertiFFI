/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Evidence.Release.Export.CalleeSummary.Push.SpecX
/-!
# `Release.TwoRun.CalleeSummary.Push.Guards`: the push path guards (D2309 C1)

An exclusive entry target has header `rc = 1` (`rc_of_exclusive`, from `CountsRelated`), so
`Fast` implies the machine guard `FastX` (`fastX_of_fast`), and `FastX`, `NoRoom`, `SharedX`
cover every entry reading (`cover`).
-/
@[expose] public section
open IsaWitness.Std IsaWitness.ModelIface.Model IsaWitness.Std.Cycle
open CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Rep
open CertiFFI.Programs.Signer.Function.Evidence.Release.Export.CalleeSummary.Push
namespace CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.Push
open CertiFFI.Card.Rules.Release.TwoRun
open CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary
open CertiFFI.Card.Rules.Std.Cycle
set_option autoImplicit false

/-- An exclusive entry target has header `rc = 1`. -/
theorem rc_of_exclusive {heap : BHeap} {target : BCell} {rest : List BCell} {owner : Root}
    {tail : List Root} {value : List (BitVec 8)} {M : Mach} {sp : BitVec 64}
    (he : Entry heap target rest owner tail value M sp)
    (hx : target.Exclusive heap.geometry.roots) : rcOf target M = 1#32 := by
  obtain ⟨rel, cells, -, -, -, -, live, -⟩ := he
  have counts := (rel.cells target (by rw [cells]; exact List.mem_cons_self ..)).counts
  simp only [SArray.Cell.CountsRelated, live] at counts
  apply BitVec.eq_of_toNat_eq
  rw [show (1#32).toNat = 1 from rfl, ← hx.2.1]
  exact counts.1

/-- The fast guard implies the machine's. -/
theorem fastX_of_fast : ∀ heap target rest owner tail value M sp,
    Fast heap target rest owner tail value M sp → FastX heap target rest owner tail value M sp :=
  fun _ _ _ _ _ _ _ _ ⟨he, room, hx⟩ => ⟨he, room, rc_of_exclusive he hx⟩

/-- **The guards cover every entry reading.** -/
theorem cover {heap : BHeap} {target : BCell} {rest : List BCell} {owner : Root}
    {tail : List Root} {value : List (BitVec 8)} {M : Mach} {sp : BitVec 64}
    (he : Entry heap target rest owner tail value M sp) :
    FastX heap target rest owner tail value M sp ∨ NoRoom heap target rest owner tail value M sp ∨
      SharedX heap target rest owner tail value M sp := by
  by_cases hrc : rcOf target M = 1#32
  · by_cases room : target.size < target.spec.capacity
    · exact .inl ⟨he, room, hrc⟩
    · exact .inr (.inl ⟨he, by omega⟩)
  · exact .inr (.inr ⟨he, hrc⟩)

end CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.Push
