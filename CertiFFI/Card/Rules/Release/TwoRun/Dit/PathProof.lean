/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Rules.Release.TwoRun.Dit.Path
import CertiFFI.Card.Rules.Release.Export.LineCert.LoopRun
public section
open Sail ArmFull IsaWitness.Std IsaWitness.Std.Cycle
namespace CertiFFI.Card.Rules.Release.TwoRun.Dit.Shim
open CertiFFI.Card.Rules.Std.Cycle
set_option autoImplicit false
variable {real : Type} [SailReal real] {inv : InventoryWitnesses} {img : Image}
  {s a b t : State} {p : Plan} {n : Nat}

theorem Path.run {ws} (h : Path real inv img ws s t) :
    RunG (UserCycle real inv) ws.length s t := by
  induction h with
  | nil => exact .zero _
  | cons hd _ _ ih => exact .succ hd.run ih

theorem Path.split {xs ys} (h : Path real inv img (xs ++ ys) s t) :
    ∃ u, Path real inv img xs s u ∧ Path real inv img ys u t := by
  induction xs generalizing s with
  | nil => exact ⟨s, .nil _, h⟩
  | cons x xs ih =>
    cases h with
    | cons hd pc tl =>
      obtain ⟨u, l, r⟩ := ih tl
      exact ⟨u, .cons hd (fun ne => pc (by simp [ne])) l, r⟩

theorem ShimCard.run (h : ShimCard real inv img p n s a b t) :
    RunG (UserCycle real inv) (p.pre.length + n + p.post.length) s t :=
  CertiFFI.Card.Rules.Release.Export.LineCert.runG_append
    (CertiFFI.Card.Rules.Release.Export.LineCert.runG_append h.prologue.run h.body) h.epilogue.run

theorem erase_iff (i : Fin 19) : i ∈ p.erase ↔ i ∉ p.outputs := by simp [Plan.erase]

theorem slots_iff (i : Nat) : i ∈ p.slots ↔ i ≤ p.scratch.val := by
  simp [Plan.slots, Nat.lt_succ_iff]

/-- The signed STP displacement is exactly -16*(i+1) bytes including
the extreme -512 case. -/
theorem pair_offset {i : Nat} (h : i ∈ p.slots) :
    ((zeroPair i).extractLsb' 15 7).toInt * 8 = -16 * ((i : Int)+1) := by
  have bound : i < 32 := Nat.lt_of_le_of_lt ((slots_iff i).mp h) p.scratch.isLt
  exact (by decide +kernel : ∀ j : Fin 32,
    ((zeroPair j.val).extractLsb' 15 7).toInt * 8 = -16 * ((j.val : Int)+1)) ⟨i, bound⟩

end CertiFFI.Card.Rules.Release.TwoRun.Dit.Shim
