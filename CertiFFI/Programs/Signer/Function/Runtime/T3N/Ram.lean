/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Runtime.T3N.Launch
/-!
# `T3N.Ram`: memory lookups at the xN launch state (D2469 T3, piece N2)

The W11L `Ram` lemmas, ported to `T3N.launch`:
- `lookup`: the physical memory is `byte` on `ram` and empty elsewhere;
- `mem`: `memOf launch = byte`, since `byte` is zero off `ram`;
- `backed`: the table pages and the code page are backed, non-MMIO RAM.
-/
@[expose] public noncomputable section
open Sail ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Translate
open IsaWitness.Std.Leak IsaWitness.Std.UserView IsaWitness.Std.Release
open IsaWitness.ModelIface.Step.Leak.L3A.Mapped
namespace CertiFFI.Programs.Signer.Runtime.T3N
set_option autoImplicit false

private theorem lookup_aux (x : Nat) (l : List Nat) (m : Std.ExtHashMap Nat (BitVec 8)) :
    (l.foldl (fun a j => a.insert j (byte j)) m).get? x =
      if x ∈ l then some (byte x) else m.get? x := by
  revert m
  induction l with
  | nil => intro m; simp
  | cons a l ih =>
    intro m
    simp only [List.foldl_cons, ih, List.mem_cons]
    by_cases h : a = x
    · subst a; simp [Std.ExtHashMap.get?_eq_getElem?]
    · simp [Std.ExtHashMap.get?_eq_getElem?, Std.ExtHashMap.getElem?_insert, h, Ne.symm h]

theorem lookup (x : Nat) :
    launch.mem.get? x = if x ∈ ram then some (byte x) else none := by
  unfold launch
  dsimp only
  rw [lookup_aux, Std.ExtHashMap.get?_eq_getElem?, Std.ExtHashMap.getElem?_empty]

theorem in_ram (x : Nat) : x ∈ ram ↔ x < 0x4000 ∨ (0x20000 ≤ x ∧ x < 0x21000) := by
  simp only [ram, List.mem_append, List.mem_range, List.mem_map]
  constructor
  · rintro (h | ⟨i, hi, rfl⟩) <;> omega
  · rintro (h | h)
    · exact .inl h
    · exact .inr ⟨x - 0x20000, by omega, by omega⟩

/-- Off `ram`, `byte` is zero: no table slot (all below `0x4000`) and not the code page. -/
theorem byte_off (x : Nat) (h : ¬ (x < 0x4000 ∨ (0x20000 ≤ x ∧ x < 0x21000))) : byte x = 0#8 := by
  unfold byte
  have hf : tableSlots.find? (fun (a, _) => a ≤ x ∧ x < a + 8) = none := by
    rw [List.find?_eq_none]
    intro y hy
    simp only [tableSlots, List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with rfl | rfl | rfl | rfl <;> simp <;> omega
  simp only [hf]
  split
  · omega
  · rfl

theorem mem : memOf launch = byte := by
  funext x
  change launch.mem.getD x 0 = _
  simp only [Std.ExtHashMap.getD_eq_getD_getElem?, ← Std.ExtHashMap.get?_eq_getElem?, lookup]
  split
  · rfl
  · rename_i h
    rw [in_ram] at h
    exact (byte_off x h).symm

theorem backed (x : Nat) (h : x < 0x4000 ∨ (0x20000 ≤ x ∧ x < 0x21000)) :
    BackedRam launch x := by
  refine ⟨?_, ?_⟩
  · rw [lookup, ite_eq_left ((in_ram x).mpr h)]; rfl
  · unfold isMMIO
    have hx : x >>> 16 = 0 ∨ x >>> 16 = 2 := by rw [Nat.shiftRight_eq_div_pow]; omega
    rcases hx with hx | hx <;> rw [hx] <;> decide

end CertiFFI.Programs.Signer.Runtime.T3N
