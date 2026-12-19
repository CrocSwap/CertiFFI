/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Card.PublicInverseLoop.ExampleDefs
public import CertiFFI.Card.Tests.State.W11.Ram
public import CertiFFI.Card.Rules.Release.Export.CalleeSummary.Defs

public section
namespace CertiFFI.Programs.Signer.Function.Card.PublicInverseLoop.Example
open IsaWitness.Std IsaWitness.Std.Leak IsaWitness.Std.Translate IsaWitness.Std.UserView
open IsaWitness.ModelIface.Model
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
    initial.mem.get? x = if x ∈ ram then some (byte x) else none := by
  unfold initial
  dsimp only
  rw [lookup_aux, Std.ExtHashMap.get?_eq_getElem?, Std.ExtHashMap.getElem?_empty]

theorem in_ram (x : Nat) : x ∈ ram ↔ x < 16384 ∨ x / 4096 ∈ pages := by
  simp only [ram, List.mem_append, List.mem_range, List.mem_flatMap, List.mem_map]
  constructor
  · rintro (h | ⟨p, hp, i, hi, rfl⟩)
    · exact .inl h
    · exact .inr (by rwa [show (p * 4096 + i) / 4096 = p by omega])
  · rintro (h | h)
    · exact .inl h
    · exact .inr ⟨_, h, x % 4096, by omega, by omega⟩

theorem mem : memOf initial = byte := by
  funext x
  change initial.mem.getD x 0 = _
  simp only [Std.ExtHashMap.getD_eq_getD_getElem?, ← Std.ExtHashMap.get?_eq_getElem?, lookup]
  split
  · rfl
  · rename_i h
    rw [in_ram] at h
    change 0#8 = byte x
    simp only [pages, List.mem_cons, List.not_mem_nil, or_false, entryOff, returnOff,
      x6Off] at h
    unfold byte
    repeat' split
    all_goals first | (simp only [entryOff, returnOff, wordCount, x6Off, x5Off] at *; omega) | omega | rfl

end CertiFFI.Programs.Signer.Function.Card.PublicInverseLoop.Example
