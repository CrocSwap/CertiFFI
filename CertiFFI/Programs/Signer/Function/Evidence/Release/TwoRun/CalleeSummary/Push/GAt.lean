/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.Push.Inv
/-!
# `Release.TwoRun.CalleeSummary.Push.GAt`: register reads along the push trajectory (D2309 C1)

The GPRs each step reads, from `Ent.gAt` (`Vector.getElem_setIfInBounds` through the cumulative
writes), and the callee-saved registers and `X30` at the return (`gAt 19`).
-/
@[expose] public section
namespace CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.Push
open CertiFFI.Card.Rules.Release.Export
open IsaWitness.Release.Export
namespace Ent
variable (e : Ent)

theorem g4_1 : (e.gAt 4)[1] = e.g0[1] := by
  simp only [Ent.gAt, Ent.stepG, Vector.getElem_setIfInBounds]; simp
theorem g5_8 : (e.gAt 5)[8] = e.n := by
  simp only [Ent.gAt, Ent.stepG, Vector.getElem_setIfInBounds]; simp
theorem g6_8 : (e.gAt 6)[8] = e.n + 1#64 := by
  simp only [Ent.gAt, Ent.stepG, Vector.getElem_setIfInBounds]; simp
theorem g6_9 : (e.gAt 6)[9] = e.c := by
  simp only [Ent.gAt, Ent.stepG, Vector.getElem_setIfInBounds]; simp
theorem g9_8 : (e.gAt 9)[8] = e.rc.setWidth 64 := by
  simp only [Ent.gAt, Ent.stepG, Vector.getElem_setIfInBounds]; simp
theorem g12_0 : (e.gAt 12)[0] = e.a := by
  simp only [Ent.gAt, Ent.stepG, Vector.getElem_setIfInBounds]; simp
theorem g12_8 : (e.gAt 12)[8] = e.n := by
  simp only [Ent.gAt, Ent.stepG, Vector.getElem_setIfInBounds]; simp
theorem g13_8 : (e.gAt 13)[8] = e.n := by
  simp only [Ent.gAt, Ent.stepG, Vector.getElem_setIfInBounds]; simp
theorem g14_9 : (e.gAt 14)[9] = e.a + e.n := by
  simp only [Ent.gAt, Ent.stepG, Vector.getElem_setIfInBounds]; simp
theorem g14_19 : (e.gAt 14)[19] = (e.g0[1].setWidth 32).setWidth 64 := by
  simp only [Ent.gAt, Ent.stepG, Vector.getElem_setIfInBounds]; simp
theorem g15_0 : (e.gAt 15)[0] = e.a := by
  simp only [Ent.gAt, Ent.stepG, Vector.getElem_setIfInBounds]; simp
theorem g15_8 : (e.gAt 15)[8] = e.n + 1#64 := by
  simp only [Ent.gAt, Ent.stepG, Vector.getElem_setIfInBounds]; simp
theorem g3_0 : (e.gAt 3)[0] = e.a := by
  simp only [Ent.gAt, Ent.stepG, Vector.getElem_setIfInBounds]; simp
theorem g8_0 : (e.gAt 8)[0] = e.a := by
  simp only [Ent.gAt, Ent.stepG, Vector.getElem_setIfInBounds]; simp
theorem g11_0 : (e.gAt 11)[0] = e.a := by
  simp only [Ent.gAt, Ent.stepG, Vector.getElem_setIfInBounds]; simp
/-- At the return: `X0` is the object, `X19`-`X30` the entry's. -/
theorem g19_0 : (e.gAt 19)[0] = e.a := by
  simp only [Ent.gAt, Ent.stepG, Vector.getElem_setIfInBounds]; simp
theorem g19_hi (i : Nat) (h1 : 19 ≤ i) (h2 : i < 31) : (e.gAt 19)[i] = e.g0[i] := by
  simp only [Ent.gAt, Ent.stepG, Vector.getElem_setIfInBounds]
  rcases (by omega : i = 19 ∨ (20 ≤ i ∧ i ≤ 28) ∨ i = 29 ∨ i = 30) with rfl | ⟨h3, h4⟩ | rfl | rfl
  · simp
  · have : (30 = i) = False := by simp; omega
    have : (29 = i) = False := by simp; omega
    have : (19 = i) = False := by simp; omega
    have : (9 = i) = False := by simp; omega
    have : (8 = i) = False := by simp; omega
    simp_all
  · simp
  · simp

end Ent
end CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.Push
