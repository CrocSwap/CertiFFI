/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Evidence.Release.Function.IsCanonical.Trajectory
/-!
# `Release.Function.IsCanonical.GAt`: the register values the early exit's steps read (D2496 Ph1)

`gK_R`: register `R` at the start of trace step `K` (`Ent.gAt`), and `g15_hi`: the callee-saved
registers and `X30` at the return are the entry's.
-/
@[expose] public section
namespace CertiFFI.Programs.Signer.Function.Evidence.Release.Function.IsCanonical

namespace Ent
variable (e : Ent)

theorem g0_0 : (e.gAt 0)[0] = e.g0[0] := by
  rfl

theorem g1_0 : (e.gAt 1)[0] = e.g0[0] := by
  simp only [gAt, stepG, Vector.getElem_setIfInBounds] <;> simp

theorem g2_0 : (e.gAt 2)[0] = e.g0[0] := by
  simp only [gAt, stepG, Vector.getElem_setIfInBounds] <;> simp

theorem g6_0 : (e.gAt 6)[0] = e.g0[0] := by
  simp only [gAt, stepG, Vector.getElem_setIfInBounds] <;> simp

theorem g3_8 : (e.gAt 3)[8] = e.l0 := by
  simp only [gAt, stepG, Vector.getElem_setIfInBounds] <;> simp

theorem g3_9 : (e.gAt 3)[9] = e.l1 := by
  simp only [gAt, stepG, Vector.getElem_setIfInBounds] <;> simp

theorem g4_10 : (e.gAt 4)[10] = e.l2 := by
  simp only [gAt, stepG, Vector.getElem_setIfInBounds] <;> simp

theorem g4_11 : (e.gAt 4)[11] = e.l3 := by
  simp only [gAt, stepG, Vector.getElem_setIfInBounds] <;> simp

theorem g5_15 : (e.gAt 5)[15] = e.o01 := by
  simp only [gAt, stepG, Vector.getElem_setIfInBounds] <;> simp

theorem g5_16 : (e.gAt 5)[16] = e.o23 := by
  simp only [gAt, stepG, Vector.getElem_setIfInBounds] <;> simp

theorem g7_12 : (e.gAt 7)[12] = e.l4 := by
  simp only [gAt, stepG, Vector.getElem_setIfInBounds] <;> simp

theorem g7_13 : (e.gAt 7)[13] = e.l5 := by
  simp only [gAt, stepG, Vector.getElem_setIfInBounds] <;> simp

theorem g8_17 : (e.gAt 8)[17] = e.o45 := by
  simp only [gAt, stepG, Vector.getElem_setIfInBounds] <;> simp

theorem g8_14 : (e.gAt 8)[14] = e.l6 := by
  simp only [gAt, stepG, Vector.getElem_setIfInBounds] <;> simp

theorem g9_16 : (e.gAt 9)[16] = e.o03 := by
  simp only [gAt, stepG, Vector.getElem_setIfInBounds] <;> simp

theorem g9_17 : (e.gAt 9)[17] = e.o46 := by
  simp only [gAt, stepG, Vector.getElem_setIfInBounds] <;> simp

theorem g10_16 : (e.gAt 10)[16] = e.o06 := by
  simp only [gAt, stepG, Vector.getElem_setIfInBounds] <;> simp

theorem g10_15 : (e.gAt 10)[15] = e.l7 := by
  simp only [gAt, stepG, Vector.getElem_setIfInBounds] <;> simp

theorem g11_16 : (e.gAt 11)[16] = e.oAll := by
  simp only [gAt, stepG, Vector.getElem_setIfInBounds] <;> simp

theorem g14_30 : (e.gAt 14)[30] = e.g0[30] := by
  simp only [gAt, stepG, Vector.getElem_setIfInBounds] <;> simp

theorem g15_0 : (e.gAt 15)[0] = 0#64 := by
  simp only [gAt, stepG, Vector.getElem_setIfInBounds] <;> simp

theorem g15_hi (i : Nat) (h1 : 19 ≤ i) (h2 : i < 31) : (e.gAt 15)[i] = e.g0[i] := by
  simp only [gAt, stepG, Vector.getElem_setIfInBounds]
  have h0 : 0 ≠ i := by omega
  have h8 : 8 ≠ i := by omega
  have h9 : 9 ≠ i := by omega
  have h10 : 10 ≠ i := by omega
  have h11 : 11 ≠ i := by omega
  have h12 : 12 ≠ i := by omega
  have h13 : 13 ≠ i := by omega
  have h14 : 14 ≠ i := by omega
  have h15 : 15 ≠ i := by omega
  have h16 : 16 ≠ i := by omega
  have h17 : 17 ≠ i := by omega
  simp_all

end Ent

end CertiFFI.Programs.Signer.Function.Evidence.Release.Function.IsCanonical
