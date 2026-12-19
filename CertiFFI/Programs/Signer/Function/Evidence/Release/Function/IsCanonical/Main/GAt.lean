/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Evidence.Release.Function.IsCanonical.Main.Trajectory
/-!
# `Release.Function.IsCanonical.Main.GAt`: the register values segment A's steps read

`gK_R`: register `R` at the start of trace step `K` (`Ent.gAt`).
-/
@[expose] public section
namespace CertiFFI.Programs.Signer.Function.Evidence.Release.Function.IsCanonical.Main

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

theorem g13_29 : (e.gAt 13)[29] = e.g0[29] := by
  simp only [gAt, stepG, Vector.getElem_setIfInBounds] <;> simp

theorem g13_30 : (e.gAt 13)[30] = e.g0[30] := by
  simp only [gAt, stepG, Vector.getElem_setIfInBounds] <;> simp

theorem g14_23 : (e.gAt 14)[23] = e.g0[23] := by
  simp only [gAt, stepG, Vector.getElem_setIfInBounds] <;> simp

theorem g15_22 : (e.gAt 15)[22] = e.g0[22] := by
  simp only [gAt, stepG, Vector.getElem_setIfInBounds] <;> simp

theorem g15_21 : (e.gAt 15)[21] = e.g0[21] := by
  simp only [gAt, stepG, Vector.getElem_setIfInBounds] <;> simp

theorem g16_20 : (e.gAt 16)[20] = e.g0[20] := by
  simp only [gAt, stepG, Vector.getElem_setIfInBounds] <;> simp

theorem g16_19 : (e.gAt 16)[19] = e.g0[19] := by
  simp only [gAt, stepG, Vector.getElem_setIfInBounds] <;> simp

theorem g19_8 : (e.gAt 19)[8] = e.l0 := by
  simp only [gAt, stepG, Vector.getElem_setIfInBounds] <;> simp

theorem g19_9 : (e.gAt 19)[9] = e.l1 := by
  simp only [gAt, stepG, Vector.getElem_setIfInBounds] <;> simp

theorem g20_10 : (e.gAt 20)[10] = e.l2 := by
  simp only [gAt, stepG, Vector.getElem_setIfInBounds] <;> simp

theorem g20_11 : (e.gAt 20)[11] = e.l3 := by
  simp only [gAt, stepG, Vector.getElem_setIfInBounds] <;> simp

theorem g21_12 : (e.gAt 21)[12] = e.l4 := by
  simp only [gAt, stepG, Vector.getElem_setIfInBounds] <;> simp

theorem g21_13 : (e.gAt 21)[13] = e.l5 := by
  simp only [gAt, stepG, Vector.getElem_setIfInBounds] <;> simp

theorem g22_14 : (e.gAt 22)[14] = e.l6 := by
  simp only [gAt, stepG, Vector.getElem_setIfInBounds] <;> simp

theorem g22_15 : (e.gAt 22)[15] = e.l7 := by
  simp only [gAt, stepG, Vector.getElem_setIfInBounds] <;> simp

theorem g23_0 : (e.gAt 23)[0] = 40#64 := by
  simp only [gAt, stepG, Vector.getElem_setIfInBounds] <;> simp

theorem g23_20 : (e.gAt 23)[20] = e.p0 := by
  simp only [gAt, stepG, Vector.getElem_setIfInBounds] <;> simp

theorem g23_21 : (e.gAt 23)[21] = e.p1 := by
  simp only [gAt, stepG, Vector.getElem_setIfInBounds] <;> simp

theorem g23_22 : (e.gAt 23)[22] = e.p2 := by
  simp only [gAt, stepG, Vector.getElem_setIfInBounds] <;> simp

theorem g23_23 : (e.gAt 23)[23] = e.p3 := by
  simp only [gAt, stepG, Vector.getElem_setIfInBounds] <;> simp

theorem g23_29 : (e.gAt 23)[29] = e.sp - 64#64 := by
  simp only [gAt, stepG, Vector.getElem_setIfInBounds] <;> simp

theorem g23_19 : (e.gAt 23)[19] = e.g0[19] := by
  simp only [gAt, stepG, Vector.getElem_setIfInBounds] <;> simp

theorem g23_30 : (e.gAt 23)[30] = e.g0[30] := by
  simp only [gAt, stepG, Vector.getElem_setIfInBounds] <;> simp

end Ent

end CertiFFI.Programs.Signer.Function.Evidence.Release.Function.IsCanonical.Main
