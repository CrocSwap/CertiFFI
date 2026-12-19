/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Evidence.Release.Function.IsCanonical.SegB.Trajectory
/-!
# `Release.Function.IsCanonical.SegB.GAt`: the register values segment B's steps read

`gK_R`: register `R` at the start of trace step `K` (`Ent.gAt`).
-/
@[expose] public section
namespace CertiFFI.Programs.Signer.Function.Evidence.Release.Function.IsCanonical.SegB

namespace Ent
variable (e : Ent)

theorem g0_0 : (e.gAt 0)[0] = e.g0[0] := by
  rfl

theorem g1_0 : (e.gAt 1)[0] = e.g0[0] := by
  simp only [gAt, stepG] <;> simp

theorem g2_0 : (e.gAt 2)[0] = e.g0[0] := by
  simp only [gAt, stepG] <;> simp

theorem g3_0 : (e.gAt 3)[0] = e.g0[0] := by
  simp only [gAt, stepG] <;> simp

theorem g4_0 : (e.gAt 4)[0] = e.g0[0] := by
  simp only [gAt, stepG] <;> simp

theorem g5_0 : (e.gAt 5)[0] = e.g0[0] := by
  simp only [gAt, stepG] <;> simp

theorem g6_0 : (e.gAt 6)[0] = e.g0[0] := by
  simp only [gAt, stepG] <;> simp

theorem g7_0 : (e.gAt 7)[0] = e.g0[0] := by
  simp only [gAt, stepG] <;> simp

theorem g8_0 : (e.gAt 8)[0] = e.g0[0] := by
  simp only [gAt, stepG] <;> simp

theorem g9_0 : (e.gAt 9)[0] = e.g0[0] := by
  simp only [gAt, stepG] <;> simp

theorem g3_10 : (e.gAt 3)[10] = e.pg := by
  simp only [gAt, stepG] <;> simp

theorem g7_10 : (e.gAt 7)[10] = e.got := by
  simp only [gAt, stepG] <;> simp

theorem g6_8 : (e.gAt 6)[8] = 1#64 := by
  simp only [gAt, stepG] <;> simp

theorem g6_9 : (e.gAt 6)[9] = BitVec.setWidth 64 e.h := by
  simp only [gAt, stepG] <;> simp

theorem g8_20 : (e.gAt 8)[20] = e.g0[20] := by
  simp only [gAt, stepG] <;> simp

theorem g8_21 : (e.gAt 8)[21] = e.g0[21] := by
  simp only [gAt, stepG] <;> simp

theorem g8_22 : (e.gAt 8)[22] = e.g0[22] := by
  simp only [gAt, stepG] <;> simp

theorem g8_23 : (e.gAt 8)[23] = e.g0[23] := by
  simp only [gAt, stepG] <;> simp

theorem g8_29 : (e.gAt 8)[29] = e.g0[29] := by
  simp only [gAt, stepG] <;> simp

theorem g8_30 : (e.gAt 8)[30] = e.g0[30] := by
  simp only [gAt, stepG] <;> simp

theorem g9_20 : (e.gAt 9)[20] = e.g0[20] := by
  simp only [gAt, stepG] <;> simp

theorem g9_21 : (e.gAt 9)[21] = e.g0[21] := by
  simp only [gAt, stepG] <;> simp

theorem g9_22 : (e.gAt 9)[22] = e.g0[22] := by
  simp only [gAt, stepG] <;> simp

theorem g9_23 : (e.gAt 9)[23] = e.g0[23] := by
  simp only [gAt, stepG] <;> simp

theorem g9_29 : (e.gAt 9)[29] = e.g0[29] := by
  simp only [gAt, stepG] <;> simp

theorem g9_30 : (e.gAt 9)[30] = e.g0[30] := by
  simp only [gAt, stepG] <;> simp

theorem g9_1 : (e.gAt 9)[1] = e.nv := by
  simp only [gAt, stepG] <;> simp

theorem g9_19 : (e.gAt 9)[19] = e.g0[0] := by
  simp only [gAt, stepG] <;> simp

end Ent

end CertiFFI.Programs.Signer.Function.Evidence.Release.Function.IsCanonical.SegB
