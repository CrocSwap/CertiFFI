/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.CTKernel.Gen.CtScCmovWalk
public import CertiFFI.Programs.Signer.Function.CTKernel.Scalar.HalfOutput

/-! Phase 2 joined proof for `ct_sc_cmov` (22 instructions, straight-line):
connects the D2907-generated `CtScCmovWalk.walk_run` directly to `Limbs4.cmov r a flag`
with full AAPCS64 callee-saved register, `SP_EL0`, and write-footprint preservation. -/

open IsaWitness.Release.Export.KitL1 (addSubImmU gprVec logicalImmG onGpr)
@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Function.CTKernel.Scalar.CtScCmov
open OSWitness.Machine OSWitness.Contract OSWitness.Linux OSWitness.Deploy
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Translate IsaWitness.Std.UserView
open IsaWitness.Forms.Impl.Forms
open IsaWitness.Forms.Impl.Forms.LoadStore
open IsaWitness.Forms.Impl.Forms.LogicalImm
open IsaWitness.Forms.Impl.Forms.LogicalShift
open IsaWitness.Forms.Impl.Forms.AddSubShift
open IsaWitness.Forms.Impl.Forms.AddSubImm
open IsaWitness.Release.Export.FormInventory (fullInventory)
open CertiFFI.Math.Limbs4
open CertiFFI.Card.Rules.Release.Export
open CertiFFI.Card.Walk
open CertiFFI.Card.Walk.Region
open CertiFFI.Programs.Signer.Function.CTKernel.Gen.CtScCmov
open CertiFFI.Programs.Signer.Function.CTKernel.Gen.CtScCmovWalk
open CertiFFI.Programs.Signer.Function.CTKernel.Scalar
open KitMem KitL1 S3Rebuild S3RebuildCfg SvebM1b CycleKeepsUser
set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 4000000

/-- Algebraic identity matching clang's mask/nmask formulation to `Limbs4.maskSelect64`:
`((a &&& (0 - bit)) ||| (r &&& (bit - 1))) = maskSelect64 r a (0 - bit)` when `bit = flag &&& 1`. -/
private theorem cmov_limb_eq (r a flag : BitVec 64) :
    (a &&& (0#64 - (flag &&& 1#64))) ||| (r &&& ((flag &&& 1#64) - 1#64)) =
      maskSelect64 r a (0#64 - (flag &&& 1#64)) := by
  have hnot : (flag &&& 1#64) - 1#64 = ~~~(0#64 - (flag &&& 1#64)) := by bv_omega
  rw [hnot, maskSelect64, BitVec.or_comm]

private theorem cmov_limb_eq_rev (r a flag : BitVec 64) :
    (r &&& ((flag &&& 1#64) - 1#64)) ||| (a &&& (0#64 - (flag &&& 1#64))) =
      maskSelect64 r a (0#64 - (flag &&& 1#64)) := by
  rw [BitVec.or_comm, cmov_limb_eq]

/-- Concrete instruction fields for `ct_sc_cmov` (indices `0..20`). -/
private def f0  : LdpOffset.Fields     := ⟨1#1, 0#7, 13#5, 1#5, 9#5⟩
private def f1  : MaskImmediate.Fields := ⟨1#1, 1#1, 0#6, 0#6, 2#5, 8#5⟩
private def f2  : LdpOffset.Fields     := ⟨1#1, 0#7, 11#5, 0#5, 10#5⟩
private def f3  : AddSubShift.Fields   := ⟨1#1, 0#2, 8#5, 0#6, 31#5, 12#5⟩
private def f4  : AddSubImm.Fields     := ⟨1#1, 8#5, 8#5, 1#12, 0#1⟩
private def f5  : LdpOffset.Fields     := ⟨1#1, 2#7, 15#5, 0#5, 14#5⟩
private def f6  : LogicalShift.And.Fields := ⟨1#1, 0#2, 12#5, 0#6, 9#5, 9#5⟩
private def f7  : LogicalShift.And.Fields := ⟨1#1, 0#2, 8#5, 0#6, 10#5, 10#5⟩
private def f8  : LogicalShift.Orr.Fields := ⟨1#1, 0#2, 10#5, 0#6, 9#5, 9#5⟩
private def f9  : LogicalShift.And.Fields := ⟨1#1, 0#2, 8#5, 0#6, 11#5, 10#5⟩
private def f10 : LogicalShift.And.Fields := ⟨1#1, 0#2, 12#5, 0#6, 13#5, 11#5⟩
private def f11 : LdpOffset.Fields     := ⟨1#1, 2#7, 16#5, 1#5, 13#5⟩
private def f12 : LogicalShift.Orr.Fields := ⟨1#1, 0#2, 10#5, 0#6, 11#5, 10#5⟩
private def f13 : StpOffset.Fields     := ⟨1#1, 0#7, 10#5, 0#5, 9#5⟩
private def f14 : LogicalShift.And.Fields := ⟨1#1, 0#2, 8#5, 0#6, 14#5, 9#5⟩
private def f15 : LogicalShift.And.Fields := ⟨1#1, 0#2, 8#5, 0#6, 15#5, 8#5⟩
private def f16 : LogicalShift.And.Fields := ⟨1#1, 0#2, 12#5, 0#6, 13#5, 10#5⟩
private def f17 : LogicalShift.Orr.Fields := ⟨1#1, 0#2, 9#5, 0#6, 10#5, 9#5⟩
private def f18 : LogicalShift.And.Fields := ⟨1#1, 0#2, 12#5, 0#6, 16#5, 10#5⟩
private def f19 : LogicalShift.Orr.Fields := ⟨1#1, 0#2, 8#5, 0#6, 10#5, 8#5⟩
private def f20 : StpOffset.Fields     := ⟨1#1, 2#7, 8#5, 0#5, 9#5⟩

/-! Closed per-word `Continues` certificates. -/
private theorem rcAnd : RegChecks (words 6) := ⟨by decide +kernel, by decide +kernel⟩
private theorem rcOrr : RegChecks (words 8) := ⟨by decide +kernel, by decide +kernel⟩
private theorem cont0  : Continues (words 0)  := continues_mem_of_decide (words 0)  (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem cont1  : Continues (words 1)  := continues_of_decide     (words 1)  (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem cont2  : Continues (words 2)  := continues_mem_of_decide (words 2)  (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem cont3  : Continues (words 3)  := continues_of_decide     (words 3)  (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem cont4  : Continues (words 4)  := continues_of_decide     (words 4)  (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem cont5  : Continues (words 5)  := continues_mem_of_decide (words 5)  (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem cont6  : Continues (words 6)  := rcAnd.cont rfl (by decide +kernel)
private theorem cont7  : Continues (words 7)  := rcAnd.cont (by decide +kernel) (by decide +kernel)
private theorem cont8  : Continues (words 8)  := rcOrr.cont rfl (by decide +kernel)
private theorem cont9  : Continues (words 9)  := rcAnd.cont (by decide +kernel) (by decide +kernel)
private theorem cont10 : Continues (words 10) := rcAnd.cont (by decide +kernel) (by decide +kernel)
private theorem cont11 : Continues (words 11) := continues_mem_of_decide (words 11) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem cont12 : Continues (words 12) := rcOrr.cont (by decide +kernel) (by decide +kernel)
private theorem cont13 : Continues (words 13) := continues_mem_of_decide (words 13) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem cont14 : Continues (words 14) := rcAnd.cont (by decide +kernel) (by decide +kernel)
private theorem cont15 : Continues (words 15) := rcAnd.cont (by decide +kernel) (by decide +kernel)
private theorem cont16 : Continues (words 16) := rcAnd.cont (by decide +kernel) (by decide +kernel)
private theorem cont17 : Continues (words 17) := rcOrr.cont (by decide +kernel) (by decide +kernel)
private theorem cont18 : Continues (words 18) := rcAnd.cont (by decide +kernel) (by decide +kernel)
private theorem cont19 : Continues (words 19) := rcOrr.cont (by decide +kernel) (by decide +kernel)
private theorem cont20 : Continues (words 20) := continues_mem_of_decide (words 20) (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- State-indexed invariant for `ct_sc_cmov` (`0..21`). -/
def InvWith (W : Env → State → BitVec 64 → Prop) (E : Env) (rPtr aPtr flag : BitVec 64) (r a : Limbs4)
    (g₀ : Vector (BitVec 64) 31) (sp₀ : BitVec 64) : Nat → State → Prop
  | 0, s =>
    HasLimbs4 s rPtr r ∧ HasLimbs4 s aPtr a ∧ W E s rPtr ∧
    rPtr.toNat + 32 ≤ 2 ^ 55 ∧
    s.regs.gpr[0] = rPtr ∧ s.regs.gpr[1] = aPtr ∧ s.regs.gpr[2] = flag ∧
    FramePreserved g₀ sp₀ s
  | 1, s =>
    HasLimbs4 s rPtr r ∧ HasLimbs4 s aPtr a ∧ W E s rPtr ∧
    rPtr.toNat + 32 ≤ 2 ^ 55 ∧
    s.regs.gpr[0] = rPtr ∧ s.regs.gpr[1] = aPtr ∧ s.regs.gpr[2] = flag ∧
    s.regs.gpr[9] = a.d0 ∧ s.regs.gpr[13] = a.d1 ∧ FramePreserved g₀ sp₀ s
  | 2, s =>
    HasLimbs4 s rPtr r ∧ HasLimbs4 s aPtr a ∧ W E s rPtr ∧
    rPtr.toNat + 32 ≤ 2 ^ 55 ∧
    s.regs.gpr[0] = rPtr ∧ s.regs.gpr[1] = aPtr ∧
    s.regs.gpr[8] = (flag &&& 1#64) ∧
    s.regs.gpr[9] = a.d0 ∧ s.regs.gpr[13] = a.d1 ∧ FramePreserved g₀ sp₀ s
  | 3, s =>
    HasLimbs4 s rPtr r ∧ HasLimbs4 s aPtr a ∧ W E s rPtr ∧
    rPtr.toNat + 32 ≤ 2 ^ 55 ∧
    s.regs.gpr[0] = rPtr ∧ s.regs.gpr[1] = aPtr ∧
    s.regs.gpr[8] = (flag &&& 1#64) ∧
    s.regs.gpr[9] = a.d0 ∧ s.regs.gpr[10] = r.d0 ∧ s.regs.gpr[11] = r.d1 ∧
    s.regs.gpr[13] = a.d1 ∧ FramePreserved g₀ sp₀ s
  | 4, s =>
    HasLimbs4 s rPtr r ∧ HasLimbs4 s aPtr a ∧ W E s rPtr ∧
    rPtr.toNat + 32 ≤ 2 ^ 55 ∧
    s.regs.gpr[0] = rPtr ∧ s.regs.gpr[1] = aPtr ∧
    s.regs.gpr[8] = (flag &&& 1#64) ∧ s.regs.gpr[12] = (0#64 - (flag &&& 1#64)) ∧
    s.regs.gpr[9] = a.d0 ∧ s.regs.gpr[10] = r.d0 ∧ s.regs.gpr[11] = r.d1 ∧
    s.regs.gpr[13] = a.d1 ∧ FramePreserved g₀ sp₀ s
  | 5, s =>
    HasLimbs4 s rPtr r ∧ HasLimbs4 s aPtr a ∧ W E s rPtr ∧
    rPtr.toNat + 32 ≤ 2 ^ 55 ∧
    s.regs.gpr[0] = rPtr ∧ s.regs.gpr[1] = aPtr ∧
    s.regs.gpr[8] = ((flag &&& 1#64) - 1#64) ∧ s.regs.gpr[12] = (0#64 - (flag &&& 1#64)) ∧
    s.regs.gpr[9] = a.d0 ∧ s.regs.gpr[10] = r.d0 ∧ s.regs.gpr[11] = r.d1 ∧
    s.regs.gpr[13] = a.d1 ∧ FramePreserved g₀ sp₀ s
  | 6, s =>
    HasLimbs4 s aPtr a ∧ W E s rPtr ∧ rPtr.toNat + 32 ≤ 2 ^ 55 ∧
    s.regs.gpr[0] = rPtr ∧ s.regs.gpr[1] = aPtr ∧
    s.regs.gpr[8] = ((flag &&& 1#64) - 1#64) ∧ s.regs.gpr[12] = (0#64 - (flag &&& 1#64)) ∧
    s.regs.gpr[9] = a.d0 ∧ s.regs.gpr[10] = r.d0 ∧ s.regs.gpr[11] = r.d1 ∧
    s.regs.gpr[13] = a.d1 ∧ s.regs.gpr[14] = r.d2 ∧ s.regs.gpr[15] = r.d3 ∧
    FramePreserved g₀ sp₀ s
  | 7, s =>
    HasLimbs4 s aPtr a ∧ W E s rPtr ∧ rPtr.toNat + 32 ≤ 2 ^ 55 ∧
    s.regs.gpr[0] = rPtr ∧ s.regs.gpr[1] = aPtr ∧
    s.regs.gpr[8] = ((flag &&& 1#64) - 1#64) ∧ s.regs.gpr[12] = (0#64 - (flag &&& 1#64)) ∧
    s.regs.gpr[9] = (a.d0 &&& (0#64 - (flag &&& 1#64))) ∧
    s.regs.gpr[10] = r.d0 ∧ s.regs.gpr[11] = r.d1 ∧
    s.regs.gpr[13] = a.d1 ∧ s.regs.gpr[14] = r.d2 ∧ s.regs.gpr[15] = r.d3 ∧
    FramePreserved g₀ sp₀ s
  | 8, s =>
    HasLimbs4 s aPtr a ∧ W E s rPtr ∧ rPtr.toNat + 32 ≤ 2 ^ 55 ∧
    s.regs.gpr[0] = rPtr ∧ s.regs.gpr[1] = aPtr ∧
    s.regs.gpr[8] = ((flag &&& 1#64) - 1#64) ∧ s.regs.gpr[12] = (0#64 - (flag &&& 1#64)) ∧
    s.regs.gpr[9] = (a.d0 &&& (0#64 - (flag &&& 1#64))) ∧
    s.regs.gpr[10] = (r.d0 &&& ((flag &&& 1#64) - 1#64)) ∧ s.regs.gpr[11] = r.d1 ∧
    s.regs.gpr[13] = a.d1 ∧ s.regs.gpr[14] = r.d2 ∧ s.regs.gpr[15] = r.d3 ∧
    FramePreserved g₀ sp₀ s
  | 9, s =>
    HasLimbs4 s aPtr a ∧ W E s rPtr ∧ rPtr.toNat + 32 ≤ 2 ^ 55 ∧
    s.regs.gpr[0] = rPtr ∧ s.regs.gpr[1] = aPtr ∧
    s.regs.gpr[8] = ((flag &&& 1#64) - 1#64) ∧ s.regs.gpr[12] = (0#64 - (flag &&& 1#64)) ∧
    s.regs.gpr[9] = (cmov r a flag).d0 ∧
    s.regs.gpr[11] = r.d1 ∧ s.regs.gpr[13] = a.d1 ∧
    s.regs.gpr[14] = r.d2 ∧ s.regs.gpr[15] = r.d3 ∧ FramePreserved g₀ sp₀ s
  | 10, s =>
    HasLimbs4 s aPtr a ∧ W E s rPtr ∧ rPtr.toNat + 32 ≤ 2 ^ 55 ∧
    s.regs.gpr[0] = rPtr ∧ s.regs.gpr[1] = aPtr ∧
    s.regs.gpr[8] = ((flag &&& 1#64) - 1#64) ∧ s.regs.gpr[12] = (0#64 - (flag &&& 1#64)) ∧
    s.regs.gpr[9] = (cmov r a flag).d0 ∧
    s.regs.gpr[10] = (r.d1 &&& ((flag &&& 1#64) - 1#64)) ∧ s.regs.gpr[13] = a.d1 ∧
    s.regs.gpr[14] = r.d2 ∧ s.regs.gpr[15] = r.d3 ∧ FramePreserved g₀ sp₀ s
  | 11, s =>
    HasLimbs4 s aPtr a ∧ W E s rPtr ∧ rPtr.toNat + 32 ≤ 2 ^ 55 ∧
    s.regs.gpr[0] = rPtr ∧ s.regs.gpr[1] = aPtr ∧
    s.regs.gpr[8] = ((flag &&& 1#64) - 1#64) ∧ s.regs.gpr[12] = (0#64 - (flag &&& 1#64)) ∧
    s.regs.gpr[9] = (cmov r a flag).d0 ∧
    s.regs.gpr[10] = (r.d1 &&& ((flag &&& 1#64) - 1#64)) ∧
    s.regs.gpr[11] = (a.d1 &&& (0#64 - (flag &&& 1#64))) ∧
    s.regs.gpr[14] = r.d2 ∧ s.regs.gpr[15] = r.d3 ∧ FramePreserved g₀ sp₀ s
  | 12, s =>
    W E s rPtr ∧ rPtr.toNat + 32 ≤ 2 ^ 55 ∧
    s.regs.gpr[0] = rPtr ∧
    s.regs.gpr[8] = ((flag &&& 1#64) - 1#64) ∧ s.regs.gpr[12] = (0#64 - (flag &&& 1#64)) ∧
    s.regs.gpr[9] = (cmov r a flag).d0 ∧
    s.regs.gpr[10] = (r.d1 &&& ((flag &&& 1#64) - 1#64)) ∧
    s.regs.gpr[11] = (a.d1 &&& (0#64 - (flag &&& 1#64))) ∧
    s.regs.gpr[13] = a.d2 ∧ s.regs.gpr[14] = r.d2 ∧ s.regs.gpr[15] = r.d3 ∧ s.regs.gpr[16] = a.d3 ∧
    FramePreserved g₀ sp₀ s
  | 13, s =>
    W E s rPtr ∧ rPtr.toNat + 32 ≤ 2 ^ 55 ∧
    s.regs.gpr[0] = rPtr ∧
    s.regs.gpr[8] = ((flag &&& 1#64) - 1#64) ∧ s.regs.gpr[12] = (0#64 - (flag &&& 1#64)) ∧
    s.regs.gpr[9] = (cmov r a flag).d0 ∧ s.regs.gpr[10] = (cmov r a flag).d1 ∧
    s.regs.gpr[13] = a.d2 ∧ s.regs.gpr[14] = r.d2 ∧ s.regs.gpr[15] = r.d3 ∧ s.regs.gpr[16] = a.d3 ∧
    FramePreserved g₀ sp₀ s
  | 14, s =>
    LineCert.LdpView rPtr (cmov r a flag).d0 (cmov r a flag).d1 (seeReset s) ∧
    W E s rPtr ∧ rPtr.toNat + 32 ≤ 2 ^ 55 ∧
    s.regs.gpr[0] = rPtr ∧
    s.regs.gpr[8] = ((flag &&& 1#64) - 1#64) ∧ s.regs.gpr[12] = (0#64 - (flag &&& 1#64)) ∧
    s.regs.gpr[13] = a.d2 ∧ s.regs.gpr[14] = r.d2 ∧ s.regs.gpr[15] = r.d3 ∧ s.regs.gpr[16] = a.d3 ∧
    FramePreserved g₀ sp₀ s
  | 15, s =>
    LineCert.LdpView rPtr (cmov r a flag).d0 (cmov r a flag).d1 (seeReset s) ∧
    W E s rPtr ∧ rPtr.toNat + 32 ≤ 2 ^ 55 ∧
    s.regs.gpr[0] = rPtr ∧
    s.regs.gpr[8] = ((flag &&& 1#64) - 1#64) ∧ s.regs.gpr[12] = (0#64 - (flag &&& 1#64)) ∧
    s.regs.gpr[9] = (r.d2 &&& ((flag &&& 1#64) - 1#64)) ∧
    s.regs.gpr[13] = a.d2 ∧ s.regs.gpr[15] = r.d3 ∧ s.regs.gpr[16] = a.d3 ∧
    FramePreserved g₀ sp₀ s
  | 16, s =>
    LineCert.LdpView rPtr (cmov r a flag).d0 (cmov r a flag).d1 (seeReset s) ∧
    W E s rPtr ∧ rPtr.toNat + 32 ≤ 2 ^ 55 ∧
    s.regs.gpr[0] = rPtr ∧
    s.regs.gpr[8] = (r.d3 &&& ((flag &&& 1#64) - 1#64)) ∧ s.regs.gpr[12] = (0#64 - (flag &&& 1#64)) ∧
    s.regs.gpr[9] = (r.d2 &&& ((flag &&& 1#64) - 1#64)) ∧
    s.regs.gpr[13] = a.d2 ∧ s.regs.gpr[16] = a.d3 ∧ FramePreserved g₀ sp₀ s
  | 17, s =>
    LineCert.LdpView rPtr (cmov r a flag).d0 (cmov r a flag).d1 (seeReset s) ∧
    W E s rPtr ∧ rPtr.toNat + 32 ≤ 2 ^ 55 ∧
    s.regs.gpr[0] = rPtr ∧
    s.regs.gpr[8] = (r.d3 &&& ((flag &&& 1#64) - 1#64)) ∧ s.regs.gpr[12] = (0#64 - (flag &&& 1#64)) ∧
    s.regs.gpr[9] = (r.d2 &&& ((flag &&& 1#64) - 1#64)) ∧
    s.regs.gpr[10] = (a.d2 &&& (0#64 - (flag &&& 1#64))) ∧
    s.regs.gpr[16] = a.d3 ∧ FramePreserved g₀ sp₀ s
  | 18, s =>
    LineCert.LdpView rPtr (cmov r a flag).d0 (cmov r a flag).d1 (seeReset s) ∧
    W E s rPtr ∧ rPtr.toNat + 32 ≤ 2 ^ 55 ∧
    s.regs.gpr[0] = rPtr ∧
    s.regs.gpr[8] = (r.d3 &&& ((flag &&& 1#64) - 1#64)) ∧ s.regs.gpr[12] = (0#64 - (flag &&& 1#64)) ∧
    s.regs.gpr[9] = (cmov r a flag).d2 ∧ s.regs.gpr[16] = a.d3 ∧ FramePreserved g₀ sp₀ s
  | 19, s =>
    LineCert.LdpView rPtr (cmov r a flag).d0 (cmov r a flag).d1 (seeReset s) ∧
    W E s rPtr ∧ rPtr.toNat + 32 ≤ 2 ^ 55 ∧
    s.regs.gpr[0] = rPtr ∧
    s.regs.gpr[8] = (r.d3 &&& ((flag &&& 1#64) - 1#64)) ∧
    s.regs.gpr[9] = (cmov r a flag).d2 ∧
    s.regs.gpr[10] = (a.d3 &&& (0#64 - (flag &&& 1#64))) ∧ FramePreserved g₀ sp₀ s
  | 20, s =>
    LineCert.LdpView rPtr (cmov r a flag).d0 (cmov r a flag).d1 (seeReset s) ∧
    W E s rPtr ∧ rPtr.toNat + 32 ≤ 2 ^ 55 ∧
    s.regs.gpr[0] = rPtr ∧
    s.regs.gpr[9] = (cmov r a flag).d2 ∧ s.regs.gpr[8] = (cmov r a flag).d3 ∧
    FramePreserved g₀ sp₀ s
  | _, s =>
    HasLimbs4 s rPtr (cmov r a flag) ∧ FramePreserved g₀ sp₀ s

abbrev Inv := InvWith WritableLimbs4
abbrev InvHalf := InvWith HalfOutput

/-- Joined Phase 2 contract for `ct_sc_cmov`: from entry (`pcAt base 0`) to `ret` (`pcAt base 21`),
writes `Limbs4.cmov r a flag` to `[rPtr..rPtr+31]` (even if `rPtr = aPtr`!) while preserving
`SP_EL0`, `x30`, and callee-saved `x19..x29`. Uses D2907-generated `CtScCmovWalk.walk_run`. -/
theorem ct_sc_cmov_half (E : Env) (good : E.Safe)
    (hdet : ∀ p w₁ w₂, E.code p w₁ → E.code p w₂ → w₁ = w₂)
    (base : BitVec 64) (hcode : CodeAt E base listing)
    (rPtr aPtr flag : BitVec 64) (r a : Limbs4)
    (g₀ : Vector (BitVec 64) 31) (sp₀ : BitVec 64) :
    Contract E (pcAt base 0) (pcAt base (count - 1))
      (InvHalf E rPtr aPtr flag r a g₀ sp₀ 0) (InvHalf E rPtr aPtr flag r a g₀ sp₀ (count - 1)) := by
  refine walk_run E base (InvHalf E rPtr aPtr flag r a g₀ sp₀) ?_
  intro i hi
  have hmem : E.code (pcAt base i) (words i) := hcode i (Nat.lt_of_succ_lt hi)
  have hnext : E.code (pcAt base (i + 1)) (words (i + 1)) := hcode (i + 1) hi
  match i with
  | 0 =>
    intro s hAt ⟨hR, hA, hW, hlow, hx0, hx1, hx2, hFr⟩
    obtain ⟨hpc, cur⟩ := at_cursor hAt hmem hdet
    have hbase : IsaWitness.Release.Export.KitLdpPost.baseVal f0.Rn s.regs + LdpOffset.offset f0 = aPtr := by
      rw [baseVal_gpr (by decide), show LdpOffset.offset f0 = 0#64 by decide]; simp [f0, hx1]
    have hg : PairGuard s (words 0) f0 a.d0 a.d1 :=
      ⟨by decide +kernel, by decide +kernel, rfl, by decide +kernel, by decide, by decide,
       by decide +kernel, avoids_of_continues cont0, cur.bt, by intro h; simp [f0] at h, hbase ▸ hA.1⟩
    obtain ⟨t, _, _, res⟩ := pairOff cur.ready hg
    obtain ⟨run, hAt'⟩ := stepPairLoad good hmem hnext hpc cur cont0 res (by rw [res.pc, hpc]; exact pcAt_step base entry 0)
    obtain ⟨_, cur'⟩ := at_cursor hAt' hnext hdet
    have hgpr : t.regs.gpr = (s.regs.gpr.setIfInBounds 9 a.d0).setIfInBounds 13 a.d1 := res.gpr
    refine ⟨1, t, run, hAt', hasLimbs4_of_noWrite hR run cur' res.frame,
      hasLimbs4_of_noWrite hA run cur' res.frame, halfOutput_carry hW run, hlow,
      ?_, ?_, ?_, ?_, ?_, framePreserved_set2 hFr res.sp hgpr (Or.inl (by decide)) (Or.inl (by decide))⟩
    · rw [hgpr, gpr_set_ne (by decide) (by decide), gpr_set_ne (by decide) (by decide)]; exact hx0
    · rw [hgpr, gpr_set_ne (by decide) (by decide), gpr_set_ne (by decide) (by decide)]; exact hx1
    · rw [hgpr, gpr_set_ne (by decide) (by decide), gpr_set_ne (by decide) (by decide)]; exact hx2
    · rw [hgpr, gpr_set_ne (by decide) (by decide), gpr_set_eq (by decide)]
    · rw [hgpr, gpr_set_eq (by decide)]
  | 1 =>
    intro s hAt ⟨hR, hA, hW, hlow, hx0, hx1, hx2, hx9, hx13, hFr⟩
    obtain ⟨hpc, cur⟩ := at_cursor hAt hmem hdet
    have hg := regGuardOfCursor cur (by decide +kernel) cont1
    obtain ⟨t, _, _, res⟩ := andImm cur.ready hg f1 (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide)
    obtain ⟨run, hAt'⟩ := stepReg good hmem hnext hpc cur cont1 res (by rw [res.out.1, hpc]; exact pcAt_step base entry 1)
    obtain ⟨_, cur'⟩ := at_cursor hAt' hnext hdet
    have hval : Sail.BitVec.zeroExtend (logicalImmG .LogicalOp_AND f1.Rn ((LogicalImm.masks f1).get (by decide +kernel)).1 (gprVec (projRegs s))) 64 = flag &&& 1#64 := by
      have hm1 : ((LogicalImm.masks ⟨1#1, 1#1, 0#6, 0#6, 2#5, 8#5⟩).get (by decide +kernel)).1 = 1#64 := by
        apply BitVec.eq_of_toNat_eq; decide +kernel
      change Sail.BitVec.zeroExtend (logicalImmG .LogicalOp_AND 2#5 ((LogicalImm.masks ⟨1#1, 1#1, 0#6, 0#6, 2#5, 8#5⟩).get (by decide +kernel)).1 (gprVec (projRegs s))) 64 = _
      rw [hm1]; exact (andImm1_val s 2#5 (by decide)).trans (by change s.regs.gpr[2] &&& 1#64 = _; rw [hx2])
    have hgpr : t.regs.gpr = s.regs.gpr.setIfInBounds 8 (flag &&& 1#64) := by
      have h := res.out.2.1; rw [hval] at h; exact h
    refine ⟨1, t, run, hAt', hasLimbs4_of_noWrite hR run cur' (fun q _ => res.frame q),
      hasLimbs4_of_noWrite hA run cur' (fun q _ => res.frame q), halfOutput_carry hW run, hlow,
      ?_, ?_, ?_, ?_, ?_, framePreserved_set hFr res.out.2.2.2.1 hgpr (Or.inl (by decide))⟩
    · rw [hgpr, gpr_set_ne (by decide) (by decide)]; exact hx0
    · rw [hgpr, gpr_set_ne (by decide) (by decide)]; exact hx1
    · rw [hgpr, gpr_set_eq (by decide)]
    · rw [hgpr, gpr_set_ne (by decide) (by decide)]; exact hx9
    · rw [hgpr, gpr_set_ne (by decide) (by decide)]; exact hx13
  | 2 =>
    intro s hAt ⟨hR, hA, hW, hlow, hx0, hx1, hx8, hx9, hx13, hFr⟩
    obtain ⟨hpc, cur⟩ := at_cursor hAt hmem hdet
    have hbase : IsaWitness.Release.Export.KitLdpPost.baseVal f2.Rn s.regs + LdpOffset.offset f2 = rPtr := by
      rw [baseVal_gpr (by decide), show LdpOffset.offset f2 = 0#64 by decide]; simp [f2, hx0]
    have hg : PairGuard s (words 2) f2 r.d0 r.d1 :=
      ⟨by decide +kernel, by decide +kernel, rfl, by decide +kernel, by decide, by decide,
       by decide +kernel, avoids_of_continues cont2, cur.bt, by intro h; simp [f2] at h, hbase ▸ hR.1⟩
    obtain ⟨t, _, _, res⟩ := pairOff cur.ready hg
    obtain ⟨run, hAt'⟩ := stepPairLoad good hmem hnext hpc cur cont2 res (by rw [res.pc, hpc]; exact pcAt_step base entry 2)
    obtain ⟨_, cur'⟩ := at_cursor hAt' hnext hdet
    have hgpr : t.regs.gpr = (s.regs.gpr.setIfInBounds 10 r.d0).setIfInBounds 11 r.d1 := res.gpr
    refine ⟨1, t, run, hAt', hasLimbs4_of_noWrite hR run cur' res.frame,
      hasLimbs4_of_noWrite hA run cur' res.frame, halfOutput_carry hW run, hlow,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, framePreserved_set2 hFr res.sp hgpr (Or.inl (by decide)) (Or.inl (by decide))⟩
    · rw [hgpr, gpr_set_ne (by decide) (by decide), gpr_set_ne (by decide) (by decide)]; exact hx0
    · rw [hgpr, gpr_set_ne (by decide) (by decide), gpr_set_ne (by decide) (by decide)]; exact hx1
    · rw [hgpr, gpr_set_ne (by decide) (by decide), gpr_set_ne (by decide) (by decide)]; exact hx8
    · rw [hgpr, gpr_set_ne (by decide) (by decide), gpr_set_ne (by decide) (by decide)]; exact hx9
    · rw [hgpr, gpr_set_ne (by decide) (by decide), gpr_set_eq (by decide)]
    · rw [hgpr, gpr_set_eq (by decide)]
    · rw [hgpr, gpr_set_ne (by decide) (by decide), gpr_set_ne (by decide) (by decide)]; exact hx13
  | 3 =>
    intro s hAt ⟨hR, hA, hW, hlow, hx0, hx1, hx8, hx9, hx10, hx11, hx13, hFr⟩
    obtain ⟨hpc, cur⟩ := at_cursor hAt hmem hdet
    have hg := regGuardOfCursor cur (by decide +kernel) cont3
    obtain ⟨t, _, _, res⟩ := subShift cur.ready hg f3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    obtain ⟨run, hAt'⟩ := stepReg good hmem hnext hpc cur cont3 res (by rw [res.out.1, hpc]; exact pcAt_step base entry 3)
    obtain ⟨_, cur'⟩ := at_cursor hAt' hnext hdet
    have hval : (AddSubShift.result false true f3 (onGpr (gprVec (projRegs s)))).1 = 0#64 - (flag &&& 1#64) := by
      rw [f3, negX_val s 8#5 12#5 (by decide)]; change 0#64 - s.regs.gpr[8] = _; rw [hx8]
    have hgpr : t.regs.gpr = s.regs.gpr.setIfInBounds 12 (0#64 - (flag &&& 1#64)) := by
      have h := res.out.2.1; rw [hval] at h; exact h
    refine ⟨1, t, run, hAt', hasLimbs4_of_noWrite hR run cur' (fun q _ => res.frame q),
      hasLimbs4_of_noWrite hA run cur' (fun q _ => res.frame q), halfOutput_carry hW run, hlow,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, framePreserved_set hFr res.out.2.2.2.1 hgpr (Or.inl (by decide))⟩
    · rw [hgpr, gpr_set_ne (by decide) (by decide)]; exact hx0
    · rw [hgpr, gpr_set_ne (by decide) (by decide)]; exact hx1
    · rw [hgpr, gpr_set_ne (by decide) (by decide)]; exact hx8
    · rw [hgpr, gpr_set_eq (by decide)]
    · rw [hgpr, gpr_set_ne (by decide) (by decide)]; exact hx9
    · rw [hgpr, gpr_set_ne (by decide) (by decide)]; exact hx10
    · rw [hgpr, gpr_set_ne (by decide) (by decide)]; exact hx11
    · rw [hgpr, gpr_set_ne (by decide) (by decide)]; exact hx13
  | 4 =>
    intro s hAt ⟨hR, hA, hW, hlow, hx0, hx1, hx8, hx12, hx9, hx10, hx11, hx13, hFr⟩
    obtain ⟨hpc, cur⟩ := at_cursor hAt hmem hdet
    have hg := regGuardOfCursor cur (by decide +kernel) cont4
    obtain ⟨t, _, _, res⟩ := subGpr cur.ready hg f4 (by decide) (by decide +kernel) (by decide +kernel)
    obtain ⟨run, hAt'⟩ := stepReg good hmem hnext hpc cur cont4 res (by rw [res.out.1, hpc]; exact pcAt_step base entry 4)
    obtain ⟨_, cur'⟩ := at_cursor hAt' hnext hdet
    have hval : (addSubImmU true f4 (projRegs s)).1 = (flag &&& 1#64) - 1#64 := by
      rw [f4, subImm1_val s 8#5 8#5 (by decide)]; change s.regs.gpr[8] - 1#64 = _; rw [hx8]
    have hgpr : t.regs.gpr = s.regs.gpr.setIfInBounds 8 ((flag &&& 1#64) - 1#64) := by
      have h := res.out.2.1; rw [hval] at h; exact h
    refine ⟨1, t, run, hAt', hasLimbs4_of_noWrite hR run cur' (fun q _ => res.frame q),
      hasLimbs4_of_noWrite hA run cur' (fun q _ => res.frame q), halfOutput_carry hW run, hlow,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, framePreserved_set hFr res.out.2.2.2.1 hgpr (Or.inl (by decide))⟩
    · rw [hgpr, gpr_set_ne (by decide) (by decide)]; exact hx0
    · rw [hgpr, gpr_set_ne (by decide) (by decide)]; exact hx1
    · rw [hgpr, gpr_set_eq (by decide)]
    · rw [hgpr, gpr_set_ne (by decide) (by decide)]; exact hx12
    · rw [hgpr, gpr_set_ne (by decide) (by decide)]; exact hx9
    · rw [hgpr, gpr_set_ne (by decide) (by decide)]; exact hx10
    · rw [hgpr, gpr_set_ne (by decide) (by decide)]; exact hx11
    · rw [hgpr, gpr_set_ne (by decide) (by decide)]; exact hx13
  | 5 =>
    intro s hAt ⟨hR, hA, hW, hlow, hx0, hx1, hx8, hx12, hx9, hx10, hx11, hx13, hFr⟩
    obtain ⟨hpc, cur⟩ := at_cursor hAt hmem hdet
    have hbase : IsaWitness.Release.Export.KitLdpPost.baseVal f5.Rn s.regs + LdpOffset.offset f5 = rPtr + 16#64 := by
      rw [baseVal_gpr (by decide), show LdpOffset.offset f5 = 16#64 by decide]; simp [f5, hx0]
    have hg : PairGuard s (words 5) f5 r.d2 r.d3 :=
      ⟨by decide +kernel, by decide +kernel, rfl, by decide +kernel, by decide, by decide,
       by decide +kernel, avoids_of_continues cont5, cur.bt, by intro h; simp [f5] at h, hbase ▸ hR.2⟩
    obtain ⟨t, _, _, res⟩ := pairOff cur.ready hg
    obtain ⟨run, hAt'⟩ := stepPairLoad good hmem hnext hpc cur cont5 res (by rw [res.pc, hpc]; exact pcAt_step base entry 5)
    obtain ⟨_, cur'⟩ := at_cursor hAt' hnext hdet
    have hgpr : t.regs.gpr = (s.regs.gpr.setIfInBounds 14 r.d2).setIfInBounds 15 r.d3 := res.gpr
    refine ⟨1, t, run, hAt', hasLimbs4_of_noWrite hA run cur' res.frame, halfOutput_carry hW run, hlow,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, framePreserved_set2 hFr res.sp hgpr (Or.inl (by decide)) (Or.inl (by decide))⟩
    · rw [hgpr, gpr_set_ne (by decide) (by decide), gpr_set_ne (by decide) (by decide)]; exact hx0
    · rw [hgpr, gpr_set_ne (by decide) (by decide), gpr_set_ne (by decide) (by decide)]; exact hx1
    · rw [hgpr, gpr_set_ne (by decide) (by decide), gpr_set_ne (by decide) (by decide)]; exact hx8
    · rw [hgpr, gpr_set_ne (by decide) (by decide), gpr_set_ne (by decide) (by decide)]; exact hx12
    · rw [hgpr, gpr_set_ne (by decide) (by decide), gpr_set_ne (by decide) (by decide)]; exact hx9
    · rw [hgpr, gpr_set_ne (by decide) (by decide), gpr_set_ne (by decide) (by decide)]; exact hx10
    · rw [hgpr, gpr_set_ne (by decide) (by decide), gpr_set_ne (by decide) (by decide)]; exact hx11
    · rw [hgpr, gpr_set_ne (by decide) (by decide), gpr_set_ne (by decide) (by decide)]; exact hx13
    · rw [hgpr, gpr_set_ne (by decide) (by decide), gpr_set_eq (by decide)]
    · rw [hgpr, gpr_set_eq (by decide)]
  | 6 =>
    intro s hAt ⟨hA, hW, hlow, hx0, hx1, hx8, hx12, hx9, hx10, hx11, hx13, hx14, hx15, hFr⟩
    obtain ⟨hpc, cur⟩ := at_cursor hAt hmem hdet
    have hg := regGuardOfCursor cur (by decide +kernel) cont6
    obtain ⟨t, _, _, res⟩ := andReg cur.ready hg f6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    obtain ⟨run, hAt'⟩ := stepReg good hmem hnext hpc cur cont6 res (by rw [res.out.1, hpc]; exact pcAt_step base entry 6)
    obtain ⟨_, cur'⟩ := at_cursor hAt' hnext hdet
    have hval : logicalValue .LogicalOp_AND false (LogicalShift.And.operands f6) s = a.d0 &&& (0#64 - (flag &&& 1#64)) := by
      rw [f6, andX_val s 12#5 9#5 9#5 (by decide) (by decide)]; change s.regs.gpr[9] &&& s.regs.gpr[12] = _; rw [hx9, hx12]
    have hgpr : t.regs.gpr = s.regs.gpr.setIfInBounds 9 (a.d0 &&& (0#64 - (flag &&& 1#64))) := by
      have h := res.out.2.1; rw [hval] at h; exact h
    refine ⟨1, t, run, hAt', hasLimbs4_of_noWrite hA run cur' (fun q _ => res.frame q), halfOutput_carry hW run, hlow,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, framePreserved_set hFr res.out.2.2.2.1 hgpr (Or.inl (by decide))⟩
    · rw [hgpr, gpr_set_ne (by decide) (by decide)]; exact hx0
    · rw [hgpr, gpr_set_ne (by decide) (by decide)]; exact hx1
    · rw [hgpr, gpr_set_ne (by decide) (by decide)]; exact hx8
    · rw [hgpr, gpr_set_ne (by decide) (by decide)]; exact hx12
    · rw [hgpr, gpr_set_eq (by decide)]
    · rw [hgpr, gpr_set_ne (by decide) (by decide)]; exact hx10
    · rw [hgpr, gpr_set_ne (by decide) (by decide)]; exact hx11
    · rw [hgpr, gpr_set_ne (by decide) (by decide)]; exact hx13
    · rw [hgpr, gpr_set_ne (by decide) (by decide)]; exact hx14
    · rw [hgpr, gpr_set_ne (by decide) (by decide)]; exact hx15
  | 7 =>
    intro s hAt ⟨hA, hW, hlow, hx0, hx1, hx8, hx12, hx9, hx10, hx11, hx13, hx14, hx15, hFr⟩
    obtain ⟨hpc, cur⟩ := at_cursor hAt hmem hdet
    have hg := regGuardOfCursor cur (by decide +kernel) cont7
    obtain ⟨t, _, _, res⟩ := andReg cur.ready hg f7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    obtain ⟨run, hAt'⟩ := stepReg good hmem hnext hpc cur cont7 res (by rw [res.out.1, hpc]; exact pcAt_step base entry 7)
    obtain ⟨_, cur'⟩ := at_cursor hAt' hnext hdet
    have hval : logicalValue .LogicalOp_AND false (LogicalShift.And.operands f7) s = r.d0 &&& ((flag &&& 1#64) - 1#64) := by
      rw [f7, andX_val s 8#5 10#5 10#5 (by decide) (by decide)]; change s.regs.gpr[10] &&& s.regs.gpr[8] = _; rw [hx10, hx8]
    have hgpr : t.regs.gpr = s.regs.gpr.setIfInBounds 10 (r.d0 &&& ((flag &&& 1#64) - 1#64)) := by
      have h := res.out.2.1; rw [hval] at h; exact h
    refine ⟨1, t, run, hAt', hasLimbs4_of_noWrite hA run cur' (fun q _ => res.frame q), halfOutput_carry hW run, hlow,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, framePreserved_set hFr res.out.2.2.2.1 hgpr (Or.inl (by decide))⟩
    · rw [hgpr, gpr_set_ne (by decide) (by decide)]; exact hx0
    · rw [hgpr, gpr_set_ne (by decide) (by decide)]; exact hx1
    · rw [hgpr, gpr_set_ne (by decide) (by decide)]; exact hx8
    · rw [hgpr, gpr_set_ne (by decide) (by decide)]; exact hx12
    · rw [hgpr, gpr_set_ne (by decide) (by decide)]; exact hx9
    · rw [hgpr, gpr_set_eq (by decide)]
    · rw [hgpr, gpr_set_ne (by decide) (by decide)]; exact hx11
    · rw [hgpr, gpr_set_ne (by decide) (by decide)]; exact hx13
    · rw [hgpr, gpr_set_ne (by decide) (by decide)]; exact hx14
    · rw [hgpr, gpr_set_ne (by decide) (by decide)]; exact hx15
  | 8 =>
    intro s hAt ⟨hA, hW, hlow, hx0, hx1, hx8, hx12, hx9, hx10, hx11, hx13, hx14, hx15, hFr⟩
    obtain ⟨hpc, cur⟩ := at_cursor hAt hmem hdet
    have hg := regGuardOfCursor cur (by decide +kernel) cont8
    obtain ⟨t, _, _, res⟩ := orr cur.ready hg f8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    obtain ⟨run, hAt'⟩ := stepReg good hmem hnext hpc cur cont8 res (by rw [res.out.1, hpc]; exact pcAt_step base entry 8)
    obtain ⟨_, cur'⟩ := at_cursor hAt' hnext hdet
    have hval : orrValue s f8 = (cmov r a flag).d0 := by
      rw [f8, orrX_val s 10#5 9#5 9#5 (by decide) (by decide)]; change s.regs.gpr[9] ||| s.regs.gpr[10] = _
      rw [hx9, hx10, cmov_limb_eq]; rfl
    have hgpr : t.regs.gpr = s.regs.gpr.setIfInBounds 9 (cmov r a flag).d0 := by
      have h := res.out.2.1; rw [hval] at h; exact h
    refine ⟨1, t, run, hAt', hasLimbs4_of_noWrite hA run cur' (fun q _ => res.frame q), halfOutput_carry hW run, hlow,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, framePreserved_set hFr res.out.2.2.2.1 hgpr (Or.inl (by decide))⟩
    · rw [hgpr, gpr_set_ne (by decide) (by decide)]; exact hx0
    · rw [hgpr, gpr_set_ne (by decide) (by decide)]; exact hx1
    · rw [hgpr, gpr_set_ne (by decide) (by decide)]; exact hx8
    · rw [hgpr, gpr_set_ne (by decide) (by decide)]; exact hx12
    · rw [hgpr, gpr_set_eq (by decide)]
    · rw [hgpr, gpr_set_ne (by decide) (by decide)]; exact hx11
    · rw [hgpr, gpr_set_ne (by decide) (by decide)]; exact hx13
    · rw [hgpr, gpr_set_ne (by decide) (by decide)]; exact hx14
    · rw [hgpr, gpr_set_ne (by decide) (by decide)]; exact hx15
  | 9 =>
    intro s hAt ⟨hA, hW, hlow, hx0, hx1, hx8, hx12, hx9, hx11, hx13, hx14, hx15, hFr⟩
    obtain ⟨hpc, cur⟩ := at_cursor hAt hmem hdet
    have hg := regGuardOfCursor cur (by decide +kernel) cont9
    obtain ⟨t, _, _, res⟩ := andReg cur.ready hg f9 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    obtain ⟨run, hAt'⟩ := stepReg good hmem hnext hpc cur cont9 res (by rw [res.out.1, hpc]; exact pcAt_step base entry 9)
    obtain ⟨_, cur'⟩ := at_cursor hAt' hnext hdet
    have hval : logicalValue .LogicalOp_AND false (LogicalShift.And.operands f9) s = r.d1 &&& ((flag &&& 1#64) - 1#64) := by
      rw [f9, andX_val s 8#5 11#5 10#5 (by decide) (by decide)]; change s.regs.gpr[11] &&& s.regs.gpr[8] = _; rw [hx11, hx8]
    have hgpr : t.regs.gpr = s.regs.gpr.setIfInBounds 10 (r.d1 &&& ((flag &&& 1#64) - 1#64)) := by
      have h := res.out.2.1; rw [hval] at h; exact h
    refine ⟨1, t, run, hAt', hasLimbs4_of_noWrite hA run cur' (fun q _ => res.frame q), halfOutput_carry hW run, hlow,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, framePreserved_set hFr res.out.2.2.2.1 hgpr (Or.inl (by decide))⟩
    · rw [hgpr, gpr_set_ne (by decide) (by decide)]; exact hx0
    · rw [hgpr, gpr_set_ne (by decide) (by decide)]; exact hx1
    · rw [hgpr, gpr_set_ne (by decide) (by decide)]; exact hx8
    · rw [hgpr, gpr_set_ne (by decide) (by decide)]; exact hx12
    · rw [hgpr, gpr_set_ne (by decide) (by decide)]; exact hx9
    · rw [hgpr, gpr_set_eq (by decide)]
    · rw [hgpr, gpr_set_ne (by decide) (by decide)]; exact hx13
    · rw [hgpr, gpr_set_ne (by decide) (by decide)]; exact hx14
    · rw [hgpr, gpr_set_ne (by decide) (by decide)]; exact hx15
  | 10 =>
    intro s hAt ⟨hA, hW, hlow, hx0, hx1, hx8, hx12, hx9, hx10, hx13, hx14, hx15, hFr⟩
    obtain ⟨hpc, cur⟩ := at_cursor hAt hmem hdet
    have hg := regGuardOfCursor cur (by decide +kernel) cont10
    obtain ⟨t, _, _, res⟩ := andReg cur.ready hg f10 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    obtain ⟨run, hAt'⟩ := stepReg good hmem hnext hpc cur cont10 res (by rw [res.out.1, hpc]; exact pcAt_step base entry 10)
    obtain ⟨_, cur'⟩ := at_cursor hAt' hnext hdet
    have hval : logicalValue .LogicalOp_AND false (LogicalShift.And.operands f10) s = a.d1 &&& (0#64 - (flag &&& 1#64)) := by
      rw [f10, andX_val s 12#5 13#5 11#5 (by decide) (by decide)]; change s.regs.gpr[13] &&& s.regs.gpr[12] = _; rw [hx13, hx12]
    have hgpr : t.regs.gpr = s.regs.gpr.setIfInBounds 11 (a.d1 &&& (0#64 - (flag &&& 1#64))) := by
      have h := res.out.2.1; rw [hval] at h; exact h
    refine ⟨1, t, run, hAt', hasLimbs4_of_noWrite hA run cur' (fun q _ => res.frame q), halfOutput_carry hW run, hlow,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, framePreserved_set hFr res.out.2.2.2.1 hgpr (Or.inl (by decide))⟩
    · rw [hgpr, gpr_set_ne (by decide) (by decide)]; exact hx0
    · rw [hgpr, gpr_set_ne (by decide) (by decide)]; exact hx1
    · rw [hgpr, gpr_set_ne (by decide) (by decide)]; exact hx8
    · rw [hgpr, gpr_set_ne (by decide) (by decide)]; exact hx12
    · rw [hgpr, gpr_set_ne (by decide) (by decide)]; exact hx9
    · rw [hgpr, gpr_set_ne (by decide) (by decide)]; exact hx10
    · rw [hgpr, gpr_set_eq (by decide)]
    · rw [hgpr, gpr_set_ne (by decide) (by decide)]; exact hx14
    · rw [hgpr, gpr_set_ne (by decide) (by decide)]; exact hx15
  | 11 =>
    intro s hAt ⟨hA, hW, hlow, hx0, hx1, hx8, hx12, hx9, hx10, hx11, hx14, hx15, hFr⟩
    obtain ⟨hpc, cur⟩ := at_cursor hAt hmem hdet
    have hbase : IsaWitness.Release.Export.KitLdpPost.baseVal f11.Rn s.regs + LdpOffset.offset f11 = aPtr + 16#64 := by
      rw [baseVal_gpr (by decide), show LdpOffset.offset f11 = 16#64 by decide]; simp [f11, hx1]
    have hg : PairGuard s (words 11) f11 a.d2 a.d3 :=
      ⟨by decide +kernel, by decide +kernel, rfl, by decide +kernel, by decide, by decide,
       by decide +kernel, avoids_of_continues cont11, cur.bt, by intro h; simp [f11] at h, hbase ▸ hA.2⟩
    obtain ⟨t, _, _, res⟩ := pairOff cur.ready hg
    obtain ⟨run, hAt'⟩ := stepPairLoad good hmem hnext hpc cur cont11 res (by rw [res.pc, hpc]; exact pcAt_step base entry 11)
    obtain ⟨_, cur'⟩ := at_cursor hAt' hnext hdet
    have hgpr : t.regs.gpr = (s.regs.gpr.setIfInBounds 13 a.d2).setIfInBounds 16 a.d3 := res.gpr
    refine ⟨1, t, run, hAt', halfOutput_carry hW run, hlow,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, framePreserved_set2 hFr res.sp hgpr (Or.inl (by decide)) (Or.inl (by decide))⟩
    · rw [hgpr, gpr_set_ne (by decide) (by decide), gpr_set_ne (by decide) (by decide)]; exact hx0
    · rw [hgpr, gpr_set_ne (by decide) (by decide), gpr_set_ne (by decide) (by decide)]; exact hx8
    · rw [hgpr, gpr_set_ne (by decide) (by decide), gpr_set_ne (by decide) (by decide)]; exact hx12
    · rw [hgpr, gpr_set_ne (by decide) (by decide), gpr_set_ne (by decide) (by decide)]; exact hx9
    · rw [hgpr, gpr_set_ne (by decide) (by decide), gpr_set_ne (by decide) (by decide)]; exact hx10
    · rw [hgpr, gpr_set_ne (by decide) (by decide), gpr_set_ne (by decide) (by decide)]; exact hx11
    · rw [hgpr, gpr_set_ne (by decide) (by decide), gpr_set_eq (by decide)]
    · rw [hgpr, gpr_set_ne (by decide) (by decide), gpr_set_ne (by decide) (by decide)]; exact hx14
    · rw [hgpr, gpr_set_ne (by decide) (by decide), gpr_set_ne (by decide) (by decide)]; exact hx15
    · rw [hgpr, gpr_set_eq (by decide)]
  | 12 =>
    intro s hAt ⟨hW, hlow, hx0, hx8, hx12, hx9, hx10, hx11, hx13, hx14, hx15, hx16, hFr⟩
    obtain ⟨hpc, cur⟩ := at_cursor hAt hmem hdet
    have hg := regGuardOfCursor cur (by decide +kernel) cont12
    obtain ⟨t, _, _, res⟩ := orr cur.ready hg f12 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    obtain ⟨run, hAt'⟩ := stepReg good hmem hnext hpc cur cont12 res (by rw [res.out.1, hpc]; exact pcAt_step base entry 12)
    obtain ⟨_, cur'⟩ := at_cursor hAt' hnext hdet
    have hval : orrValue s f12 = (cmov r a flag).d1 := by
      rw [f12, orrX_val s 10#5 11#5 10#5 (by decide) (by decide)]; change s.regs.gpr[11] ||| s.regs.gpr[10] = _
      rw [hx11, hx10, cmov_limb_eq]; rfl
    have hgpr : t.regs.gpr = s.regs.gpr.setIfInBounds 10 (cmov r a flag).d1 := by
      have h := res.out.2.1; rw [hval] at h; exact h
    refine ⟨1, t, run, hAt', halfOutput_carry hW run, hlow,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, framePreserved_set hFr res.out.2.2.2.1 hgpr (Or.inl (by decide))⟩
    · rw [hgpr, gpr_set_ne (by decide) (by decide)]; exact hx0
    · rw [hgpr, gpr_set_ne (by decide) (by decide)]; exact hx8
    · rw [hgpr, gpr_set_ne (by decide) (by decide)]; exact hx12
    · rw [hgpr, gpr_set_ne (by decide) (by decide)]; exact hx9
    · rw [hgpr, gpr_set_eq (by decide)]
    · rw [hgpr, gpr_set_ne (by decide) (by decide)]; exact hx13
    · rw [hgpr, gpr_set_ne (by decide) (by decide)]; exact hx14
    · rw [hgpr, gpr_set_ne (by decide) (by decide)]; exact hx15
    · rw [hgpr, gpr_set_ne (by decide) (by decide)]; exact hx16
  | 13 =>
    intro s hAt ⟨hW, hlow, hx0, hx8, hx12, hx9, hx10, hx13, hx14, hx15, hx16, hFr⟩
    obtain ⟨hpc, cur⟩ := at_cursor hAt hmem hdet
    have hva : pairVa f13 s = rPtr := by
      unfold pairVa; rw [baseVal_gpr (by decide), show StpOffset.offset f13 = 0#64 by decide]; simp [f13, hx0]
    have hg : WriteHalfGuard s (words 13) f13.Rn (pairVa f13 s) (IsaWitness.Forms.Impl.LdstKit.pbytes2 64) := by
      rw [hva]
      exact ⟨by decide +kernel,avoids_of_continues cont13,cur.bt,cur.small,cur.sep,hW.1.alias,
        by intro h; simp [f13] at h, hW.1.wr,hW.2.2.1,hW.2.2.2.2.1,hW.1.low⟩
    obtain ⟨t, _, _, post, _⟩ := stpOffHalfF cur.ready f13 (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) hg
    have hd9 : IsaWitness.Forms.Impl.LdstKit.storeData 64 f13.Rt s.regs = (cmov r a flag).d0 := by
      simp [IsaWitness.Forms.Impl.LdstKit.storeData, f13, hx9]
    have hd10 : IsaWitness.Forms.Impl.LdstKit.storeData 64 f13.Rt2 s.regs = (cmov r a flag).d1 := by
      simp [IsaWitness.Forms.Impl.LdstKit.storeData, f13, hx10]
    rw [hva, hd9, hd10] at post
    obtain ⟨run, hAt'⟩ := stepPairStore good hmem hnext hpc cur cont13 post (by rw [post.pc, hpc]; exact pcAt_step base entry 13) hW.2.2.2.2.2.2.1
    obtain ⟨_, cur'⟩ := at_cursor hAt' hnext hdet
    refine ⟨1, t, run, hAt',
      ldpView_of_pairPost run cur' post hW.2.2.1 (by omega),
      halfOutput_carry hW run, hlow,
      by rw [post.gpr]; exact hx0, by rw [post.gpr]; exact hx8, by rw [post.gpr]; exact hx12,
      by rw [post.gpr]; exact hx13, by rw [post.gpr]; exact hx14, by rw [post.gpr]; exact hx15,
      by rw [post.gpr]; exact hx16,
      ⟨post.sp.trans hFr.1, fun r' hr' h19 => by rw [post.gpr]; exact hFr.2 r' hr' h19⟩⟩
  | 14 =>
    intro s hAt ⟨hLo, hW, hlow, hx0, hx8, hx12, hx13, hx14, hx15, hx16, hFr⟩
    obtain ⟨hpc, cur⟩ := at_cursor hAt hmem hdet
    have hg := regGuardOfCursor cur (by decide +kernel) cont14
    obtain ⟨t, _, _, res⟩ := andReg cur.ready hg f14 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    obtain ⟨run, hAt'⟩ := stepReg good hmem hnext hpc cur cont14 res (by rw [res.out.1, hpc]; exact pcAt_step base entry 14)
    obtain ⟨_, cur'⟩ := at_cursor hAt' hnext hdet
    have hval : logicalValue .LogicalOp_AND false (LogicalShift.And.operands f14) s = r.d2 &&& ((flag &&& 1#64) - 1#64) := by
      rw [f14, andX_val s 8#5 14#5 9#5 (by decide) (by decide)]; change s.regs.gpr[14] &&& s.regs.gpr[8] = _; rw [hx14, hx8]
    have hgpr : t.regs.gpr = s.regs.gpr.setIfInBounds 9 (r.d2 &&& ((flag &&& 1#64) - 1#64)) := by
      have h := res.out.2.1; rw [hval] at h; exact h
    refine ⟨1, t, run, hAt', ldpView_of_noWrite hLo run cur' (fun q _ => res.frame q),
      halfOutput_carry hW run, hlow,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, framePreserved_set hFr res.out.2.2.2.1 hgpr (Or.inl (by decide))⟩
    · rw [hgpr, gpr_set_ne (by decide) (by decide)]; exact hx0
    · rw [hgpr, gpr_set_ne (by decide) (by decide)]; exact hx8
    · rw [hgpr, gpr_set_ne (by decide) (by decide)]; exact hx12
    · rw [hgpr, gpr_set_eq (by decide)]
    · rw [hgpr, gpr_set_ne (by decide) (by decide)]; exact hx13
    · rw [hgpr, gpr_set_ne (by decide) (by decide)]; exact hx15
    · rw [hgpr, gpr_set_ne (by decide) (by decide)]; exact hx16
  | 15 =>
    intro s hAt ⟨hLo, hW, hlow, hx0, hx8, hx12, hx9, hx13, hx15, hx16, hFr⟩
    obtain ⟨hpc, cur⟩ := at_cursor hAt hmem hdet
    have hg := regGuardOfCursor cur (by decide +kernel) cont15
    obtain ⟨t, _, _, res⟩ := andReg cur.ready hg f15 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    obtain ⟨run, hAt'⟩ := stepReg good hmem hnext hpc cur cont15 res (by rw [res.out.1, hpc]; exact pcAt_step base entry 15)
    obtain ⟨_, cur'⟩ := at_cursor hAt' hnext hdet
    have hval : logicalValue .LogicalOp_AND false (LogicalShift.And.operands f15) s = r.d3 &&& ((flag &&& 1#64) - 1#64) := by
      rw [f15, andX_val s 8#5 15#5 8#5 (by decide) (by decide)]; change s.regs.gpr[15] &&& s.regs.gpr[8] = _; rw [hx15, hx8]
    have hgpr : t.regs.gpr = s.regs.gpr.setIfInBounds 8 (r.d3 &&& ((flag &&& 1#64) - 1#64)) := by
      have h := res.out.2.1; rw [hval] at h; exact h
    refine ⟨1, t, run, hAt', ldpView_of_noWrite hLo run cur' (fun q _ => res.frame q),
      halfOutput_carry hW run, hlow,
      ?_, ?_, ?_, ?_, ?_, ?_, framePreserved_set hFr res.out.2.2.2.1 hgpr (Or.inl (by decide))⟩
    · rw [hgpr, gpr_set_ne (by decide) (by decide)]; exact hx0
    · rw [hgpr, gpr_set_eq (by decide)]
    · rw [hgpr, gpr_set_ne (by decide) (by decide)]; exact hx12
    · rw [hgpr, gpr_set_ne (by decide) (by decide)]; exact hx9
    · rw [hgpr, gpr_set_ne (by decide) (by decide)]; exact hx13
    · rw [hgpr, gpr_set_ne (by decide) (by decide)]; exact hx16
  | 16 =>
    intro s hAt ⟨hLo, hW, hlow, hx0, hx8, hx12, hx9, hx13, hx16, hFr⟩
    obtain ⟨hpc, cur⟩ := at_cursor hAt hmem hdet
    have hg := regGuardOfCursor cur (by decide +kernel) cont16
    obtain ⟨t, _, _, res⟩ := andReg cur.ready hg f16 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    obtain ⟨run, hAt'⟩ := stepReg good hmem hnext hpc cur cont16 res (by rw [res.out.1, hpc]; exact pcAt_step base entry 16)
    obtain ⟨_, cur'⟩ := at_cursor hAt' hnext hdet
    have hval : logicalValue .LogicalOp_AND false (LogicalShift.And.operands f16) s = a.d2 &&& (0#64 - (flag &&& 1#64)) := by
      rw [f16, andX_val s 12#5 13#5 10#5 (by decide) (by decide)]; change s.regs.gpr[13] &&& s.regs.gpr[12] = _; rw [hx13, hx12]
    have hgpr : t.regs.gpr = s.regs.gpr.setIfInBounds 10 (a.d2 &&& (0#64 - (flag &&& 1#64))) := by
      have h := res.out.2.1; rw [hval] at h; exact h
    refine ⟨1, t, run, hAt', ldpView_of_noWrite hLo run cur' (fun q _ => res.frame q),
      halfOutput_carry hW run, hlow,
      ?_, ?_, ?_, ?_, ?_, ?_, framePreserved_set hFr res.out.2.2.2.1 hgpr (Or.inl (by decide))⟩
    · rw [hgpr, gpr_set_ne (by decide) (by decide)]; exact hx0
    · rw [hgpr, gpr_set_ne (by decide) (by decide)]; exact hx8
    · rw [hgpr, gpr_set_ne (by decide) (by decide)]; exact hx12
    · rw [hgpr, gpr_set_ne (by decide) (by decide)]; exact hx9
    · rw [hgpr, gpr_set_eq (by decide)]
    · rw [hgpr, gpr_set_ne (by decide) (by decide)]; exact hx16
  | 17 =>
    intro s hAt ⟨hLo, hW, hlow, hx0, hx8, hx12, hx9, hx10, hx16, hFr⟩
    obtain ⟨hpc, cur⟩ := at_cursor hAt hmem hdet
    have hg := regGuardOfCursor cur (by decide +kernel) cont17
    obtain ⟨t, _, _, res⟩ := orr cur.ready hg f17 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    obtain ⟨run, hAt'⟩ := stepReg good hmem hnext hpc cur cont17 res (by rw [res.out.1, hpc]; exact pcAt_step base entry 17)
    obtain ⟨_, cur'⟩ := at_cursor hAt' hnext hdet
    have hval : orrValue s f17 = (cmov r a flag).d2 := by
      rw [f17, orrX_val s 9#5 10#5 9#5 (by decide) (by decide)]; change s.regs.gpr[10] ||| s.regs.gpr[9] = _
      rw [hx10, hx9, cmov_limb_eq]; rfl
    have hgpr : t.regs.gpr = s.regs.gpr.setIfInBounds 9 (cmov r a flag).d2 := by
      have h := res.out.2.1; rw [hval] at h; exact h
    refine ⟨1, t, run, hAt', ldpView_of_noWrite hLo run cur' (fun q _ => res.frame q),
      halfOutput_carry hW run, hlow,
      ?_, ?_, ?_, ?_, ?_, framePreserved_set hFr res.out.2.2.2.1 hgpr (Or.inl (by decide))⟩
    · rw [hgpr, gpr_set_ne (by decide) (by decide)]; exact hx0
    · rw [hgpr, gpr_set_ne (by decide) (by decide)]; exact hx8
    · rw [hgpr, gpr_set_ne (by decide) (by decide)]; exact hx12
    · rw [hgpr, gpr_set_eq (by decide)]
    · rw [hgpr, gpr_set_ne (by decide) (by decide)]; exact hx16
  | 18 =>
    intro s hAt ⟨hLo, hW, hlow, hx0, hx8, hx12, hx9, hx16, hFr⟩
    obtain ⟨hpc, cur⟩ := at_cursor hAt hmem hdet
    have hg := regGuardOfCursor cur (by decide +kernel) cont18
    obtain ⟨t, _, _, res⟩ := andReg cur.ready hg f18 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    obtain ⟨run, hAt'⟩ := stepReg good hmem hnext hpc cur cont18 res (by rw [res.out.1, hpc]; exact pcAt_step base entry 18)
    obtain ⟨_, cur'⟩ := at_cursor hAt' hnext hdet
    have hval : logicalValue .LogicalOp_AND false (LogicalShift.And.operands f18) s = a.d3 &&& (0#64 - (flag &&& 1#64)) := by
      rw [f18, andX_val s 12#5 16#5 10#5 (by decide) (by decide)]; change s.regs.gpr[16] &&& s.regs.gpr[12] = _; rw [hx16, hx12]
    have hgpr : t.regs.gpr = s.regs.gpr.setIfInBounds 10 (a.d3 &&& (0#64 - (flag &&& 1#64))) := by
      have h := res.out.2.1; rw [hval] at h; exact h
    refine ⟨1, t, run, hAt', ldpView_of_noWrite hLo run cur' (fun q _ => res.frame q),
      halfOutput_carry hW run, hlow,
      ?_, ?_, ?_, ?_, framePreserved_set hFr res.out.2.2.2.1 hgpr (Or.inl (by decide))⟩
    · rw [hgpr, gpr_set_ne (by decide) (by decide)]; exact hx0
    · rw [hgpr, gpr_set_ne (by decide) (by decide)]; exact hx8
    · rw [hgpr, gpr_set_ne (by decide) (by decide)]; exact hx9
    · rw [hgpr, gpr_set_eq (by decide)]
  | 19 =>
    intro s hAt ⟨hLo, hW, hlow, hx0, hx8, hx9, hx10, hFr⟩
    obtain ⟨hpc, cur⟩ := at_cursor hAt hmem hdet
    have hg := regGuardOfCursor cur (by decide +kernel) cont19
    obtain ⟨t, _, _, res⟩ := orr cur.ready hg f19 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    obtain ⟨run, hAt'⟩ := stepReg good hmem hnext hpc cur cont19 res (by rw [res.out.1, hpc]; exact pcAt_step base entry 19)
    obtain ⟨_, cur'⟩ := at_cursor hAt' hnext hdet
    have hval : orrValue s f19 = (cmov r a flag).d3 := by
      rw [f19, orrX_val s 8#5 10#5 8#5 (by decide) (by decide)]; change s.regs.gpr[10] ||| s.regs.gpr[8] = _
      rw [hx10, hx8, cmov_limb_eq]; rfl
    have hgpr : t.regs.gpr = s.regs.gpr.setIfInBounds 8 (cmov r a flag).d3 := by
      have h := res.out.2.1; rw [hval] at h; exact h
    refine ⟨1, t, run, hAt', ldpView_of_noWrite hLo run cur' (fun q _ => res.frame q),
      halfOutput_carry hW run, hlow,
      ?_, ?_, ?_, framePreserved_set hFr res.out.2.2.2.1 hgpr (Or.inl (by decide))⟩
    · rw [hgpr, gpr_set_ne (by decide) (by decide)]; exact hx0
    · rw [hgpr, gpr_set_ne (by decide) (by decide)]; exact hx9
    · rw [hgpr, gpr_set_eq (by decide)]
  | 20 =>
    intro s hAt ⟨hLo, hW, hlow, hx0, hx9, hx8, hFr⟩
    obtain ⟨hpc, cur⟩ := at_cursor hAt hmem hdet
    have hva : pairVa f20 s = rPtr + 16#64 := by
      unfold pairVa; rw [baseVal_gpr (by decide), show StpOffset.offset f20 = 16#64 by decide]; simp [f20, hx0]
    have hg : WriteHalfGuard s (words 20) f20.Rn (pairVa f20 s) (IsaWitness.Forms.Impl.LdstKit.pbytes2 64) := by
      rw [hva]
      exact ⟨by decide +kernel,avoids_of_continues cont20,cur.bt,cur.small,cur.sep,hW.2.1.alias,
        by intro h; simp [f20] at h, hW.2.1.wr,hW.2.2.2.1,hW.2.2.2.2.2.1,hW.2.1.low⟩
    obtain ⟨t, _, _, post, _⟩ := stpOffHalfF cur.ready f20 (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) hg
    have hd9 : IsaWitness.Forms.Impl.LdstKit.storeData 64 f20.Rt s.regs = (cmov r a flag).d2 := by
      simp [IsaWitness.Forms.Impl.LdstKit.storeData, f20, hx9]
    have hd8 : IsaWitness.Forms.Impl.LdstKit.storeData 64 f20.Rt2 s.regs = (cmov r a flag).d3 := by
      simp [IsaWitness.Forms.Impl.LdstKit.storeData, f20, hx8]
    rw [hva, hd9, hd8] at post
    obtain ⟨run, hAt'⟩ := stepPairStore good hmem hnext hpc cur cont20 post (by rw [post.pc, hpc]; exact pcAt_step base entry 20) hW.2.2.2.2.2.2.2
    obtain ⟨_, cur'⟩ := at_cursor hAt' hnext hdet
    have hlow16 : (rPtr + 16#64).toNat + 16 ≤ 2 ^ 55 := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    refine ⟨1, t, run, hAt',
      ⟨ldpView_of_pairPost_disj hLo run cur' post (limbs4_halves_disj hlow),
       ldpView_of_pairPost run cur' post hW.2.2.2.1 hlow16⟩,
      ⟨post.sp.trans hFr.1, fun r' hr' h19 => by rw [post.gpr]; exact hFr.2 r' hr' h19⟩⟩
  | i + 21 => exact absurd hi (by change ¬ (i + 21 + 1 < 22); omega)

theorem ct_sc_cmov_contract (E : Env) (good : E.Safe)
    (hdet : ∀ p w₁ w₂, E.code p w₁ → E.code p w₂ → w₁ = w₂)
    (base : BitVec 64) (hcode : CodeAt E base listing)
    (rPtr aPtr flag : BitVec 64) (r a : Limbs4)
    (g₀ : Vector (BitVec 64) 31) (sp₀ : BitVec 64) :
    Contract E (pcAt base 0) (pcAt base (count - 1))
      (Inv E rPtr aPtr flag r a g₀ sp₀ 0) (Inv E rPtr aPtr flag r a g₀ sp₀ (count - 1)) := by
  refine Contract.conseq ?_ (ct_sc_cmov_half E good hdet base hcode rPtr aPtr flag r a g₀ sp₀) (fun _ h => h)
  rintro s ⟨hr,ha,w,rest⟩
  exact ⟨hr,ha,w.half,rest⟩

end CertiFFI.Programs.Signer.Function.CTKernel.Scalar.CtScCmov
end
