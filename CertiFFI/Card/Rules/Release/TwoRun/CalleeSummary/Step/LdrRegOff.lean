/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Step.LdrRegKit
public import IsaWitness.ModelIface.Decode.Export.KitExtendM
/-!
# `Step.LdrRegOff`: the `UXTX`/`LSL` register offset in GPR terms (D2458)

`KitLoadReg.regOff Rm (kind 3#3) sh r` (the offset of `LDR Xt, [Xn, Xm{, LSL #sh}]`) is
`rd64 Rm r <<< sh` for `sh ≤ 4`, via the model-side `KitExtendM.regValue_uxtx` (C9: no model
unfolding here; `Forms.AddSubExtend.regValue` and `kind 3#3 = UXTX` are definitional):
* `regOff_uxtx`: the generic form;
* `regOff_lsl0`, `regOff_lsl3`: no shift (`ldr x8, [x8, x9]`) and `LSL #3`
  (`ldr x0, [x8, x10, lsl #3]`).
-/
@[expose] public section
namespace CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Step.KitLoadReg
open IsaWitness.Forms.Impl
set_option autoImplicit false

/-- **The `UXTX`/`LSL` register offset**: `X[Rm] <<< sh`. -/
theorem regOff_uxtx (Rm : BitVec 5) (sh : Nat) (hsh : sh ≤ 4)
    (r : IsaWitness.ModelIface.Model.Regs) :
    regOff Rm (IsaWitness.Forms.Impl.Forms.AddSubExtend.kind 3#3) sh r =
      IsaWitness.Forms.Impl.Forms.AddSubShift.rd64 Rm r <<< sh :=
  IsaWitness.ModelIface.Decode.Export.KitExtendM.regValue_uxtx sh hsh _

/-- The unshifted register offset (`[Xn, Xm]`): `X[Rm]`. -/
theorem regOff_lsl0 (Rm : BitVec 5) (r : IsaWitness.ModelIface.Model.Regs) :
    regOff Rm (IsaWitness.Forms.Impl.Forms.AddSubExtend.kind 3#3) 0 r =
      IsaWitness.Forms.Impl.Forms.AddSubShift.rd64 Rm r := by
  rw [regOff_uxtx Rm 0 (by omega) r]
  simp

/-- The `LSL #3` register offset (`[Xn, Xm, lsl #3]`): `X[Rm] <<< 3`. -/
theorem regOff_lsl3 (Rm : BitVec 5) (r : IsaWitness.ModelIface.Model.Regs) :
    regOff Rm (IsaWitness.Forms.Impl.Forms.AddSubExtend.kind 3#3) 3 r =
      IsaWitness.Forms.Impl.Forms.AddSubShift.rd64 Rm r <<< 3 :=
  regOff_uxtx Rm 3 (by omega) r

end CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Step.KitLoadReg
