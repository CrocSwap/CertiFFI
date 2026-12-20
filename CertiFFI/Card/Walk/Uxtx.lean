/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Step.LdrRegOff

/-! `UXTX` with shift 2 for indexed 32-bit load walks, via `Step.LdrRegOff`. -/
@[expose] public section
namespace CertiFFI.Card.Walk
set_option autoImplicit false

theorem regValue_uxtx2 (v : BitVec 64) :
    IsaWitness.Std.Forms.AddSubExtend.regValue (IsaWitness.Forms.Impl.Forms.AddSubExtend.kind 3#3)
      2 v = v <<< 2 :=
  IsaWitness.ModelIface.Decode.Export.KitExtendM.regValue_uxtx 2 (by decide) v

end CertiFFI.Card.Walk
end
