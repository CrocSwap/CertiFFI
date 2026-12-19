/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Rules.Release.Export.KitL1Bits

@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Function.Evidence.Release.Function.IsCanonical
open CertiFFI.Card.Rules.Release.Export
set_option autoImplicit false

/-- The `ORR` result at fields `x`. -/
abbrev orrV (x : IsaWitness.Forms.Impl.Forms.LogicalShift.Orr.Fields) (g : Vector (BitVec 64) 31) :
    BitVec 64 :=
  (IsaWitness.Forms.Impl.Forms.LogicalShift.result .LogicalOp_ORR false
      (IsaWitness.Forms.Impl.Forms.LogicalShift.Orr.operands x) (KitL1.onGpr
      g)).1

end CertiFFI.Programs.Signer.Function.Evidence.Release.Function.IsCanonical
