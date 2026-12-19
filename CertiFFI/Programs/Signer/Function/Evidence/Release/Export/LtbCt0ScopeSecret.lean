/- SPDX-License-Identifier: Apache-2.0 -/
module

@[expose] public section
namespace CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbCt0Witness
set_option autoImplicit false

/-- The secret PAs: the two objects' limb bytes. -/
def secK (p : Nat) : Prop := (0x20008 ≤ p ∧ p < 0x20028) ∨ (0x20048 ≤ p ∧ p < 0x20068)

end CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbCt0Witness
