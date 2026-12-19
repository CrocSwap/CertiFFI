/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Card.LessThanBit.Defs

@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Function.Card.LessThanBit
open IsaWitness.Std IsaWitness.ModelIface.Model IsaWitness.Std.Translate
set_option autoImplicit false

/-- The two 32-byte limb objects the LDPs read: `[pa + 8, pa + 40)` holds `a0 … a3`, and
`[pb + 8, pb + 40)` holds `b0 … b3`. -/
def DataImage (pa pb a0 a1 a2 a3 b0 b1 b2 b3 : BitVec 64) (s : State) : Prop :=
  ∀ i, i < 32 →
    el0ReadByte? s (pa + 8 + BitVec.ofNat 64 i) = some (limbByte a0 a1 a2 a3 i) ∧
    el0ReadByte? s (pb + 8 + BitVec.ofNat 64 i) = some (limbByte b0 b1 b2 b3 i)

end CertiFFI.Programs.Signer.Function.Card.LessThanBit
