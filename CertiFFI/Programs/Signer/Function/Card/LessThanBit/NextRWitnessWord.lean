/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Card.LessThanBit.Defs

@[expose] public section
namespace CertiFFI.Programs.Signer.Function.Card.LessThanBit.NextRWitness
set_option autoImplicit false

/-- The card's word 0 as the fetch assembles it. -/
abbrev cw0 : BitVec 32 :=
  IsaWitness.Release.Export.CodeFetchView.codeWord (cb 0 0) (cb 0 1) (cb 0 2) (cb 0 3)

end CertiFFI.Programs.Signer.Function.Card.LessThanBit.NextRWitness
