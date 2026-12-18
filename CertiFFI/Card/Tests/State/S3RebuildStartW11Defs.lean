/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Tests.State.W11.RamDefs
public import IsaWitness.Arch.Interface.Translate.View

@[expose] public noncomputable section

namespace CertiFFI.Card.Rules.Release.Export.S3RebuildStartW11

open IsaWitness.Std
open IsaWitness.Std.Translate

open CertiFFI.Card.Tests.State.W11

set_option autoImplicit false

/-- The EL0 read of VA `i` hits PA `0x20000 + i` with no update, its fetch is mapped, and the
configuration's output size is below 56 bits. -/
def chk (i : Nat) : Option Cfg → Bool
  | some cc => (match okResult (translate cc byte ⟨false, true, false, true⟩ (BitVec.ofNat 64 i))
      with | some (pa, u) => pa == 0x20000 + i && u.isNone | none => false) &&
    (okResult (translate cc byte ⟨true, false, false, true⟩ (BitVec.ofNat 64 i))).isSome &&
    decide (cc.oaBits < 56)
  | none => false

end CertiFFI.Card.Rules.Release.Export.S3RebuildStartW11
