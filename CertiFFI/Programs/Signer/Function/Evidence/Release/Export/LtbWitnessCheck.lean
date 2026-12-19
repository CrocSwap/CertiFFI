/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbWitnessMemory

@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbWitness
open Sail ArmFull IsaWitness.ModelIface.Model IsaWitness.Std
open IsaWitness.Std.Translate
set_option autoImplicit false

/-- The per-byte check (W11's `chk` over `byteC`): the EL0 read of VA `i` hits PA `0x20000 + i`
with no update, the fetch is mapped, and the output size is below 56 bits. -/
def chkC (i : Nat) : Option Cfg → Bool
  | some cc => (match okResult (translate cc byteC ⟨false, true, false, true⟩ (BitVec.ofNat 64 i))
      with | some (pa, u) => pa == 0x20000 + i && u.isNone | none => false) &&
    (okResult (translate cc byteC ⟨true, false, false, true⟩ (BitVec.ofNat 64 i))).isSome &&
    decide (cc.oaBits < 56)
  | none => false

/-- The leaf check: the EL0 read leaf of VA `i` (if any) is not Device memory. -/
def leafChk (i : Nat) : Option Cfg → Bool
  | some c => match (translate c byteC ⟨false, true, false, true⟩ (BitVec.ofNat 64 i)).leaf with
    | some (_, _, d, _) => !(c.attrs ⟨false, true, false, true⟩ d.toNat).device
    | none => true
  | none => true

end CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbWitness
