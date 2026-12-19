/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbSealWitnessState

@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbSealWitnessCT0
open IsaWitness.Std IsaWitness.ModelIface.Model IsaWitness.Std.Translate
open CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbSealWitness (byteC)
set_option autoImplicit false

/-- The per-word check: the fetch of word `j` (VA `0x80 + 4 j`) hits PA `0x20080 + 4 j`. -/
def fetchChk (j : Nat) : Option Cfg → Bool
  | some cc => match okResult (translate cc byteC ⟨true, false, false, true⟩
      (BitVec.ofNat 64 (0x80 + 4 * j))) with
    | some (pa, _) => pa == 0x20080 + 4 * j
    | none => false
  | none => false

end CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbSealWitnessCT0
