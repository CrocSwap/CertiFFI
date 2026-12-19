/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Card.LessThanBit.WitnessRSeal
public import CertiFFI.Programs.Signer.Function.Card.LessThanBit.WitnessR.LaunchState

@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Function.Card.LessThanBit.WitnessR
open IsaWitness.Std IsaWitness.ModelIface.Model
set_option autoImplicit false

/-- The image's ELF entry at `lbW cardOff` (entry offset `entryOff`). -/
def pcL (cardOff entryOff : Nat) : BitVec 64 := lbW cardOff + BitVec.ofNat 64 entryOff

/-- The launch state at the ELF entry. -/
abbrev sL (cardOff entryOff : Nat) : State := sAt (pcL cardOff entryOff)

end CertiFFI.Programs.Signer.Function.Card.LessThanBit.WitnessR
