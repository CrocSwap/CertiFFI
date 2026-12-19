/- SPDX-License-Identifier: Apache-2.0 -/
module

@[expose] public section
namespace CertiFFI.Programs.Signer.Function.Card.LessThanBit.CT0EntryWitness
set_option autoImplicit false

/-- The witness's secret set: the 32 limb bytes' PAs. -/
def secW (q : Nat) : Prop := 0x20008 ≤ q ∧ q < 0x20028

end CertiFFI.Programs.Signer.Function.Card.LessThanBit.CT0EntryWitness
