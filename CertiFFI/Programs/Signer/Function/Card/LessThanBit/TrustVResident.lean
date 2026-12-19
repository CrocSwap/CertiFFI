/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Card.LessThanBit.TrustVFootprint
public import CertiFFI.Card.Bridge.Arch.Interface.Translate.View

@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Function.Card.LessThanBit
open IsaWitness.Std IsaWitness.ModelIface.Model IsaWitness.Std.Translate
set_option autoImplicit false

/-- **R1's residency, in view form.** Every byte of `Fc` is EL0-readable at `s'`, and every code
byte is EL0-fetchable. (The PA is free: a completed migration is allowed.) -/
def ResidentX (base pa pb : BitVec 64) (s' : State) : Prop :=
  (∀ va, InFc base pa pb va → (el0ReadByte? s' va).isSome) ∧
    ∀ j, j < 140 → (el0FetchPA? s' (base + BitVec.ofNat 64 j)).isSome

end CertiFFI.Programs.Signer.Function.Card.LessThanBit
