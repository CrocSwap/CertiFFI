/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Card.LessThanBit.FrameRegisters
public import CertiFFI.Card.OS.Standard.V1AbiDefs

@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Function.Card.LessThanBit
open OSWitness.Contract
set_option autoImplicit false

/-- The register frame at the ABI view. -/
def RegFrameU (u0 u : UserSide) : Prop :=
  (∀ i : Fin 31, i.val ∉ WriteSet → (CertiFFI.Card.OS.Standard.abiView u).gpr i = (CertiFFI.Card.OS.Standard.abiView u0).gpr i) ∧
    (CertiFFI.Card.OS.Standard.abiView u).sp = (CertiFFI.Card.OS.Standard.abiView u0).sp ∧ ∀ i : Fin 32, (CertiFFI.Card.OS.Standard.abiView u).vlow i = (CertiFFI.Card.OS.Standard.abiView u0).vlow i

end CertiFFI.Programs.Signer.Function.Card.LessThanBit
