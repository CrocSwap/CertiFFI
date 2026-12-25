/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Card.CTKernel.KernelExact
public import CertiFFI.Programs.Signer.Function.CTKernel.ECDSA.Facts.CurveSpec

/-! The statement of the exact signing claim without mathematical assumptions, alone in this file. The proof is in `Exact.lean`. -/
@[expose] public section
namespace CertiFFI.Programs.Signer.Function.Card.CTKernel
open CertiFFI.Card.Walk.FirstReturn CertiFFI.Card.Interrupt
open CertiFFI.Programs.Signer.Function.CTKernel.ECDSA
open CertiFFI.Programs.Signer.Function.Card.EcdsaSign
open CertiFFI.Programs.Signer.Runtime (LaunchRecord)
open OSWitness.Machine OSWitness.Linux OSWitness.Standard
open IsaWitness.Std IsaWitness.Std.Cycle
set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 4000000

/-- The statement of `ctSignPageAddressExactFactsProved`, as a definition, so that it can be read and compared without the proof.
The docstring of that theorem says what it means. The only conditions are those inside `CtSignExactContract`. -/
def CtSignPageAddressExactFactsProvedStatement : Prop :=
  ∀ (page : Nat)
    (r : LaunchRecord) (regs : KernelInputs.Registers) (F : ArmFull.Feature → Bool)
    (ctx : Fin 200 → UInt8) (sk msg : Fin 32 → UInt8) (nd : Option (Fin 32 → UInt8))
    (k : LinuxK) (s : State),
    CtSignExactContract Replay.limit r
      (KernelImage.layoutAt (KernelImage.pageBase page) (KernelImage.pageBase_aligned page)) (KernelInputs.args regs)
      KernelImage.image F Facts.curveSpec
      (nonceRfc6979_as_nonceCallee
        (Nonce.indexedAt (KernelImage.layoutAt (KernelImage.pageBase page) (KernelImage.pageBase_aligned page))
          (KernelInputs.args regs) KernelImage.image r))
      (Sha.buffer 200 ctx) (Sha.buffer 32 sk) (Sha.buffer 32 msg) (nd.map (Sha.buffer 32)) k s

end CertiFFI.Programs.Signer.Function.Card.CTKernel
end
