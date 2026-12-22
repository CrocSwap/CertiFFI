/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Card.CTKernel.KernelTransport
public import CertiFFI.Programs.Signer.Function.Card.CTKernel.KernelInputs
public import CertiFFI.Programs.Signer.Function.Card.CTKernel.EnvelopeResult

public section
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

/-- Functional entry at the fixed ELF placement. Every input to the signed
contract has a data representation by the inverse laws in KernelInputs. -/
theorem ctSignKernel (hp : Secp.CoprimeP) (hf : Secp.FermatP) (cl : Secp.Closed hp)
    (ha : Secp.Assoc hp) (hs : Secp.VerifyKeySound hp cl ha)
    (r : LaunchRecord) (regs : KernelInputs.Registers) (F : ArmFull.Feature → Bool)
    (ctx : Fin 200 → UInt8) (sk msg : Fin 32 → UInt8) (nd : Option (Fin 32 → UInt8))
    (k : LinuxK) (s : State) :
    CtSignContract Replay.limit r KernelImage.layout (KernelInputs.args regs) KernelImage.image F
      (Secp.spec hp cl ha hs)
      (nonceRfc6979_as_nonceCallee
        (Nonce.indexedAt KernelImage.layout (KernelInputs.args regs) KernelImage.image r))
      (Sha.buffer 200 ctx) (Sha.buffer 32 sk) (Sha.buffer 32 msg) (nd.map (Sha.buffer 32)) k s := by
  rintro ⟨x, core⟩ acc
  rw [KernelImage.nonce]
  exact EnvelopeRows.recordedResult hf hs (Sha.buffer 200 ctx) (KernelImage.entry.mp x) core acc

end CertiFFI.Programs.Signer.Function.Card.CTKernel
end
