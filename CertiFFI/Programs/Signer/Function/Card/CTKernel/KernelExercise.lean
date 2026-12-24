/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Card.CTKernel.KernelClaim
public import CertiFFI.Programs.Signer.Function.Card.CTKernel.ModelExercise
import CertiFFI.Card.WitnessType

public section
attribute [local instance] CertiFFI.Programs.Signer.Function.Card.CTKernel.Load.signed
namespace CertiFFI.Programs.Signer.Function.Card.CTKernel
open CertiFFI.Programs.Signer.Function.Card.EcdsaSign
set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 4000000

/-- Choose a single machine tuple before any model hypotheses. The exercises
under those hypotheses reuse this entry, including its exact secret bytes. -/
theorem ctSignKernelExerciseAt (i : Fin 2) :
    phasec_witness_type% ctSignKernel [] [] assumingModels [
      "CertiFFI.Programs.Signer.Function.CTKernel.ECDSA.Secp.CoprimeP",
      "CertiFFI.Programs.Signer.Function.CTKernel.ECDSA.Secp.FermatP",
      "CertiFFI.Programs.Signer.Function.CTKernel.ECDSA.Secp.Closed",
      "CertiFFI.Programs.Signer.Function.CTKernel.ECDSA.Secp.Assoc",
      "CertiFFI.Programs.Signer.Function.CTKernel.ECDSA.Secp.VerifyKeySound"] := by
  refine ⟨Shared.r, KernelInputs.registers Shared.args, Shared.F, KernelLayout.byte Shared.ctx,
    KernelLayout.byte (Shared.key i), KernelLayout.byte Shared.msg, none, Shared.k, Shared.state i, ?_⟩
  rw [KernelInputs.args_registers, KernelInputs.bytes Shared.ctx,
    KernelInputs.bytes (Shared.key i), KernelInputs.bytes Shared.msg]
  have enter := And.intro (KernelImage.entry.mpr (Shared.x i)) (Shared.core i)
  have access := Shared.acc i
  refine ⟨⟨enter, access⟩, ?_⟩
  intro hp hf cl ha hs
  refine ModelExercise.exercises hp hf cl ha hs ⟨enter, access, ?_⟩
  rw [show Nonce.indexedAt KernelImage.layout Shared.args KernelImage.image Shared.r =
      Nonce.indexedLoad Shared.r Shared.args from KernelImage.nonce Shared.args Shared.r]
  exact EnvelopeRows.recordedExercise hf hs i

theorem ctSignKernelExercise :
    phasec_witness_type% ctSignKernel [] [] assumingModels [
      "CertiFFI.Programs.Signer.Function.CTKernel.ECDSA.Secp.CoprimeP",
      "CertiFFI.Programs.Signer.Function.CTKernel.ECDSA.Secp.FermatP",
      "CertiFFI.Programs.Signer.Function.CTKernel.ECDSA.Secp.Closed",
      "CertiFFI.Programs.Signer.Function.CTKernel.ECDSA.Secp.Assoc",
      "CertiFFI.Programs.Signer.Function.CTKernel.ECDSA.Secp.VerifyKeySound"] :=
  ctSignKernelExerciseAt 0

end CertiFFI.Programs.Signer.Function.Card.CTKernel
end
