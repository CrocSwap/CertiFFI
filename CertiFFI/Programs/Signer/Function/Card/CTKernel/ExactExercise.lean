/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Card.CTKernel.ExactSign
public import CertiFFI.Programs.Signer.Function.Card.CTKernel.ModelExercise
import CertiFFI.Card.WitnessType

/-! One example for the exact signing claim: a constructed state at the load address 0xe19a13600000. The conclusion comes from
the theorem itself; no recorded run is part of this. The example shows that the premises about the machine can hold together. It does
not say whether this call ends with x0 = 1 or with x0 = 0. -/
@[expose] public section
namespace CertiFFI.Programs.Signer.Function.Card.CTKernel
open CertiFFI.Programs.Signer.Function.Card.EcdsaSign
open CertiFFI.Programs.Signer.Function.CTKernel.ECDSA
open OSWitness.Machine OSWitness.Linux OSWitness.Standard
open IsaWitness.Std IsaWitness.Std.Cycle
set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 4000000

/-- The machine is chosen before any mathematical assumption. Under the five assumptions, the exact conclusion holds for the
same machine. -/
theorem ctSignPageAddressExactExercise :
    phasec_witness_type% ctSignPageAddressExact [] [] assumingModels [
      "CertiFFI.Programs.Signer.Function.CTKernel.ECDSA.Secp.CoprimeP",
      "CertiFFI.Programs.Signer.Function.CTKernel.ECDSA.Secp.FermatP",
      "CertiFFI.Programs.Signer.Function.CTKernel.ECDSA.Secp.Closed",
      "CertiFFI.Programs.Signer.Function.CTKernel.ECDSA.Secp.Assoc",
      "CertiFFI.Programs.Signer.Function.CTKernel.ECDSA.Secp.VerifyKeySound"] := by
  obtain ⟨r, regs, F, sk, msg, nd, k, s, enter, access⟩ := ctSignEveryAddressPremises
  refine ⟨0xe19a13600, r, regs, F, fun _ => 0, sk, msg, nd, k, s, ⟨enter, access⟩, ?_⟩
  intro hp hf cl ha hs
  exact ModelExercise.exercises hp hf cl ha hs
    ⟨enter, access, ctSignPageAddressExact hp hf cl ha hs 0xe19a13600 r regs F (fun _ => 0) sk msg nd k s enter access⟩

end CertiFFI.Programs.Signer.Function.Card.CTKernel
end
