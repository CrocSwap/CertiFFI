/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Deploy.Contract
public import CertiFFI.Programs.Signer.Function.Runtime.Defs.T3Seal

@[expose] public noncomputable section
set_option autoImplicit false
namespace CertiFFI.Programs.Signer.Runtime.T3
open CertiFFI.Programs.Signer.Function.Deploy
open OSWitness.Machine OSWitness.Contract OSWitness.Standard OSWitness.Linux

/-- L18. One filter, in the order read from the pinned image. -/
def sealLauncher : Launcher := ⟨[SealFacts.filterWords]⟩

end CertiFFI.Programs.Signer.Runtime.T3
