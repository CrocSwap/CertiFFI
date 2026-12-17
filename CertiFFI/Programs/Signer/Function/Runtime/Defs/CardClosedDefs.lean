/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Runtime.Defs.PremiseM2
public import OSWitness.Standard.V1Cfg
public import OSWitness.Deploy.V1
/-!
# CertiFFI.Programs.Signer.Runtime.CardClosedDefs

The definitions of the concrete lessThanBit claims (`Proofs/CardClosed`), split out for C-split
(a Proofs module declares no non-private def): the signer card footprint `SignerFootprint` and the
fixed v1 deployment `signerD`.
-/
@[expose] public noncomputable section
open IsaWitness.Std UserView OSWitness.Machine OSWitness.Contract OSWitness.Deploy
open OSWitness.Linux (linuxOS)

namespace CertiFFI.Programs.Signer.Runtime
set_option autoImplicit false

/-- **The signer card footprint** (boss 00:20Z): the user (low-half) bytes the environment keeps
during a card window, i.e. every low-half byte except the vvar pages (kernel timekeeping writes
them) and the kernel-written fields of the main thread's `struct rseq`. Evidence that no other
environment write touches it during the window: D-TRUSTV (ViewKept/LinuxQuiet; lazy-free pages
need no `MADV_FREE` by the signer). -/
def SignerFootprint (r : LaunchRecord) (va : VA) : Prop :=
  va.getLsbD 55 = false ∧ ¬ InRange r.vvar OSWitness.Linux.vvarLen va ∧
    ¬ InBuffers (OSWitness.Linux.linuxRseq r.rseqArea).kernelFields va

/-- **The fixed v1 deployment** of the signer (OSW `v1Deploy`, D2052/D2055 form): GB10 chip at
the measured EL0 ID view `F₀`, its agreement theorem, `v1Maintains`. `path`, `fp`, `F₀`,
`Executes` are the deployment's parameters. -/
abbrev signerD (r : LaunchRecord) (path : List UInt8) (fp : State → List Buffer)
    (F₀ : ArmFull.Feature → Bool) (E : RealRun → Prop) : DeploymentConstraints r.os :=
  OSWitness.Deploy.V1.v1Deploy r.os path fp (OSWitness.Standard.V1Cfg.gb10Chip F₀)
    (OSWitness.Standard.V1Cfg.gb10Chip_agree F₀ _)
    (fun _ _ _ hR hQ hC hE => OSWitness.Standard.V1Cfg.v1Maintains hR hQ hC hE) E

end CertiFFI.Programs.Signer.Runtime
