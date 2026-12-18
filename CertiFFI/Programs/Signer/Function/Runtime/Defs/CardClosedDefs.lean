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

/-- All virtual addresses sharing bits 55..0 with a byte in `P`.
The v0.1 interface has no KitMem tag closure. -/
def SignerTagClosed (P : VA → Prop) (va : VA) : Prop :=
  ∃ w : VA, w.toNat % 2^56 = va.toNat % 2^56 ∧ P w

/-- The low-half bytes preserved during a signer card window. With TBI0
enabled, a kernel write to vvar or to an rseq kernel field can change
content at every top-byte alias. Excluding the entire alias classes gives
the tag interior of the raw footprint. The exclusion applies independently
of the current TCR. The card still requires each accessed byte to lie in
this footprint, and ViewKept still requires content equality there. -/
def SignerFootprint (r : LaunchRecord) (va : VA) : Prop :=
  va.getLsbD 55 = false ∧
    ¬ SignerTagClosed (InRange r.vvar OSWitness.Linux.vvarLen) va ∧
    ¬ SignerTagClosed (InBuffers (OSWitness.Linux.linuxRseq r.rseqArea).kernelFields) va

/-- **The fixed v1 deployment** of the signer (OSW `v1Deploy`, D2052/D2055 form): GB10 chip at
the measured EL0 ID view `F₀`, its agreement theorem, `v1Maintains`. `path`, `fp`, `F₀`,
`Executes` are the deployment's parameters. -/
abbrev signerD (r : LaunchRecord) (path : List UInt8) (fp : State → List Buffer)
    (F₀ : ArmFull.Feature → Bool) (E : RealRun → Prop) : DeploymentConstraints r.os :=
  OSWitness.Deploy.V1.v1Deploy r.os path fp (OSWitness.Standard.V1Cfg.gb10Chip F₀)
    (OSWitness.Standard.V1Cfg.gb10Chip_agree F₀ _)
    (fun _ _ _ hR hQ hC hE => OSWitness.Standard.V1Cfg.v1Maintains hR hQ hC hE) E

end CertiFFI.Programs.Signer.Runtime
