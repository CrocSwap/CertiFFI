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
def OldFootprint (r : LaunchRecord) (va : VA) : Prop :=
  va.getLsbD 55 = false ∧ ¬ InRange r.vvar OSWitness.Linux.vvarLen va ∧
    ¬ InBuffers (OSWitness.Linux.linuxRseq r.rseqArea).kernelFields va

