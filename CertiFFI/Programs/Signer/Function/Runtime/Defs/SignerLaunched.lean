/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Runtime.Defs.PremiseM2
/-!
# CertiFFI.Programs.Signer.Runtime.SignerLaunched

The TrustV image binding (Doug YES 21:05Z; row D-SIGNERLAUNCH, runtime-arch): `SignerLaunched r real
D` says every view of every admitted run whose launch PC is the signer's entry at the launch
record's base `r.base` starts with the whole signer image there (`ImageAtLaunch`: the PT_LOAD file
bytes, the zero tails, the entry PC). The base is a HYPOTHESIS (reviewer-3 L1: under ASLR each run
loads at its own base, so the unrestricted form is false). Its use with the lessThanBit card
(`card_v1C_launched`, scoped to runs launched at `r.base`, burn-3 MED) is in
`Function/Runtime/Proofs/CardLaunched.lean`.
-/
@[expose] public section

namespace CertiFFI.Programs.Signer.Runtime
open IsaWitness.Std.UserView.Abi IsaWitness.Std.Cycle.Call CertiFFI.Generic.Runtime
open OSWitness.Machine OSWitness.Contract OSWitness.Deploy OSWitness.Standard OSWitness.Linux
open OSWitness.Standard.Call
open IsaWitness.Std (State)
open Sail (SailReal)
set_option autoImplicit false

/-- **The signer is launched** (D-SIGNERLAUNCH): every view of every admitted run of `D` whose
launch PC is `r.base + e_entry` starts with the signer image at `r.base` (`ImageAtLaunch`). -/
def SignerLaunched (r : LaunchRecord) (real : Type) [SailReal real]
    (D : DeploymentConstraints r.os) : Prop :=
  ∀ x, D.Executes x → ∀ k0 ys ks, SeqViewV1Data r.os real D r.tidOf r.main x k0 ys ks →
    ∀ s0, prevState x r.main ys 0 = some s0 →
      (callProj r.os (.running k0 s0)).pc = r.base + BitVec.ofNat 64 SignerImage.entryOff →
      ImageAtLaunch r k0 s0

end CertiFFI.Programs.Signer.Runtime
