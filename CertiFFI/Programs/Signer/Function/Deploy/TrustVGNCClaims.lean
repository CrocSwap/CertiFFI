/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Deploy.TrustVGNC
/-!
# CertiFFI.Deploy.TrustVGNCClaims (row V, claim first)

The family forms of contract claims 1 and 2, as OPEN statements (`def … : Prop`), each to be
replaced by a theorem of the SAME type.
* `trustVGPNC_of_trustVGP_claim` (claim 1, family form): `TrustVGP → TrustVGPNC` (sanity: the
  contract-scope weakening is a weakening).
* `trustVGNC_of_contract_claim` (claim 2, family form; row V's generic part): `Contract` with the
  family's repack (`GRepack`) and the program-side admissibility (`GAdmissible`) gives
  `TrustVGPNC`, with the contract's launch pin as the per-view fact.
-/
@[expose] public section
set_option autoImplicit false

namespace CertiFFI.Programs.Signer.Function.Deploy
open IsaWitness.Std IsaWitness.ModelIface.Model IsaWitness.Std.UserView
open OSWitness.Machine OSWitness.Contract OSWitness.Standard OSWitness.Deploy
open CertiFFI.Programs.Signer.Function.Card.LessThanBit

/-- **OPEN (claim 1, family form).** `TrustVGP → TrustVGPNC`. -/
def trustVGPNC_of_trustVGP_claim : Prop :=
  ∀ (vvar vdso : VA) (fa : List (List Nat) → Nat → (Fin 6 → BitVec 64) → SeccompAction)
    (real : Type) [SailReal real] (D : DeploymentConstraints (OSWitness.Linux.linuxOS vvar vdso fa))
    (tidOf : Nat → Nat) (main : Nat) (lb : BitVec 64) (sealOff : Nat) (E : Type)
    (Entry : E → UserSide → Prop) (retOf : E → VA) (F : E → VA → Prop) (Sys : E → State → Prop)
    (L : RealRun → OSWitness.Linux.LinuxK → List State → List OSWitness.Linux.LinuxK → Prop),
    CertiFFI.Programs.Signer.Function.Card.TrustVG.TrustVGP vvar vdso fa real D tidOf main lb sealOff Entry retOf F
      Sys L →
    TrustVGPNC vvar vdso fa real D tidOf main lb sealOff Entry retOf F Sys L

/-- **OPEN (claim 2, family form; row V generic).** The contract under launcher `L` and pin
`Pin`, the family's repack and its admissibility give the family's non-call trust with the pin
in the same view. -/
def trustVGNC_of_contract_claim : Prop :=
  ∀ (vvar vdso : VA) (fa : List (List Nat) → Nat → (Fin 6 → BitVec 64) → SeccompAction)
    (real : Type) [SailReal real] (D : DeploymentConstraints (OSWitness.Linux.linuxOS vvar vdso fa))
    (tidOf : Nat → Nat) (main : Nat) (L : Launcher)
    (Pin : RealRun → OSWitness.Linux.LinuxK → List State → Prop) (lb : BitVec 64) (sealOff : Nat)
    (E : Type) (Entry : E → UserSide → Prop) (retOf : E → VA) (Rd Rx Rw F : E → VA → Prop)
    (Sys : E → State → Prop),
    GRepack Rd Rx Rw Sys →
    GAdmissible vvar vdso fa real D tidOf main L lb sealOff Entry retOf Rd Rx Rw F →
    Contract vvar vdso fa real D tidOf main L Pin →
    TrustVGPNC vvar vdso fa real D tidOf main lb sealOff Entry retOf F Sys
      (fun x k0 ys _ => Pin x k0 ys)

end CertiFFI.Programs.Signer.Function.Deploy
