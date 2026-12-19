/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Rules.UserView.Interface.Abi
public import CertiFFI.Programs.Signer.Function.Card.LessThanBit.SuffixBody

@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Function.Card.LessThanBit
open CertiFFI.Card.Rules.Std.UserView.Abi
open IsaWitness.Std IsaWitness.ModelIface.Model IsaWitness.Std.Cycle IsaWitness.Std.UserView IsaWitness.Std.UserView.Abi OSWitness.Machine OSWitness.Contract OSWitness.Standard OSWitness.Deploy
set_option autoImplicit false

/-- **StartSealL**: `StartSeal`, with `LaunchPin … entryPC AtLaunch` on the prefix view that ends at
the seal record `kS`. The pin is the LAST conjunct inside the prefix existential, so
`startSealL_unpack` is exactly the `unpack` hypothesis of `trustVL_of_splice`. -/
def StartSealL (vvar vdso : OSWitness.Machine.VA)
    (fa : List (List Nat) → Nat → (Fin 6 → BitVec 64) → SeccompAction)
    (real : Type) [SailReal real] (D : DeploymentConstraints (OSWitness.Linux.linuxOS vvar vdso fa))
    (tidOf : Nat → Nat) (main : Nat) (F : OSWitness.Machine.VA → Prop) (base lb : BitVec 64)
    (img : Image) (sealOff : Nat) (SealK : OSWitness.Linux.LinuxK → Prop) (AL : AllocLayout)
    (entryPC : OSWitness.Machine.VA) (AtLaunch : OSWitness.Linux.LinuxK → State → Prop)
    (x : RealRun) (s0 : State) (kS : OSWitness.Linux.LinuxK) (seq : List RunStep)
    (ks : List OSWitness.Linux.LinuxK) : Prop :=
  SealK kS ∧ SealAlloc AL (userSide s0) ∧
    (∃ (k0 : OSWitness.Linux.LinuxK) (ys : List State) (ksp : List OSWitness.Linux.LinuxK),
      PrefixView (OSWitness.Linux.linuxOS vvar vdso fa) real D tidOf main x s0 k0 ys ksp ∧
      ksp.getLast? = some kS ∧
      ys.length + (threadStates seq main).length = (x.states main).length ∧
      (∀ i s, i < ys.length → prevState x main ys i = some s → ¬ Sealed lb sealOff (userSide s)) ∧
      LaunchPin vvar vdso fa main entryPC AtLaunch x k0 ys ksp) ∧
    TrustBodyRun vvar vdso fa tidOf main F base lb img sealOff s0 seq ks

end CertiFFI.Programs.Signer.Function.Card.LessThanBit
