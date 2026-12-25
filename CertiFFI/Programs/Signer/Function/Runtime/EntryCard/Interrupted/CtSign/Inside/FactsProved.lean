/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Runtime.EntryCard.Interrupted.CtSign.Inside.Theorem
public import CertiFFI.Programs.Signer.Function.CTKernel.ECDSA.Facts.CurveSpec

/-! The signer interrupted after its result is computed, without mathematical assumptions. -/
@[expose] public noncomputable section
attribute [local instance] CertiFFI.Programs.Signer.Function.Card.CTKernel.Load.signed
namespace CertiFFI.Programs.Signer.Runtime.EntryCard.Interrupted.CtSign.Inside
open CertiFFI.Programs.Signer.Function.Card.CTKernel
open CertiFFI.Programs.Signer.Function.CTKernel.ECDSA
open OSWitness.Machine OSWitness.Linux OSWitness.Standard OSWitness.Deploy
open OSWitness.Deploy.MemLink
open IsaWitness.Std IsaWitness.Std.MemModel
open CertiFFI.Card.Interrupt
open CertiFFI.Programs.Signer.Runtime.Seal.Evidence.Join
open CertiFFI.Programs.Signer.Runtime.EntryCard.Interrupted.CtSign.Inside.HandlerRun (nextPC)
set_option autoImplicit false

/-- An example: the signer (`ct_ecdsa_sign_envelope`) with key `i`, interrupted `n` times for every `n`, on one machine that
satisfies `CtSignPhysical`. The interrupts come at one place, the instruction after the call of the inner function. There
the signer has its result (`Computed`): a signature that passed its own check, or a failure. The clean-up of the secrets
has not begun. The example does not interrupt the signer inside the computation. No fact about numbers or the curve is
assumed.

`m` is the number of instructions before that place; the proof gives no number. `x` is the state there. `n` times an
interrupt arrives, the processor takes it, and the kernel returns, each time to the state `t`, which is at the same place
with the same user registers. Then the signer cleans up and runs to its return, and there the result of
`ctSignKernelFactsProved` holds (`InterruptedAt`): a valid signature, or a reported failure with the output cleared. The
example does not show which of the two. `Computed` and `InterruptedAt` name the specification through
`Facts.verifyKeySound`; it is `Facts.curveSpec`.

Limits. The keys are the numbers 1 and 2, the message hash is 32 zero bytes, there is no extra data, and the load address is
the fixed one of `KernelImage.layout`. The kernel code is artificial: one return instruction, no handler. The machine and
the start are built for this example. It is not the signer's real launch, and nothing was measured. -/
theorem interruptedPartwayFactsProved (i : Fin 2) (D : DeploymentConstraints record.os) (C : ChipMemConfig) :
    ∃ m x t M, (∃ v, Resume Rat v t) ∧ x.regs._PC = nextPC ∧ Computed i Facts.verifyKeySound x ∧
      OSWitness.Machine.userRegs t = OSWitness.Machine.userRegs x ∧
      CtSignPhysical record Shared.layout Shared.args D M C (start i) ∧
      InterruptedAt Facts.verifyKeySound i M m x t :=
  interruptedPartway i Facts.fermatP Facts.verifyKeySound D C

end CertiFFI.Programs.Signer.Runtime.EntryCard.Interrupted.CtSign.Inside
end
