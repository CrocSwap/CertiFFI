/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Card.CTKernel.KernelExercise
public import CertiFFI.Programs.Signer.Function.Card.CTKernel.FactsProved.Kernel
import CertiFFI.Card.WitnessType

/-! Two examples for `ctSignKernelFactsProved`: constructed states that meet its conditions. -/
@[expose] public section
namespace CertiFFI.Programs.Signer.Function.Card.CTKernel
open CertiFFI.Card.Walk.FirstReturn CertiFFI.Card.Interrupt
open CertiFFI.Programs.Signer.Function.CTKernel.ECDSA
open CertiFFI.Programs.Signer.Function.Card.EcdsaSign
open CertiFFI.Programs.Signer.Runtime (LaunchRecord)
open OSWitness.Machine OSWitness.Linux OSWitness.Standard
open IsaWitness.Std IsaWitness.Std.Cycle
set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 4000000

/-- For each of two secret keys (the numbers 1 and 2), one constructed state meets all conditions of `ctSignKernelFactsProved`
on the start of the call, and the conclusion holds for it. The example has no hypothesis left, and no
fact about numbers or the curve is assumed. It is a statement about our models of the processor and of Linux, not about a
real machine. The type says only that such
a state exists; which one it is, is in the proof of `ctSignKernelExerciseAt`. -/
theorem ctSignKernelFactsProvedExerciseAt (i : Fin 2) :
    phasec_witness_type% ctSignKernelFactsProved [] [] := by
  obtain ⟨r, regs, F, ctx, sk, msg, nd, k, s, _, given⟩ := ctSignKernelExerciseAt i
  obtain ⟨_, _, _, _, result⟩ := given Facts.coprimeP Facts.fermatP Facts.closed Facts.assoc Facts.verifyKeySound
  exact ⟨r, regs, F, ctx, sk, msg, nd, k, s, trivial, result⟩

/-- The first of the two examples, the one with the key 1. -/
theorem ctSignKernelFactsProvedExercise :
    phasec_witness_type% ctSignKernelFactsProved [] [] :=
  ctSignKernelFactsProvedExerciseAt 0

end CertiFFI.Programs.Signer.Function.Card.CTKernel
end
