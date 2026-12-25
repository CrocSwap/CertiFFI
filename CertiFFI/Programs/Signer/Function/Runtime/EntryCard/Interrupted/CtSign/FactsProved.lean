/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Runtime.EntryCard.Interrupted.CtSign.Theorem
public import CertiFFI.Programs.Signer.Function.CTKernel.ECDSA.Facts.CurveSpec

/-! The signer, interrupted any number of times at its entry, without mathematical assumptions. -/
@[expose] public noncomputable section
attribute [local instance] CertiFFI.Programs.Signer.Function.Card.CTKernel.Load.signed
namespace CertiFFI.Programs.Signer.Runtime.EntryCard.Interrupted.CtSign
open CertiFFI.Programs.Signer.Function.Card.CTKernel
open CertiFFI.Programs.Signer.Function.CTKernel.ECDSA
open CertiFFI.Programs.Signer.Function.Card.EcdsaSign (Bytes nonceRfc6979_as_nonceCallee)
open CertiFFI.Card.Interrupt.Entry
open OSWitness.Contract OSWitness.Machine OSWitness.Linux OSWitness.Standard OSWitness.Deploy
open OSWitness.Standard.V1ProcessFrame (Source)
open OSWitness.Standard.SealStep OSWitness.Deploy.MemLink OSWitness.Standard.SealHardware
open IsaWitness.Std (State)
open IsaWitness.Std.MemModel IsaWitness.Std.Cycle
open CertiFFI.Card.Interrupt
open CertiFFI.Programs.Signer.Runtime.Seal.Evidence.Join
open CertiFFI.Programs.Signer.Runtime.EntryCard.Interrupted.Comparator.Landed (deployed)
set_option autoImplicit false

/-- An example: the signer (`ct_ecdsa_sign_envelope`) with key `i`, interrupted `n` times for every `n`, on one machine that
satisfies `CtSignPhysical`. The interrupts come at its entry, before the first instruction: `n` times an interrupt
arrives, the processor takes it, and the kernel returns. Then the signer runs to its return, and there the result of
`ctSignKernelFactsProved` holds: a valid signature, or a reported failure with the output cleared. The example does not
show which of the two. No fact about numbers or the curve is assumed.

Limits. The keys are the numbers 1 and 2, the message hash is 32 zero bytes, and there is no extra data. The kernel code is
artificial: one return instruction, no handler. Every return leaves the same state `t`. No page fault can happen. The
start is one concrete state built for this example. The deployment `D` and the memory configuration `C` are arbitrary
here; `ctSignInterruptedNFactsProved` picks one of each. It is not the signer's real launch, and nothing was measured. -/
theorem interruptedNFactsProved (i : Fin 2) (D : DeploymentConstraints record.os) (C : ChipMemConfig) :
    ∃ t M, (∃ v, Resume Rat v t) ∧ t ≠ start i ∧
      Ready Shared.args Shared.F (Shared.key i) Shared.msg none (start i) ∧
      CtSignPhysical record Shared.layout Shared.args D M C (start i) ∧
      ∀ n : Nat,
        ∃ xs ks ls u, RealPath M kernel (start i) xs ks ls kernel u ∧ Fetches xs ls ∧
          arrivals xs (ls.map Prod.snd) = n ∧
          (∃ us : List Source, (∀ o ∈ us, o = .user) ∧ Interrupts n [] us xs (ls.map Prod.snd)) ∧
          (∀ p ∈ xs.zip (ls.map Prod.snd), ∀ e, p.2 = .entry e → p.1.post = t) ∧
          CardReturned Shared.args.ret u ∧
          (∀ st ∈ xs, ¬ CardReturned Shared.args.ret st.pre) ∧ Observed xs ls ∧
          CtSignPost record Shared.layout Shared.args Facts.curveSpec
            (nonceRfc6979_as_nonceCallee (Nonce.indexed record Shared.args))
            Shared.ctx (Shared.key i) Shared.msg none kernel (start i) kernel u ∧
          attempts (fun _ => ctWriteScope Shared.args) xs (ls.map Prod.snd) := by
  obtain ⟨t, M, resume, moved, ready, phys, all⟩ := interruptedN i D C
  exact ⟨t, M, resume, moved, ready, phys, all Facts.fermatP Facts.verifyKeySound⟩

/-- `interruptedNFactsProved` on the GB10 memory configuration and one deployment: the signer interrupted `n` times at its entry,
for every `n`, returns with a valid signature, or with a reported failure and the output cleared. No fact about numbers or
the curve is assumed. The limits are those listed there. The deployment is the signer's, but with an empty program path, an
empty buffer list and every run admitted. -/
theorem ctSignInterruptedNFactsProved (i : Fin 2) :
    ∃ t M, (∃ v, Resume Rat v t) ∧ t ≠ start i ∧
      Ready Shared.args Shared.F (Shared.key i) Shared.msg none (start i) ∧
      CtSignPhysical record Shared.layout Shared.args (deployed Shared.F) M
        IsaWitness.Chip.GB10.MemModel.gb10MemConfig (start i) ∧
      ∀ n : Nat,
        ∃ xs ks ls u, RealPath M kernel (start i) xs ks ls kernel u ∧ Fetches xs ls ∧
          arrivals xs (ls.map Prod.snd) = n ∧
          (∃ us : List Source, (∀ o ∈ us, o = .user) ∧ Interrupts n [] us xs (ls.map Prod.snd)) ∧
          (∀ p ∈ xs.zip (ls.map Prod.snd), ∀ e, p.2 = .entry e → p.1.post = t) ∧
          CardReturned Shared.args.ret u ∧
          (∀ st ∈ xs, ¬ CardReturned Shared.args.ret st.pre) ∧ Observed xs ls ∧
          CtSignPost record Shared.layout Shared.args Facts.curveSpec
            (nonceRfc6979_as_nonceCallee (Nonce.indexed record Shared.args))
            Shared.ctx (Shared.key i) Shared.msg none kernel (start i) kernel u ∧
          attempts (fun _ => ctWriteScope Shared.args) xs (ls.map Prod.snd) := by
  obtain ⟨t, M, resume, moved, ready, phys, all⟩ := ctSignInterruptedN i
  exact ⟨t, M, resume, moved, ready, phys, all Facts.fermatP Facts.verifyKeySound⟩

end CertiFFI.Programs.Signer.Runtime.EntryCard.Interrupted.CtSign
end
