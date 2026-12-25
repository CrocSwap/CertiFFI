/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Runtime.EntryCard.Interrupted.CtSign.Rounds

/-! The signer, interrupted any number of times at its entry. -/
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

theorem physical {r : LaunchRecord} {L : CtKernelLayout} {a : CtSignArgs}
    {D : DeploymentConstraints r.os} {M : RealSys} {C : ChipMemConfig} {s : State}
    (m : Machine r D (ctFullScope L a) (entryControls (MachineProfile s)) M C) :
    CtSignPhysical r L a D M C s := by
  refine ⟨m.shape,m.isa,m.labels,m.c2,m.single,?_⟩
  intro k st src l step
  have y := m.y k st src l step
  rw [scope_idem] at y
  exact y

/-- The signer of key `i`, interrupted `n` times for every `n`, on one machine. The interrupts come at
its entry, before the first instruction: `n` times an interrupt arrives, the processor takes it, and the
kernel returns. Then the signer runs to its return, and there the result of `ctSignKernel` holds: a valid
signature, or a reported failure with the output cleared. The example does not show which of the two.

It is the signer of `ctSignKernel`: `KernelImage.placement` says that the layout is the same,
`KernelImage.entry` carries `CtSignX` over, and `KernelImage.nonce` the contract of the nonce.

Limits. The keys are the numbers 1 and 2, the message is 32 zero bytes, and there is no extra data. The
kernel code is artificial: one return instruction, no handler. Every return leaves the same state `t`.
No page fault can happen: the kernel has only four steps, the arrival of an interrupt and its handling up
to the return, each once for the start and once for `t`. The start is one concrete state built for this
example. The deployment is the signer's, but with an empty program path, an empty buffer list and every
run admitted, so it is not the signer's real launch. The premises on number theory are those of
`ctSignKernel`; the machine does not depend on them. -/
theorem interruptedN (i : Fin 2) (D : DeploymentConstraints record.os) (C : ChipMemConfig) :
    ∃ t M, (∃ v, Resume Rat v t) ∧ t ≠ start i ∧
      Ready Shared.args Shared.F (Shared.key i) Shared.msg none (start i) ∧
      CtSignPhysical record Shared.layout Shared.args D M C (start i) ∧
      ∀ {hp : Secp.CoprimeP} {cl : Secp.Closed hp} {ha : Secp.Assoc hp}
        (_ : Secp.FermatP) (hs : Secp.VerifyKeySound hp cl ha) (n : Nat),
        ∃ xs ks ls u, RealPath M kernel (start i) xs ks ls kernel u ∧ Fetches xs ls ∧
          arrivals xs (ls.map Prod.snd) = n ∧
          (∃ us : List Source, (∀ o ∈ us, o = .user) ∧ Interrupts n [] us xs (ls.map Prod.snd)) ∧
          (∀ p ∈ xs.zip (ls.map Prod.snd), ∀ e, p.2 = .entry e → p.1.post = t) ∧
          CardReturned Shared.args.ret u ∧
          (∀ st ∈ xs, ¬ CardReturned Shared.args.ret st.pre) ∧ Observed xs ls ∧
          CtSignPost record Shared.layout Shared.args (Secp.spec hp cl ha hs)
            (nonceRfc6979_as_nonceCallee (Nonce.indexed record Shared.args))
            Shared.ctx (Shared.key i) Shared.msg none kernel (start i) kernel u ∧
          attempts (fun _ => ctWriteScope Shared.args) xs (ls.map Prod.snd) := by
  obtain ⟨t,moved,r,p,b⟩ := landing i
  obtain ⟨x,first⟩ := one D (opened i) p r b
  obtain ⟨y,next⟩ := one D ((opened i).back b) b.profile b.ready b.same
  obtain ⟨atomic,machine,all⟩ := RoundMachine.machine first next
  have phys := physical (machine C)
  refine ⟨t,_,b.resume,moved,r,phys,?_⟩
  intro hp cl ha hf hs n
  obtain ⟨steps,w,rounds,_,edges,ends⟩ := all n
  obtain ⟨z,core,access⟩ := rounds.ready r
  obtain ⟨ys,qs,ms,u,path,_,users,clean,done,early⟩ := WholeRun.returns hf hs atomic z core access
  obtain ⟨zs,os,_,_,⟨ks,whole⟩,fetch,count,inter,only,before⟩ :=
    RoundMachine.assembly .nil rounds edges r (fun _ y => y.1.env.level)
      (fun _ y => WholeRun.away y.1 y.2.1.facts y.2.2) ⟨⟨_,path⟩,users,clean,early⟩
  obtain ⟨_,_,_,_,_,_,_,_,_,_,results⟩ :=
    (EnvelopeRows.recordedResult hf hs Shared.ctx r.1 r.2.1 r.2.2).actual _ D C phys
  obtain ⟨seen,_,_,post,wr⟩ := results _ _ _ _ _ whole fetch done before
  refine ⟨zs,ks,os,u,whole,fetch,count,⟨ms.map Prod.snd,?_,inter⟩,
    fun a mem e eq => ends a (only a mem e eq) e eq,done,before,seen,post,wr⟩
  intro o mem
  obtain ⟨a,at_,rfl⟩ := List.mem_map.mp mem
  exact users a at_

/-- The same on the GB10 memory configuration and the example's deployment. -/
theorem ctSignInterruptedN (i : Fin 2) :
    ∃ t M, (∃ v, Resume Rat v t) ∧ t ≠ start i ∧
      Ready Shared.args Shared.F (Shared.key i) Shared.msg none (start i) ∧
      CtSignPhysical record Shared.layout Shared.args (deployed Shared.F) M
        IsaWitness.Chip.GB10.MemModel.gb10MemConfig (start i) ∧
      ∀ {hp : Secp.CoprimeP} {cl : Secp.Closed hp} {ha : Secp.Assoc hp}
        (_ : Secp.FermatP) (hs : Secp.VerifyKeySound hp cl ha) (n : Nat),
        ∃ xs ks ls u, RealPath M kernel (start i) xs ks ls kernel u ∧ Fetches xs ls ∧
          arrivals xs (ls.map Prod.snd) = n ∧
          (∃ us : List Source, (∀ o ∈ us, o = .user) ∧ Interrupts n [] us xs (ls.map Prod.snd)) ∧
          (∀ p ∈ xs.zip (ls.map Prod.snd), ∀ e, p.2 = .entry e → p.1.post = t) ∧
          CardReturned Shared.args.ret u ∧
          (∀ st ∈ xs, ¬ CardReturned Shared.args.ret st.pre) ∧ Observed xs ls ∧
          CtSignPost record Shared.layout Shared.args (Secp.spec hp cl ha hs)
            (nonceRfc6979_as_nonceCallee (Nonce.indexed record Shared.args))
            Shared.ctx (Shared.key i) Shared.msg none kernel (start i) kernel u ∧
          attempts (fun _ => ctWriteScope Shared.args) xs (ls.map Prod.snd) :=
  interruptedN i (deployed Shared.F) IsaWitness.Chip.GB10.MemModel.gb10MemConfig

end CertiFFI.Programs.Signer.Runtime.EntryCard.Interrupted.CtSign
end
