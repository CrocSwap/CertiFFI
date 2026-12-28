/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Runtime.EntryCard.Interrupted.CtSign.Inside.Reach
public import CertiFFI.Programs.Signer.Function.Runtime.EntryCard.Interrupted.CtSign.Inside.Flags
public import CertiFFI.Programs.Signer.Function.Runtime.EntryCard.Interrupted.CtSign.Mask.Runs
public import CertiFFI.Programs.Signer.Function.Card.CTKernel.KernelPageAddress

/-! The signer interrupted partway through: after its inner function has computed the result, and
before the clean-up of the secrets. It is not interrupted inside the computation. -/

@[expose] public noncomputable section
attribute [local instance] CertiFFI.Programs.Signer.Function.Card.CTKernel.Load.signed
namespace CertiFFI.Programs.Signer.Runtime.EntryCard.Interrupted.CtSign.Inside
open CertiFFI.Programs.Signer.Function.Card.CTKernel
open CertiFFI.Programs.Signer.Function.CTKernel
open Gen.CtEcdsaSignEnvelope Gen.CtEcdsaSignEnvelopeBlocks
open ECDSA
open CertiFFI.Programs.Signer.Function.Card.EcdsaSign (Bytes nonceRfc6979_as_nonceCallee)
open CertiFFI.Programs.Signer.Function.Card.EcdsaSign
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep
open CertiFFI.Card.Interrupt CertiFFI.Card.Interrupt.Entry
open OSWitness.Contract OSWitness.Machine OSWitness.Linux OSWitness.Standard OSWitness.Deploy
open OSWitness.Standard.V1ProcessFrame (Source)
open OSWitness.Standard.SealStep OSWitness.Deploy.MemLink OSWitness.Standard.SealHardware
open IsaWitness.Std (State)
open IsaWitness.Std.MemModel IsaWitness.Std.Cycle
open CertiFFI.Programs.Signer.Runtime.Seal.Evidence.Join
open CertiFFI.Programs.Signer.Runtime.EntryCard.Interrupted.CtSign.Inside.HandlerRun (nextPC)
set_option autoImplicit false
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.step_StepFacts
set_option maxRecDepth 40000
set_option maxHeartbeats 1000000

variable (i : Fin 2) {hp : Secp.CoprimeP} {cl : Secp.Closed hp} {ha : Secp.Assoc hp}
  (hf : Secp.FermatP) (hs : Secp.VerifyKeySound hp cl ha)

include hs in
/-- The signer leaves the interrupt mask as it was. -/
theorem masks {m : Nat} {x : State} (r : SysRun signer m (start i) x) :
    x.regs.PSTATE.I = (start i).regs.PSTATE.I :=
  have f := (begins i (Secp.spec hp cl ha hs)).features
  Mask.witness_mask _ ⟨f.dit, f.ssbs, f.sb⟩ r

theorem nextAddress : pcAt here 8 = nextPC := by decide +kernel

theorem inScope {pc : VA} {o : Nat} (eq : pc = witnessLayout.textBase + BitVec.ofNat 64 o)
    (fit : o + 4 ≤ witnessLayout.textLen) : ∀ j < 4, scope (pc + BitVec.ofNat 64 j) := by
  intro j hj
  refine ⟨_, .inl ⟨o + j, by omega, ?_⟩, rfl⟩
  rw [eq, BitVec.add_assoc, ← BitVec.ofNat_add]

/-- Every state has some flags. -/
theorem someFlags (x : State) : ∃ f, flagsMatch (some f) x := by
  have all : ∀ n z c v : BitVec 1, ∃ f : BitVec 4, n = Sail.BitVec.extractLsb f 3 3 ∧
      z = Sail.BitVec.extractLsb f 2 2 ∧ c = Sail.BitVec.extractLsb f 1 1 ∧
      v = Sail.BitVec.extractLsb f 0 0 := by decide +kernel
  exact all _ _ _ _

/-- The answer is there: 65 bytes in the output buffer and a number in `x0`. Either `x0` is 1 and the
bytes are a signature that passed the signer's own check, or `x0` is 0 and the bytes are zeros. -/
def Computed (x : State) : Prop :=
  ∃ out : Bytes 65,
    (∀ j : Fin 65, IsaWitness.Std.Translate.el0ReadByte? x (Shared.args.sig65 + BitVec.ofNat 64 j.val) =
      some (CertiFFI.Programs.Signer.Function.Card.EcdsaSign.KernelLayout.byte out j).toBitVec) ∧
    Finish (Secp.spec hp cl ha hs) ⟨Shared.ctx, Shared.key i, Shared.msg, none⟩ x.regs.gpr[0] out

theorem computed {x : State} (h : ∃ v, After i hs v ∧ atSysSnap (start i) v x) : Computed i hs x := by
  obtain ⟨v, ⟨post, _, _⟩, snap⟩ := h
  obtain ⟨out, buffer, finish⟩ := post.output
  have g : x.regs.gpr = v.g := snap.1.2.1
  refine ⟨out, fun j => ?_, by rw [g]; exact finish⟩
  have dst : ((signing i hs).inner here).dst = Shared.args.sig65 :=
    (Envelope.innerArg here (signing i hs) 0 (by decide) (by decide) (by decide)).trans (CtSign.x i).user.x0
  have sg : (Shared.args.sig65).toNat = 0x20000000 := by decide +kernel
  have low : (Shared.args.sig65 + BitVec.ofNat 64 j.val).toNat < 2^55 := by
    have lt := j.isLt
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, sg]; omega
  have b := buffer j
  rw [dst] at b
  exact (IsaWitness.Release.Export.Walk.Site.el0ReadByte_seeReset x _).symm.trans ((snap.1.2.2.2.2 _ low).trans b)

/-- The example's start meets the conditions that `ctSignPageAddress` puts on the start of a call, for the
load address `0x400000`: page 1024, of 4096 bytes. -/
theorem startAtPage :
    let L := KernelImage.layoutAt (KernelImage.pageBase 1024) (KernelImage.pageBase_aligned 1024)
    let a := KernelInputs.args (KernelInputs.registers Shared.args)
    (CtSignX L a KernelImage.image Shared.F (Sha.buffer 32 (KernelLayout.byte (Shared.key i)))
      (Sha.buffer 32 (KernelLayout.byte Shared.msg)) none record kernel (start i) ∧ OnCore (start i)) ∧
    EntryY.AccessOK (ctFullScope L a) kernel (start i) := by
  have L : KernelImage.layoutAt (KernelImage.pageBase 1024) (KernelImage.pageBase_aligned 1024) =
      KernelImage.layout := rfl
  simp only [L, KernelInputs.args_registers, KernelInputs.bytes (Shared.key i), KernelInputs.bytes Shared.msg]
  exact ⟨⟨KernelImage.entry.mpr (CtSign.x i), on i⟩, access i⟩

include hf in
/-- The signer of key `i`, interrupted `n` times for every `n`, on one machine, partway through. The
interrupts come at one place: the instruction after the call of the inner function. There the signer has its
result, a signature that passed its own check or a failure; the clean-up of the secrets has not begun. The
example does not interrupt the signer inside the computation.

`m` is the number of instructions before that place; the proof gives no number. `x` is the state there. `n`
times an interrupt arrives, the processor takes it, and the kernel returns, each time to the state `t`, which
is at the same place with the same user registers. Then
the signer cleans up and runs to its return, and the result of `ctSignKernel` holds: a valid signature, or a
reported failure with the output cleared. The example does not show which of the two.

Limits, as for `ctSignInterruptedN`: the keys are the numbers 1 and 2, the message is 32 zero bytes, there is
no extra data, the load address is `0x400000`, the kernel code is one return instruction without a handler,
and the deployment is not the signer's real launch. The premises on number theory are those of
`ctSignKernel`. Here the state `x` depends on them too: they say that the computation gets that far. The machine `M` is built
from `x`, so that all conditions hold together also rests on them. -/
theorem interruptedPartway (D : DeploymentConstraints record.os) (C : ChipMemConfig) :
    ∃ m x t M, (∃ v, Resume Rat v t) ∧ x.regs._PC = nextPC ∧ Computed i hs x ∧
      OSWitness.Machine.userRegs t = OSWitness.Machine.userRegs x ∧
      CtSignPhysical record Shared.layout Shared.args D M C (start i) ∧ InterruptedAt hs i M m x t := by
  obtain ⟨w, first, atW, snap⟩ := prologue i (Secp.spec hp cl ha hs)
  obtain ⟨n, x, second, place, known⟩ := inner i hf hs atW snap
  have front := first.append second
  obtain ⟨_, z, back, stop, dit, ssbs⟩ := cleanup i hs place known
  have profile := profiled hf hs i front back stop dit ssbs
  have bt := zeroSys front (CtSign.x i).system.btype
  have at_ : x.regs._PC = nextPC := place.1.trans nextAddress
  obtain ⟨f, flags⟩ := someFlags x
  obtain ⟨v, ⟨_, d, s⟩, last⟩ := id known
  have h : Reached i f nextPC x := reached i front profile at_ bt (last.2.1.trans d)
    (last.2.2.1.trans s) flags
  obtain ⟨t, b⟩ := goesBack i (Inside.HandlerRun.afterCall f) front h
  obtain ⟨M, phys, story⟩ := interruptedAt hf hs i D C front place known
    (open_ i front (masks i hs front)) bt (inScope (o := 32) (by decide +kernel) (by decide +kernel))
    (by decide +kernel) (fun _ a h => cleanup i hs a h) b
  exact ⟨_, x, t, M, b.resume, at_, computed i hs known, b.back.user, phys, story⟩

end CertiFFI.Programs.Signer.Runtime.EntryCard.Interrupted.CtSign.Inside
end
