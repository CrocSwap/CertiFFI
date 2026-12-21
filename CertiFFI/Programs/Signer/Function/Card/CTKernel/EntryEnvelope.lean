/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Card.CTKernel.EntryProof
public import CertiFFI.Programs.Signer.Function.Card.CTKernel.EntryCursor
public import CertiFFI.Programs.Signer.Function.CTKernel.ECDSA.EnvelopeContract

@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Function.Card.CTKernel
open OSWitness.Standard.SealStep OSWitness.Standard.SealHardware OSWitness.Deploy.MemLink
open OSWitness.Contract OSWitness.Machine OSWitness.Linux OSWitness.Standard
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Translate IsaWitness.Std.UserView
open CertiFFI.Card.Interrupt
open CertiFFI.Card.Walk hiding Bytes
open CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep
open CertiFFI.Card.Rules.Release.Export
open KitMem
open CertiFFI.Programs.Signer.Runtime (LaunchRecord)
open CertiFFI.Programs.Signer.Runtime.EntryCard
open CertiFFI.Programs.Signer.Function.Card.EcdsaSign (Bytes)
open CertiFFI.Programs.Signer.Function.Card.EcdsaSign
open CertiFFI.Programs.Signer.Function.CTKernel
open KernelLayout
attribute [local instance] SveV1Closed.step_StepFacts
set_option autoImplicit false
set_option maxRecDepth 20000

variable {L : CtKernelLayout} {a : CtSignArgs} {img : CtKernelImage}
  {F : ArmFull.Feature → Bool} {sk msg : Bytes 32} {nd : Option (Bytes 32)}
  {r : LaunchRecord} {k : LinuxK} {s : State} {E : Env}

open ECDSA Gen.CtEcdsaSignEnvelopeBlocks
open IsaWitness.Chip

variable {es : EcdsaSpec} {ctx : Bytes 200} {base ec scalar : VA} {tab : Inner.Table} {N : Nat}

def entryCall (s : State) (es : EcdsaSpec) (ctx : Bytes 200)
    (sk msg : Bytes 32) (nd : Option (Bytes 32)) : Envelope.Call :=
  ⟨s, entrySnap s, es, ⟨ctx,sk,msg,nd⟩⟩

private theorem bottom (x : CtSignX L a img F sk msg nd r k s) :
    (entryCall s es ctx sk msg nd).bottom = a.sp0 - 4128#64 := by
  change s.regs.SP_EL0 - 32#64 - 4096#64 = _
  rw [x.user.sp]
  bv_omega

private theorem away (x : CtSignX L a img F sk msg nd r k s) {q : VA}
    (sep : ¬ ctEnvStack a q) : (entryCall s es ctx sk msg nd).outside q := by
  unfold Envelope.Call.outside
  rw [bottom x]
  apply Nat.le_of_not_gt
  intro lt
  apply sep
  exact ⟨_,lt,by rw [BitVec.ofNat_toNat,BitVec.setWidth_eq]; bv_omega⟩

private theorem readable (x : CtSignX L a img F sk msg nd r k s)
    {p : VA} (h : ∀ i < 32, ctInScope a (p + BitVec.ofNat 64 i)) : Inner.Readable s p 32 := by
  have lo := x.system.disjoint.low_half _ (.inr (.inr (.inr (.inl (h 0 (by decide))))))
  simp at lo
  exact ⟨fun i hi => x.normal (.inr (.inr (.inl (h i hi)))),by omega⟩

theorem CtSignX.start (x : CtSignX L a img F sk msg nd r k s)
    (core : OnCore s) (acc : EntryY.AccessOK (ctFullScope L a) k s)
    (w : E.writes = ctWriteScope a) :
    Envelope.Start E (entryCall s es ctx sk msg nd) := by
  obtain ⟨i,chip⟩ := core
  have sb : featureAt s.regs .FEAT_SB = true := by
    have on : ∀ j : Fin 20, (GB10.core j).implemented .FEAT_SB = some true := by decide +kernel
    exact chip.2.2 _ _ (on i)
  have dis := x.system.disjoint
  have data := x.user.hasNdata_iff
  refine ⟨⟨x.system.feat.1,x.system.feat.2,sb⟩,x.user.ssbs,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [bottom x]
    exact x.stack acc w
  · intro j
    change el0ReadByte? s (s.regs.gpr[1] + _) = _
    rw [x.user.x1,← cardByte]
    exact x.user.skBytes j
  · intro j
    change el0ReadByte? s (s.regs.gpr[2] + _) = _
    rw [x.user.x2,← cardByte]
    exact x.user.msgBytes j
  · intro d hd j
    change el0ReadByte? s (s.regs.gpr[3] + _) = _
    rw [x.user.x3,← cardByte]
    exact x.user.ndBytes d hd j
  · change s.regs.gpr[4].truncate 32 ≠ 0#32 ↔ nd.isSome
    rw [x.user.x4]; exact data
  · change Inner.Readable s s.regs.gpr[1] 32
    rw [x.user.x1]; exact readable x fun j hj => .inl ⟨j,hj,rfl⟩
  · change Inner.Readable s s.regs.gpr[2] 32
    rw [x.user.x2]; exact readable x fun j hj => .inr (.inl ⟨j,hj,rfl⟩)
  · intro h
    change Inner.Readable s s.regs.gpr[3] 32
    rw [x.user.x3]; exact readable x fun j hj => .inr (.inr ⟨data.mpr h,j,hj,rfl⟩)
  · intro j hj
    apply away x
    intro h
    exact dis.stack_in _ h (.inl ⟨j,hj,by change s.regs.gpr[1] + _ = _; rw [x.user.x1]⟩)
  · intro j hj
    apply away x
    intro h
    exact dis.stack_in _ h (.inr (.inl ⟨j,hj,by change s.regs.gpr[2] + _ = _; rw [x.user.x2]⟩))
  · intro hd j hj
    apply away x
    intro h
    exact dis.stack_in _ h (.inr (.inr ⟨data.mpr hd,j,hj,by change s.regs.gpr[3] + _ = _; rw [x.user.x3]⟩))
  · intro j hj
    apply away x
    intro h
    exact dis.stack_out _ h ⟨j,hj,by change s.regs.gpr[0] + _ = _; rw [x.user.x0]⟩
  · intro j hj
    change WriteOK E s (s.regs.gpr[0] + _) 1
    rw [x.user.x0]
    exact x.output acc w j hj

/-- The walk client's remaining obligations are static code placement, inner
contracts, a bound on first return, and local replay at visited instructions. -/
theorem ctSignContract_of_walk
    (rc : NonceRfc6979Contract (LinuxK × State) CycleObs (ctSignFrame r L a) Drbg.model)
    (text : EntryText L img E) (w : E.writes = ctWriteScope a) (ret : E.ret = a.ret)
    (pc : L.textBase + BitVec.ofNat 64 L.envOff = pcAt base 0)
    (prepare : CtSignX L a img F sk msg nd r k s → OnCore s →
      EntryY.AccessOK (ctFullScope L a) k s →
      let c := entryCall s es ctx sk msg nd
      Envelope.Program E base ec scalar tab c ∧ Inner.Key.Valid (c.inner base) ∧
      Inner.Bodies E ec (c.inner base) ∧
      (∀ n t, Run E n s t → t.regs._PC = E.ret → n ≤ N) ∧ EntryForms r L a E k s) :
    CtSignContract N r L a img F es (nonceRfc6979_as_nonceCallee rc) ctx sk msg nd k s := by
  rintro ⟨x,core⟩ acc
  obtain ⟨program,valid,bodies,bound,forms⟩ := prepare x core acc
  have atPC := x.atEntry core text x.system.btype x.system.os.dataBacked
  rw [pc] at atPC
  have low : s.regs.gpr[30].toNat < 2^55 := by rw [x.user.link]; exact a.ret_low
  obtain ⟨n,t,run,done,u,h,snap⟩ :=
    Envelope.run program (x.start core acc w) valid bodies low s atPC (entrySnap_at s)
  have returned := done.trans x.user.link
  refine x.result core acc atPC w ret run (bound n t run (returned.trans ret.symm)) returned ?_ forms
  refine x.post rc w run snap h.sp h.regs ?_ ?_ h.zero h.flags ?_
  · rw [← bottom (es := es) (ctx := ctx) x]
    exact h.clear
  · rw [← x.user.sp]
    exact h.slot
  · rw [← x.user.x0]
    exact h.output

end CertiFFI.Programs.Signer.Function.Card.CTKernel
end
