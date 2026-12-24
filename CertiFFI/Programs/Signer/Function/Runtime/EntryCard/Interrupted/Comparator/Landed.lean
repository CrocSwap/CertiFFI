/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Runtime.EntryCard.Interrupted.Comparator.Repeated
public import CertiFFI.Programs.Signer.Function.Runtime.EntryCard.Interrupted.Comparator.Start
public import CertiFFI.Programs.Signer.Function.Runtime.EntryCard.Interrupted.Comparator.Later
public import CertiFFI.Programs.Signer.Function.Runtime.EntryCard.Interrupted.Comparator.Inputs
public import CertiFFI.Card.Interrupt.Counted

/-! The interrupted comparator, given the state its return ends in. -/

@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Runtime.EntryCard.Interrupted.Comparator.Landed
open CertiFFI.Card.Interrupt.Entry CertiFFI.Card.Interrupt.Entry.Interrupted
open CertiFFI.Programs.Signer.Runtime.EntryCard.Interrupted CertiFFI.Card.Interrupt.Entry.Interrupted.AfterReturn CertiFFI.Programs.Signer.Runtime.EntryCard.Interrupted.Comparator.Repeated CertiFFI.Programs.Signer.Runtime.EntryCard.Interrupted.Comparator.Start
open OSWitness.Contract OSWitness.Machine OSWitness.Linux OSWitness.Standard OSWitness.Deploy
open OSWitness.Standard.SealStep OSWitness.Deploy.MemLink OSWitness.Standard.SealHardware
open IsaWitness.Std (State)
open IsaWitness.Std.MemModel IsaWitness.Std.Cycle IsaWitness.Std.MemModel.Bridge
open IsaWitness.Std.UserView IsaWitness.Std.Cycle.InstrFrame
open CertiFFI.Card.Interrupt
open CertiFFI.Programs.Signer.Runtime.EntryCard
open CertiFFI.Programs.Signer.Runtime.Seal CertiFFI.Programs.Signer.Runtime.Seal.ProgramWitness CertiFFI.Programs.Signer.Runtime.Seal.ArchWitness
open CertiFFI.Programs.Signer.Runtime.Seal.Evidence.Join
open CertiFFI.Programs.Signer.Runtime (SignerFootprint signerD)
open CertiFFI.Card.Interrupt.Entry (CardReturned)
open Sail ArmFull ArmFull.Functions
set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 2000000

/-- The state after the return, by the registers one ERET cycle writes. -/
structure Landed (t : State) : Prop where
  resume : ∃ u, Resume Rat u t
  mem : t.mem = sC.mem
  tags : t.tags = sC.tags
  regs : ∃ elr spsr sp, t.regs = written sC.regs elr spsr sp (debugPipe sC.regs)

variable {t : State}
theorem empty : sC.regs = (initial .comparator ∅).regs := regsP _ _

theorem base : Base sC sC.regs := by
  refine ⟨fun l _ => LocAlg.copy_self l _, rfl, rfl, ?_, ?_⟩
  · rw [empty]; decide +kernel
  · unfold EL0.SpeOff EL0.speKey
    have h : _get_PMBLIMITR_EL1_Type_E ((initial .comparator ∅).regs.bank_BitVec_64 .PMBLIMITR_EL1) = 0#1 := by
      decide +kernel
    change _get_PMBLIMITR_EL1_Type_E (sC.regs.bank_BitVec_64 .PMBLIMITR_EL1) = 0#1
    rw [empty]; exact h

theorem returned (h : Landed t) : Returned sC t ∧ Sees sC.regs t.regs := by
  obtain ⟨_,_,_,regs⟩ := h.regs
  exact Returned.ofList h.mem h.tags base regs

theorem written_quiet (r : Regs) (a b c : BitVec 64) (d : BitVec 32) :
    Register.__GIC_Pending.get (written r a b c d) = Register.__GIC_Pending.get r ∧
    Register.__tlb_enabled.get (written r a b c d) = Register.__tlb_enabled.get r ∧
    (written r a b c d).«__ThisInstrEnc» = .__A64 := ⟨rfl, rfl, rfl⟩

theorem written_word (r : Regs) (a b c : BitVec 64) (d : BitVec 32) :
    Register.__ThisInstr.get (written r a b c d) = IsaWitness.Std.Cycle.eretWord := by
  unfold written
  rfl

theorem rest (h : Landed t) : CertiFFI.Programs.Signer.Runtime.EntryCard.Interrupted.Comparator.Later.Rest sC t := by
  obtain ⟨_,see⟩ := returned h
  obtain ⟨a,b,c,regs⟩ := h.regs
  obtain ⟨x,y,z⟩ := written_quiet sC.regs a b c (debugPipe sC.regs)
  have p : Register.__GIC_Pending.get (initial .comparator ∅).regs = none := by decide +kernel
  have l : Register.__tlb_enabled.get (initial .comparator ∅).regs = false := by decide +kernel
  refine ⟨see.pc, ?_, ?_, ?_, see.wide⟩
  · rw [regs, x, empty]; exact p
  · rw [regs, y, empty]; exact l
  · rw [regs]; exact z

theorem unmasked : sC.regs.PSTATE.I = 0#1 := by rw [empty]; decide +kernel

theorem opened : Open sC :=
  ⟨unmasked, (funext CertiFFI.Programs.Signer.Runtime.EntryCard.Interrupted.Comparator.Start.same.map).trans sameMap, CertiFFI.Programs.Signer.Runtime.EntryCard.Interrupted.Comparator.Start.zero⟩

theorem keys : pacKeysOf sC = pacKeysOf state := by
  have a : ∀ m, pacKeysOf (initial .comparator m) = pacKeysOf (initial .comparator ∅) := fun _ => rfl
  have b : ∀ m, pacKeysOf (initial .seal m) = pacKeysOf (initial .seal ∅) := fun _ => rfl
  have c : pacKeysOf (initial .comparator ∅) = pacKeysOf (initial .seal ∅) := rfl
  exact (a memC).trans (c.trans (b (memoryOf .seal)).symm)

/-- The return leaves the comparator ready at its entry. -/
theorem back {e : LArgs} (x : ComparatorReady record e kernel sC) (h : Landed t) : Back e sC sC t := by
  obtain ⟨ret,see⟩ := returned h
  refine ⟨h.resume, ret.side, ?_, by rw [see.ps]; exact unmasked, ret.profile controls.2,
    CertiFFI.Programs.Signer.Runtime.EntryCard.Interrupted.Comparator.Later.ready ret (rest h) controls.2 x.1 x.2.1 x.2.2⟩
  refine Eq.trans ?_ keys
  unfold pacKeysOf
  simp only [see.wide _ (show Bank_BitVec_64.APIAKeyHi_EL1 ≠ _ by decide) (by decide),
    see.wide _ (show Bank_BitVec_64.APIAKeyLo_EL1 ≠ _ by decide) (by decide),
    see.wide _ (show Bank_BitVec_64.APIBKeyHi_EL1 ≠ _ by decide) (by decide),
    see.wide _ (show Bank_BitVec_64.APIBKeyLo_EL1 ≠ _ by decide) (by decide),
    see.wide _ (show Bank_BitVec_64.APDAKeyHi_EL1 ≠ _ by decide) (by decide),
    see.wide _ (show Bank_BitVec_64.APDAKeyLo_EL1 ≠ _ by decide) (by decide),
    see.wide _ (show Bank_BitVec_64.APDBKeyHi_EL1 ≠ _ by decide) (by decide),
    see.wide _ (show Bank_BitVec_64.APDBKeyLo_EL1 ≠ _ by decide) (by decide),
    see.wide _ (show Bank_BitVec_64.APGAKeyHi_EL1 ≠ _ by decide) (by decide),
    see.wide _ (show Bank_BitVec_64.APGAKeyLo_EL1 ≠ _ by decide) (by decide)]

/-- The return does not give back the state it was taken from. -/
theorem moved (h : Landed t) : t ≠ sC := by
  intro eq
  obtain ⟨a,b,c,regs⟩ := h.regs
  have w := written_word sC.regs a b c (debugPipe sC.regs)
  rw [← regs, eq, empty] at w
  have n : Register.__ThisInstr.get (initial .comparator ∅).regs ≠ IsaWitness.Std.Cycle.eretWord := by decide +kernel
  exact n w

/-- A deployment of the signer: the measured chip, every run admitted. -/
def deployed (F : Feature → Bool) : DeploymentConstraints record.os :=
  signerD record [] (fun _ => []) F (fun _ => True)

/-- One machine on which the comparator is interrupted `n` times, for every `n`. The interrupts come
at its entry, before the first instruction: `n` times an interrupt arrives, the processor takes it, and
the kernel returns. The kernel code is artificial: one return instruction, no handler. -/
theorem comparator (F : Feature → Bool) (C : ChipMemConfig) (h : Landed t) :
    t ≠ sC ∧ ∃ e : LArgs, e.pa = comparatorArg0 ∧ e.pb = comparatorArg1 ∧ e.ret = entry ∧
      XL record e kernel sC ∧ OnCore sC ∧ InitialAccess record kernel sC ∧
      e.a = CertiFFI.Programs.Signer.Runtime.EntryCard.Interrupted.Comparator.Inputs.zeroWords ∧ e.b = CertiFFI.Programs.Signer.Runtime.EntryCard.Interrupted.Comparator.Inputs.zeroWords ∧
      ∃ M : RealSys, Physical record (deployed F) M C sC ∧ ∀ n,
        ∃ xs ks ls u, RealPath M kernel sC xs ks ls kernel u ∧ Fetches xs ls ∧
          arrivals xs (ls.map Prod.snd) = n ∧
          (∃ us : List V1ProcessFrame.Source, (∀ o ∈ us, o = .user) ∧
            Interrupts n [] us xs (ls.map Prod.snd)) ∧
          CardReturned e.ret u ∧
          (∀ st ∈ xs, ¬ CardReturned e.ret st.pre) ∧ Observed xs ls ∧
          resultFrame record kernel sC (SignerFootprint record) 0
            (fun v => v = (e.a.lessThanBit e.b).toBitVec) kernel u ∧
          noDelta xs (ls.map Prod.snd) := by
  obtain ⟨e,x,on,access,pa,pb,ret⟩ := CertiFFI.Programs.Signer.Runtime.EntryCard.Interrupted.Comparator.Start.ready
  obtain ⟨za,zb⟩ := CertiFFI.Programs.Signer.Runtime.EntryCard.Interrupted.Comparator.Inputs.inputs x pa pb
  obtain ⟨M,phys,all⟩ := oneMachine (deployed F) C ⟨x,on,access⟩ opened (back ⟨x,on,access⟩ h)
  refine ⟨moved h, e, pa, pb, ret, x, on, access, za, zb, M, phys, fun n => ?_⟩
  obtain ⟨xs,ks,ls,u,path,fetch,count,⟨es,us,len,user,eq⟩,level,rest⟩ := all n
  exact ⟨xs,ks,ls,u,path,fetch,count,⟨us,user,⟨es,len,by simpa using eq⟩,level⟩,rest⟩

end CertiFFI.Programs.Signer.Runtime.EntryCard.Interrupted.Comparator.Landed
