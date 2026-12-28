/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Runtime.SealWitness.High.WalkAccess
public import CertiFFI.Programs.Signer.Function.Card.CTKernel.EntryCard
public import CertiFFI.Programs.Signer.Function.Card.CTKernel.KernelImage
import CertiFFI.Card.Bridge.Release.Export.SveV1.Step

/-! The entry conditions of the signing function, all on one state, for a program loaded at
0xe19a13600000 with its stack at 0xffffcb600000. No execution is claimed here. -/
@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Runtime.Seal.HighWitness
open ArchWitness ProgramWitness
open CertiFFI.Programs.Signer.Function.Card.CTKernel
open CertiFFI.Programs.Signer.Function.Card.EcdsaSign
open CertiFFI.Programs.Signer.Runtime.EntryCard
open ArmFull ArmFull.Functions
open OSWitness.Machine OSWitness.Linux OSWitness.Contract OSWitness.Standard OSWitness.Standard.SealStep
open CertiFFI.Card.Interrupt.Entry (OnCore)
open OSWitness.Standard.V1Cfg (gb10IdView)
open OSWitness.Chip (idViewOf)
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Translate IsaWitness.Std.UserView
open IsaWitness.ModelIface.Model
open CertiFFI.Card.OS.Standard
open CertiFFI.Card.Rules.Release.Export
open CertiFFI.Card.Rules.Release.Export.KitMem (TagClosed)
set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 4000000

/-- The signing kernel at the load address of this example. Lengths and offsets are the file's. -/
def kernelLayout : CtKernelLayout :=
  { KernelImage.layout with
    textBase := up (bias + Facts.ct.envelope)
    rodataBase := up (bias + Facts.ct.gTable)
    text_align := by decide +kernel }

def args : CtSignArgs where
  sig65 := stk 0x1f240
  sk := stk 0x1f200
  msg := stk 0x1f220
  ndata := 0
  hasNdata := 0
  sp0 := stk 0x1f000
  ret := up (bias + Facts.postSealRootOff)
  sp_align := by decide +kernel
  sp_room := by decide +kernel
  ret_align := by decide +kernel
  ret_low := by decide +kernel

private theorem sizes :
    Facts.load0Vaddr ≤ Facts.ct.gTable ∧
    Facts.ct.gTable + kernelLayout.rodataLen ≤ Facts.load0Vaddr + Facts.load0Filesz ∧
    Facts.load0Vaddr = 0 ∧ Facts.load0Filesz ≤ Facts.load0Memsz ∧
    Facts.load1Filesz ≤ Facts.load1Memsz ∧
    Facts.ct.gTable + kernelLayout.rodataLen ≤ Facts.ct.envelope ∧
    bias + Facts.ct.envelope + kernelLayout.textLen < 0x20000000 ∧
    (Facts.postSealRootOff < Facts.ct.envelope ∨
      Facts.ct.envelope + kernelLayout.textLen ≤ Facts.postSealRootOff) ∧
    bias + Facts.postSealRootOff < 0x20000000 := by decide +kernel

/-! ## Where the parts lie, by distance from the window start -/
theorem codeAt {v : VA} (h : ctCodeScope kernelLayout v) : ∃ i < kernelLayout.textLen,
    v = up (bias + Facts.ct.envelope + i) := by
  obtain ⟨i,hi,rfl⟩ := h
  exact ⟨i,hi,up_add _ _⟩

theorem rodataAt {v : VA} (h : ctRodataScope kernelLayout v) : ∃ i < kernelLayout.rodataLen,
    v = up (bias + Facts.ct.gTable + i) := by
  obtain ⟨i,hi,rfl⟩ := h
  exact ⟨i,hi,up_add _ _⟩

theorem stackAt {v : VA} (h : ctEnvStack args v) : ∃ i < 4128, v = stk (0x1dfe0 + i) := by
  obtain ⟨i,hi,rfl⟩ := h
  have e : args.sp0 - 4128#64 = stk 0x1dfe0 := by decide +kernel
  rw [e]
  exact ⟨i,hi,stk_add _ _⟩

theorem outAt {v : VA} (h : ctOutScope args v) : ∃ i < 65, v = stk (0x1f240 + i) := by
  obtain ⟨i,hi,rfl⟩ := h
  exact ⟨i,hi,stk_add _ _⟩

theorem inAt {v : VA} (h : ctInScope args v) : ∃ i < 32,
    v = stk (0x1f200 + i) ∨ v = stk (0x1f220 + i) := by
  rcases h with ⟨i,hi,rfl⟩|⟨i,hi,rfl⟩|⟨no,_⟩
  · exact ⟨i,hi,.inl (stk_add _ _)⟩
  · exact ⟨i,hi,.inr (stk_add _ _)⟩
  · exact (no rfl).elim

theorem up_inj {m n : Nat} (hm : m < 2^32) (hn : n < 2^32) (h : up m = up n) : m = n := by
  have e := congrArg BitVec.toNat h
  rw [up_nat hm,up_nat hn] at e
  omega

theorem stk_inj {m n : Nat} (hm : m < 2^30) (hn : n < 2^30) (h : stk m = stk n) : m = n := by
  have e := congrArg BitVec.toNat h
  rw [stk_nat hm,stk_nat hn] at e
  omega

theorem apart {m n : Nat} (hm : m < 2^21) (hn : n < 2^31) : stk m ≠ up n := by
  intro h
  have e := congrArg BitVec.toNat h
  rw [stk_nat (by omega),up_nat (by omega)] at e
  omega

theorem disjoint : CtSignDisjoint kernelLayout args := by
  have z := sizes
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro v a b
    obtain ⟨i,hi,rfl⟩ := stackAt a
    obtain ⟨j,hj,e⟩ := outAt b
    have := stk_inj (by omega) (by omega) e; omega
  · intro v a b
    obtain ⟨i,hi,rfl⟩ := stackAt a
    obtain ⟨j,hj,e|e⟩ := inAt b <;> (have := stk_inj (by omega) (by omega) e; omega)
  · intro v a b
    obtain ⟨i,hi,rfl⟩ := stackAt a
    obtain ⟨j,hj,e⟩ := rodataAt b
    exact apart (by omega) (by omega) e
  · intro v a b
    obtain ⟨i,hi,rfl⟩ := stackAt a
    obtain ⟨j,hj,e⟩ := codeAt b
    exact apart (by omega) (by omega) e
  · intro v a b
    obtain ⟨i,hi,rfl⟩ := outAt a
    obtain ⟨j,hj,e|e⟩ := inAt b <;> (have := stk_inj (by omega) (by omega) e; omega)
  · intro v a b
    obtain ⟨i,hi,rfl⟩ := outAt a
    obtain ⟨j,hj,e⟩ := rodataAt b
    exact apart (by omega) (by omega) e
  · intro v a b
    obtain ⟨i,hi,rfl⟩ := outAt a
    obtain ⟨j,hj,e⟩ := codeAt b
    exact apart (by omega) (by omega) e
  · intro b
    obtain ⟨j,hj,e⟩ := codeAt b
    have := up_inj (by omega) (by omega) (show up (bias + Facts.postSealRootOff) = _ from e); omega
  · rintro v (a|a|a|a|a)
    · obtain ⟨i,hi,rfl⟩ := codeAt a; rw [up_nat (by omega)]; omega
    · obtain ⟨i,hi,rfl⟩ := rodataAt a; rw [up_nat (by omega)]; omega
    · obtain ⟨i,hi,rfl⟩ := stackAt a; rw [stk_nat (by omega)]; omega
    · obtain ⟨i,hi,rfl|rfl⟩ := inAt a <;> rw [stk_nat (by omega)] <;> omega
    · obtain ⟨i,hi,rfl⟩ := outAt a; rw [stk_nat (by omega)]; omega

/-! ## Rights of the pages -/
private theorem onPage {lo size n : Nat} {w x : Bool} (h : pageCheck lo size w x = true)
    (l : lo ≤ n) (u : n < lo + size) (s : n < 0x70000000) : pageClass (n/4096*4096) = some (w,x) := by
  have e : (BitVec.ofNat 64 n).toNat = n := by rw [BitVec.toNat_ofNat]; omega
  have p := pageCheck_sound h (v := BitVec.ofNat 64 n) (by omega) (by omega)
  unfold page at p
  rw [e] at p
  rw [pageClass_program (by omega)]; exact p

private theorem mappedUp {n : Nat} {w x : Bool} (s : n < 2^31)
    (pc : pageClass (n/4096*4096) = some (w,x)) :
    mapped (up n) ∧ wr (up n) = w ∧ ex (up n) = x := by
  have e : pageH (up n) = n/4096*4096 := by unfold pageH; rw [place_up s]
  unfold mapped wr ex
  rw [e,pc,up_nat (by omega)]
  exact ⟨⟨by omega,rfl⟩,rfl,rfl⟩

private theorem mappedStk {n : Nat} (s : n < 0x21000) : mapped (stk n) ∧ wr (stk n) = true := by
  have e : pageH (stk n) = (0x80000000 + n)/4096*4096 := by unfold pageH; rw [place_stk (by omega)]
  unfold mapped wr
  rw [e,pageClass_stack (by omega) (by omega),stk_nat (by omega)]
  exact ⟨⟨by omega,rfl⟩,rfl⟩

private theorem codePage {i : Nat} (h : i < kernelLayout.textLen) :
    pageClass ((bias + Facts.ct.envelope + i)/4096*4096) = some (false,true) := by
  have r := KernelImage.textRange h
  have z := sizes
  exact onPage textCheck (by omega) (by omega) (by omega)

private theorem rodataPage {i : Nat} (h : i < kernelLayout.rodataLen) :
    pageClass ((bias + Facts.ct.gTable + i)/4096*4096) = some (false,false) := by
  have r := KernelImage.dataRange h
  have z := sizes
  exact onPage roCheck (by omega) (by omega) (by omega)

theorem codeMapped {v : VA} (h : ctCodeScope kernelLayout v) : mapped v ∧ ex v = true := by
  obtain ⟨i,hi,rfl⟩ := codeAt h
  have z := sizes
  have m := mappedUp (by omega) (codePage hi)
  exact ⟨m.1,m.2.2⟩

theorem writeMappedAt {v : VA} (h : ctWriteScope args v) : mapped v ∧ wr v = true := by
  rcases h with h|h
  · obtain ⟨i,hi,rfl⟩ := stackAt h; exact mappedStk (by omega)
  · obtain ⟨i,hi,rfl⟩ := outAt h; exact mappedStk (by omega)

theorem dataMapped {v : VA} (h : ctDataScope kernelLayout args v) : mapped v := by
  rcases h with h|h|h|h
  · obtain ⟨i,hi,rfl⟩ := rodataAt h
    have z := sizes
    exact (mappedUp (by omega) (rodataPage hi)).1
  · exact (writeMappedAt (.inl h)).1
  · obtain ⟨i,hi,rfl|rfl⟩ := inAt h <;> exact (mappedStk (by omega)).1
  · exact (writeMappedAt (.inr h)).1

theorem scopeFoot {v : VA} (h : ctFullScope kernelLayout args v) : SignerFootprint record v := by
  obtain ⟨w,hw,tag⟩ := h
  have t : v.toNat % 2^56 = w.toNat % 2^56 := by
    have e : (v &&& 0x00ffffffffffffff#64).toNat = (w &&& 0x00ffffffffffffff#64).toNat :=
      congrArg BitVec.toNat tag
    simpa only [BitVec.toNat_and,BitVec.toNat_ofNat,
      show 0x00ffffffffffffff % 2^64 = 2^56 - 1 from by decide,
      Nat.and_two_pow_sub_one_eq_mod] using e
  have z := sizes
  rcases hw with a|a|a|a|a
  · obtain ⟨i,hi,rfl⟩ := codeAt a; rw [up_nat (by omega)] at t; exact foot (.inl (by omega)) t
  · obtain ⟨i,hi,rfl⟩ := rodataAt a; rw [up_nat (by omega)] at t; exact foot (.inl (by omega)) t
  · obtain ⟨i,hi,rfl⟩ := stackAt a; rw [stk_nat (by omega)] at t; exact foot (.inr (by omega)) t
  · obtain ⟨i,hi,rfl|rfl⟩ := inAt a <;> rw [stk_nat (by omega)] at t <;> exact foot (.inr (by omega)) t
  · obtain ⟨i,hi,rfl⟩ := outAt a; rw [stk_nat (by omega)] at t; exact foot (.inr (by omega)) t

/-! ## Bytes -/
def bytes32 (f : Nat → BitVec 8) : Bytes 32 :=
  ⟨ByteArray.mk (Array.ofFn fun i : Fin 32 => UInt8.ofNat (f i.val).toNat),by simp [ByteArray.size]⟩

private theorem bytes32_get (f : Nat → BitVec 8) (i : Fin 32) :
    BitVec.ofNat 8 ((bytes32 f).val.get! i.val).toNat = f i.val := by
  have h : ((bytes32 f).val.get! i.val) = UInt8.ofNat (f i.val).toNat := by
    simp [bytes32,ByteArray.get!,i.isLt]
  rw [h]
  apply BitVec.eq_of_toNat_eq
  simp

def key : Bytes 32 := bytes32 fun i => highByte (BitVec.ofNat 64 (0x80000000 + (0x1f200 + i)))
def message : Bytes 32 := bytes32 fun i => highByte (BitVec.ofNat 64 (0x80000000 + (0x1f220 + i)))

theorem entryU : CtSignEntryU kernelLayout args KernelImage.image key message none stateH := by
  have z := sizes
  refine ⟨?_,rfl,rfl,rfl,rfl,by decide +kernel,rfl,rfl,rfl,rfl,by decide,?_,?_,?_,?_,?_⟩
  · exact (up_add _ 0).symm
  · intro i
    change userMem stateH (stk 0x1f200 + BitVec.ofNat 64 i.val) = _
    unfold key
    rw [bytes32_get,stk_add]
    have := i.isLt
    exact stackByte (by omega)
  · intro i
    change userMem stateH (stk 0x1f220 + BitVec.ofNat 64 i.val) = _
    unfold message
    rw [bytes32_get,stk_add]
    have := i.isLt
    exact stackByte (by omega)
  · intro _ h; cases h
  · intro i hi
    have r := KernelImage.textRange hi
    change userMem stateH (up (bias + Facts.ct.envelope) + BitVec.ofNat 64 i) = _
    rw [up_add,byteAt (by omega) (by rw [codePage hi]; rfl)]
    have e : (BitVec.ofNat 64 (bias + Facts.ct.envelope + i)).toNat = bias + Facts.ct.envelope + i := by
      rw [BitVec.toNat_ofNat]; omega
    unfold highByte
    dsimp only
    rw [e,ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_left (by omega)]
    have o : bias + Facts.ct.envelope + i - bias = Facts.ct.envelope + i := by omega
    rw [o]; rfl
  · intro i hi
    have r := KernelImage.dataRange hi
    change userMem stateH (up (bias + Facts.ct.gTable) + BitVec.ofNat 64 i) = _
    rw [up_add,byteAt (by omega) (by rw [rodataPage hi]; rfl)]
    have e : (BitVec.ofNat 64 (bias + Facts.ct.gTable + i)).toNat = bias + Facts.ct.gTable + i := by
      rw [BitVec.toNat_ofNat]; omega
    unfold highByte
    dsimp only
    rw [e,ite_eq_right (by omega),ite_eq_left (by omega)]
    have o : bias + Facts.ct.gTable + i - bias = Facts.ct.gTable + i - Facts.load0Vaddr := by omega
    rw [o]; rfl

theorem resident : CtSignResident kernelLayout args stateH := by
  refine ⟨?_,?_,?_⟩
  · intro v h
    have m : mapped v := h.elim (fun c => (codeMapped c).1) dataMapped
    rw [readMappedOf m]; rfl
  · intro v h
    obtain ⟨m,x⟩ := codeMapped h
    obtain ⟨_,_,_,_,_,_,_,_,f⟩ := readbackOf v m
    rw [f x]; rfl
  · intro v h
    obtain ⟨m,w⟩ := writeMappedAt h
    unfold IsaWitness.Std.Leak.el0WritePA?
    rw [Option.isSome_map]
    exact writeMapped m w

/-! ## Processor and system -/
private theorem idView : idViewOf (start ∅) = gb10IdView (featureAt (start ∅).regs) := by
  have c : (start ∅).regs.bank_BitVec_64 .CTR_EL0 = OSWitness.Generated.el0.ctr := by decide +kernel
  have d : (start ∅).regs.bank_BitVec_64 .DCZID_EL0 = OSWitness.Generated.el0.dczid := by decide +kernel
  have f : (start ∅).regs.bank_BitVec_64 .CNTFRQ_EL0 = OSWitness.Generated.el0.cntfrq := by decide +kernel
  unfold idViewOf gb10IdView
  change ({ ctr := (start ∅).regs.bank_BitVec_64 .CTR_EL0,
            dczid := (start ∅).regs.bank_BitVec_64 .DCZID_EL0,
            cntfrq := (start ∅).regs.bank_BitVec_64 .CNTFRQ_EL0,
            features := featureAt (start ∅).regs } : OSWitness.Chip.IdView) = _
  rw [c,d,f]; rfl

theorem reset_eq : seeReset stateH = stateH := reset memH

private theorem normal {v : VA} (h : mapped v) :
    IsaWitness.Release.Export.ReadReadyView.NormalLeaf stateH v := by
  obtain ⟨m,hm,_⟩ := (readbackOf v h).2
  have p := present hm
  obtain ⟨c,hc,l,t⟩ := lowConfig p.1
  obtain ⟨⟨w,x⟩,pc⟩ := Option.isSome_iff_exists.mp p.2
  intro d hd m a desc q leaf
  rw [hc] at hd; cases hd
  rw [(translations l t p.1 pc ⟨false,true,false,true⟩).1] at leaf
  cases leaf
  have f := facts l p.1 pc
  simp [Cfg.attrs,f.idx,l.mair,Attrs.device]

theorem memOS : CtSignEntryMemOS kernelLayout args (featureAt stateH.regs) stateH := by
  have os : IsaWitness.Std.Release.OsMaintainedPremises stateH := maintained memH dataBacked
  have ch := (chip memH).chip
  have hst := host memH
  refine ⟨disjoint,?_,?_,?_,?_,hst,ch,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals try rw [reset_eq]
  · exact readDescDisjoint
  · intro v _ c hc a ha i hi
    have r := reads hc _ a ha
    exact backed (.inl (by unfold tables; omega))
  · exact fun v h _ => normal (dataMapped h)
  · exact os
  · refine ⟨IsaWitness.Release.Export.OS.Standard.Soft.ofMaintained os.software,?_⟩
    have h : ∀ m : Memory, idViewOf (start m) = idViewOf (start ∅) := fun _ => rfl
    rw [regs_eq]
    exact (h memH).trans idView
  · exact entryRun memH
  · have h : IsaWitness.Std.Cycle.Proof.CfgScope (start ∅) := by
      unfold IsaWitness.Std.Cycle.Proof.CfgScope; decide +kernel
    unfold IsaWitness.Std.Cycle.Proof.CfgScope at h ⊢
    rw [regs_eq]; exact h
  · exact emulator memH
  · exact user memH
  · exact cfg
  · rw [regs_eq]
    have h1 : featureAt (start ∅).regs .FEAT_VHE = true := by decide +kernel
    have h2 : IsaWitness.Std.SimdAccess.el2At (start ∅).regs = true := by
      unfold IsaWitness.Std.SimdAccess.el2At; decide +kernel
    have h3 : IsaWitness.Std.SimdAccess.hostBits (start ∅).regs = true := by
      unfold IsaWitness.Std.SimdAccess.hostBits; decide +kernel
    change (featureAt (start ∅).regs .FEAT_VHE && IsaWitness.Std.SimdAccess.el2At (start ∅).regs &&
      IsaWitness.Std.SimdAccess.hostBits (start ∅).regs) = true
    rw [h1,h2,h3]; rfl
  · rw [regs_eq]; decide +kernel
  · exact total _
  · rw [regs_eq]; decide +kernel
  · rw [regs_eq]; decide +kernel
  · rw [regs_eq]; exact ⟨by decide +kernel,by decide +kernel⟩
  · rw [regs_eq]; exact ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩
  · rw [regs_eq]; decide +kernel
  · exact fun h => ArmFull.__InstrEnc.noConfusion h

theorem onCore : OnCore stateH := by
  refine ⟨IsaWitness.ModelIface.Step.Leak.L3A.Mapped.witnessPe,?_⟩
  have h := core.1
  rw [← regs_eq] at h
  exact ⟨h.1,h.2.1,h.2.2⟩

/-- All entry conditions of the signing claim hold together on one state of a program that is
loaded at 0xe19a13600000, with stack and inputs in the stack range at 0xffffcb600000. -/
theorem entryConditions :
    CtSignX kernelLayout args KernelImage.image (featureAt stateH.regs) key message none
      record kernel stateH ∧ OnCore stateH ∧
    EntryY.AccessOK (ctFullScope kernelLayout args) kernel stateH :=
  ⟨⟨environment (fun _ => scopeFoot),entryU,memOS,resident⟩,onCore,bootAccess⟩

end CertiFFI.Programs.Signer.Runtime.Seal.HighWitness
end
