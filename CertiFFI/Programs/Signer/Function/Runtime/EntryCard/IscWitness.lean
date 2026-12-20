/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Runtime.EntryCard.IscDefs
public import CertiFFI.Programs.Signer.Function.Runtime.SealWitness.Arch.Stores
public import CertiFFI.Programs.Signer.Function.Runtime.SealWitness.Evidence.Process
public import CertiFFI.Programs.Signer.Function.Runtime.SealWitness.Program.Loads
public import CertiFFI.Programs.Signer.Function.Card.LessThanBit.EntryTransferFramed

/-! D2710–D2712. A state that satisfies IsCanonical's entry contract XI.
It is built directly: the synthetic machine's page tables, system registers
and image, the PC at IsCanonical's first instruction, a 72-byte argument in
X0. No execution reaches it and none is claimed. -/
@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Runtime.EntryCard.Canonical
open Seal Seal.ProgramWitness Seal.ArchWitness Seal.Evidence Seal.Evidence.Join
open CertiFFI.Programs.Signer.Function.Card.LessThanBit
open CertiFFI.Programs.Signer.Function.Card.IsCanonical
open CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary
open OSWitness.Standard OSWitness.Linux OSWitness.Contract OSWitness.Machine OSWitness.Deploy
open IsaWitness.Std (State)
open IsaWitness.Std.Cycle (seeReset)
open IsaWitness.Std.UserView
open IsaWitness.ModelIface.Arch.Export.QuietPoll (QuietPend)
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

/-- The constructed entry state. -/
abbrev cs : State := stateOf .canonical

theorem mem {v : VA} (h : mapped v) : userMem cs v = some (canonicalByte v) :=
  (readbackOf (bt := .canonical) v h).1

theorem word (p w : VA)
    (h : ∀ i : Fin 8, (pageClass (page (p + BitVec.ofNat 64 i.val))).isSome = true ∧
      canonicalByte (p + BitVec.ofNat 64 i.val) = octet w i.val) : WordAt cs p w := by
  have hw := CertiFFI.Card.Rules.Release.Export.SvebAbiView.read64_of_bytes w
    (CertiFFI.Card.OS.Standard.abiView (userSide cs)) 0 p (by
      intro i hi
      rw [Nat.zero_add]
      exact (mem (h ⟨i,hi⟩).1).trans (congrArg some (h ⟨i,hi⟩).2))
  have idw : w.extractLsb' 0 64 = w := by
    apply BitVec.eq_of_toNat_eq
    simp
  rw [idw] at hw
  exact hw

/-- Below the heap the two boots hold the same bytes. -/
theorem sameLow {v : VA} (h : v.toNat < 0x20000000) : canonicalByte v = virtualByte v := by
  unfold canonicalByte canonicalWords
  simp only [List.find?]
  repeat (rw [decide_eq_false (by omega)])

/-- Outside the vvar pages and the kernel's rseq fields every low address is in the working set. -/
theorem inFoot {v : VA}
    (h : v.toNat < 0x50000840 ∨ (0x60010000 ≤ v.toNat ∧ v.toNat < 2^55)) :
    SignerFootprint record v := by
  refine ⟨?_,?_,?_⟩
  · rw [← BitVec.testBit_toNat]; exact Nat.testBit_lt_two_pow (by omega)
  · rintro ⟨w,tag,j,hj,rfl⟩
    have small : vvarLen ≤ 0x10000 := by decide
    change (0x60000000#64 + BitVec.ofNat 64 j).toNat % 2^56 = _ at tag
    simp only [BitVec.toNat_add,BitVec.toNat_ofNat] at tag
    omega
  · rintro ⟨w,tag,b,mem,j,hj,rfl⟩
    change b ∈ (linuxRseq 0x50000840#64).kernelFields at mem
    simp only [linuxRseq,List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl|rfl|rfl <;> dsimp at hj <;> simp only [BitVec.toNat_add,BitVec.toNat_ofNat] at tag <;> omega

theorem env : Environment record (SignerFootprint record) kernel cs := by
  have proc := joint.2.1
  have zeros : ∀ i : Fin 8, let v := ProcessChecks.base + 8 + BitVec.ofNat 64 i.val;
      (pageClass (page v)).isSome = true ∧ canonicalByte v = 0 := by decide +kernel
  have four : ∀ i : Fin 4, let v := ProcessChecks.base + 16 + BitVec.ofNat 64 i.val;
      (pageClass (page v)).isSome = true ∧ canonicalByte v = 0 := by decide +kernel
  have flags : readLE (userMem cs) (record.rseqArea + 16) 4 = some 0 := by
    apply ProcessChecks.zeroRead
    intro i hi
    exact (mem (four ⟨i,hi⟩).1).trans (congrArg some (four ⟨i,hi⟩).2)
  have pending : QuietPend cs.regs := by unfold QuietPend; decide +kernel
  exact ⟨rfl,pending,proc.policy.1,proc.policy.2.2.2.1,proc.filter,proc.policy.2.2.2.2,
    proc.mode,quietAt (fun i hi => (mem (zeros ⟨i,hi⟩).1).trans (congrArg some (zeros ⟨i,hi⟩).2)),
    isolated,proc.registered,flags,proc.tagged⟩

/-- The entry data: a zero scalar at `canonicalArg`, the entry link register and stack pointer. -/
def args : IscE Scalar :=
  ⟨CertiFFI.Programs.Signer.Spec.Secp256k1.Scalar.ofLimbs 0 0 0 0 0 0 0 0, canonicalArg,
    xOf .canonical ⟨30,by decide⟩, 0x7000f000⟩

/-- The allocator words of the entry state. -/
def rt : IscRt where
  tls := 0x50000800
  cnt := 1
  heap := 0x20060000
  pg := 0x20040000
  blk := 0x20050000
  nxt := 0x20050050
  count := 0x0000000300000001
  freed := 0
  l1 := 0x30000000
  l2 := 0x30020000

/-- IsCanonical's first instruction. -/
abbrev base : VA := record.base + isCanonicalOff

private theorem resident {v : VA} (h : (pageClass (page v)).isSome = true) :
    (IsaWitness.Std.Translate.el0ReadByte? cs v).isSome := by
  have r := readMappedOf (bt := .canonical) h
  rw [resetState] at r
  rw [r]; rfl

private theorem writes {v : VA} (h : pageClass (page v) = some (true,false)) :
    (IsaWitness.Std.Translate.el0Write? (seeReset cs) v).isSome :=
  writeMapped (bt := .canonical) (mapped_of_page h) (by rw [wr, h]; rfl)

private theorem fetches {v : VA} (h : pageClass (page v) = some (false,true)) :
    (IsaWitness.Std.Translate.el0FetchPA? cs v).isSome := by
  obtain ⟨_,m,_,_,_,_,_,_,f⟩ := readbackOf (bt := .canonical) v (mapped_of_page h)
  rw [f (by rw [ex, h]; rfl)]; rfl

/-- Every store byte is on a writable data page. -/
private theorem storePages : ∀ x ∈ rt.stores args.sp0, ∀ i : Fin x.2,
    pageClass (page (x.1 + BitVec.ofNat 64 i.val)) = some (true,false) := by decide +kernel

/-- Every byte the call stores or loads as data is mapped and in the working set. -/
private theorem dataPages : ∀ x ∈ rt.stores args.sp0 ++ rt.words record args.pa, ∀ i : Fin x.2,
    let v := x.1 + BitVec.ofNat 64 i.val
    (pageClass (page v)).isSome = true ∧
      (v.toNat < 0x50000840 ∨ (0x60010000 ≤ v.toNat ∧ v.toNat < 2^55)) := by decide +kernel

theorem warm : Warm rt record args cs where
  thread := by rw [resetState]; rfl
  trap := by rw [resetState]; unfold Step.FgtTpidrOff; decide +kernel
  counter := word _ _ (by decide +kernel)
  heap := word _ _ (by decide +kernel)
  selected := word _ _ (by decide +kernel)
  owner := word _ _ (by decide +kernel)
  head := word _ _ (by decide +kernel)
  page := by decide
  warm := by decide
  next := word _ _ (by decide +kernel)
  count := word _ _ (by decide +kernel)
  occupied := by decide +kernel
  freed := word _ _ (by decide +kernel)
  root := word _ _ (by decide +kernel)
  level1 := word _ _ (by decide +kernel)
  level2 := word _ _ (by decide +kernel)
  aligned := by decide +kernel
  bound := by decide +kernel
  reserve := by decide +kernel
  low := by decide +kernel
  apart := by decide +kernel
  alias := fun x _ i _ => wna (bt := .canonical) _ 1
  writable := fun x hx i hi => writes (storePages x hx ⟨i,hi⟩)
  normal := fun x hx i hi => normalMapped (bt := .canonical) (dataPages x hx ⟨i,hi⟩).1
  covered := fun x hx i hi => inFoot (dataPages x hx ⟨i,hi⟩).2

theorem image : ImageAt record cs where
  readOnly := by
    intro j hj
    have room : Facts.load0Filesz ≤ Facts.load0Memsz := by decide
    have pos : (pointer (Facts.load0Vaddr + j)).toNat = bias + (Facts.load0Vaddr + j) := by
      unfold Facts.load0Filesz at hj
      unfold pointer bias Facts.load0Vaddr
      rw [BitVec.toNat_ofNat]; omega
    have low : (pointer (Facts.load0Vaddr + j)).toNat < 0x20000000 := by
      rw [pos]
      unfold Facts.load0Filesz at hj
      unfold bias Facts.load0Vaddr
      omega
    have pg := pageCheck_sound roCheck (v := pointer (Facts.load0Vaddr + j))
      (by rw [pos]; omega) (by rw [pos]; omega)
    refine ⟨_,fileByte_eq width0From0 hj,?_⟩
    rw [pointer_eq (r := record) rfl, mem (mapped_of_page pg), sameLow low, ro_contents j hj]
  text := by
    have pages : ∀ i < Facts.load1Filesz,
        pageClass (page (pointer Facts.load1Vaddr + BitVec.ofNat 64 i)) = some (false,true) := by
      intro i hi
      apply pageCheck_sound textCheck <;>
        simp only [pointer, BitVec.toNat_add, BitVec.toNat_ofNat, bias, Facts.load1Vaddr,
          Facts.load1Filesz, Facts.load1Memsz] at * <;> omega
    have img := codeImageOf (bt := .canonical) pages
    rw [pointer_eq (r := record) rfl]
    intro i hi
    have at_i := img i hi
    have same : pointer Facts.load1Vaddr + BitVec.ofNat 64 i = pointer (Facts.load1Vaddr + i) := by
      unfold pointer
      rw [← BitVec.ofNat_add, Nat.add_assoc]
    have low : (pointer (Facts.load1Vaddr + i)).toNat < 0x20000000 := by
      unfold Facts.load1Filesz at hi
      unfold pointer bias Facts.load1Vaddr
      rw [BitVec.toNat_ofNat]; omega
    have byte : dataOf .canonical (pointer Facts.load1Vaddr + BitVec.ofNat 64 i) =
        (hexByteAt SignerImage.seg1 i).getD 0 := by
      rw [same]
      exact (sameLow low).trans (text_contents i hi)
    dsimp only at at_i
    rw [byte] at at_i
    exact at_i
  got := word _ _ (by decide +kernel)
  slot := word _ _ (by decide +kernel)
  bound := by decide
  aligned := by decide

private theorem zeroLimbs : iscLimbs args.a = [0,0,0,0,0,0,0,0] := by
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7⟩ :=
    (CertiFFI.Programs.Signer.Spec.Secp256k1.Scalar.withLimbs 0 0 0 0 0 0 0 0).property
  simp only [iscLimbs, args, CertiFFI.Programs.Signer.Spec.Secp256k1.Scalar.ofLimbs,
    h0, h1, h2, h3, h4, h5, h6, h7]
  rfl

theorem entry : iscEntry iscLimbs base args (userSide cs) := by
  have out : ∀ j : Fin 228, args.ret ≠ base + BitVec.ofNat 64 j.val := by decide +kernel
  have limbs : ∀ i : Fin 8, ∀ j : Fin 8,
      let v := IsaWitness.Std.UserView.Abi.addr args.pa (8 + 8 * i.val) + BitVec.ofNat 64 j.val
      ((pageClass (page v)).isSome = true ∧
        canonicalByte v = octet 0 j.val) := by decide +kernel
  have zero : ∀ i : Fin 8, ([0,0,0,0,0,0,0,0] : List (BitVec 64)).getD i.val 0 = 0 := by decide
  exact ⟨⟨rfl,rfl,rfl,fun j hj => out ⟨j,hj⟩,by decide +kernel,
    fun i hi => by rw [zeroLimbs, zero ⟨i,hi⟩]; exact word _ _ (limbs ⟨i,hi⟩),by decide +kernel,by decide +kernel,by decide +kernel,
    rfl,rfl,by decide +kernel⟩,rfl⟩

theorem quiet : Quiet cs where
  btype := rfl
  absent := (chip (bt := .canonical) (memoryOf .canonical)).featOff
  ls64 := by rw [resetState]; decide +kernel
  tlb := EntryTransfer.tlb_off (by rw [resetState]; exact dataBacked)
  a64 := fun h => ArmFull.__InstrEnc.noConfusion h

private theorem footprint : ∀ v, iscFv record args.pa args.sp0 v → SignerFootprint record v := by
  rintro v ⟨_,h⟩
  apply inFoot
  rcases h with ⟨o,ho,j,hj,rfl⟩ | ⟨j,hj,rfl⟩ | ⟨lo,hi⟩
  · left
    simp only [protectedImage, List.mem_cons, List.not_mem_nil, or_false] at ho
    have hb : record.base.toNat = 0x400000 := rfl
    rcases ho with rfl|rfl|rfl|rfl <;>
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat, hb, Facts.load0Vaddr, Facts.load0Memsz,
        Facts.load1Vaddr, Facts.load1Memsz, Facts.load2Vaddr, Facts.load2Memsz, Facts.dataSlot]
        at * <;> omega
  · left
    have b : args.pa.toNat = 0x20010100 := by decide +kernel
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, b]; omega
  · right
    have a : args.sp0.toNat = 0x7000f000 := by decide +kernel
    have b : record.stackHi.toNat = 0x70010000 := by decide +kernel
    omega

private theorem outside : ∀ x ∈ iscCallees record, ∀ j : Fin x.2,
    args.ret ≠ x.1 + BitVec.ofNat 64 j.val := by decide +kernel

/-- XI holds of the constructed state. -/
theorem iscEntryAt : XI record args kernel cs := by
  have system : iscSysW base args cs := by
    have leaves : ∀ i : Fin 64,
        (pageClass (page (args.pa + 8 + BitVec.ofNat 64 i.val))).isSome = true := by decide +kernel
    have object : ∀ j : Fin 72,
        (pageClass (page (args.pa + BitVec.ofNat 64 j.val))).isSome = true := by decide +kernel
    have code : ∀ j : Fin 228,
        pageClass (page (base + BitVec.ofNat 64 j.val)) = some (false,true) := by decide +kernel
    have frame : ∀ j : Fin 64,
        pageClass (page (args.sp0 - 64 + BitVec.ofNat 64 j.val)) = some (true,false) := by
      decide +kernel
    have conf := chip (bt := .canonical) (memoryOf .canonical)
    have sys : EntryS base args.pa cs := by
      refine ⟨?_,fun i hi _ => normalMapped (bt := .canonical) (leaves ⟨i,hi⟩),
        fun j _ c hc a ha i hi => fetchBacked (bt := .canonical) _ c hc a ha i hi,
        host (bt := .canonical) (memoryOf .canonical),conf.chip,?_,?_,?_,?_,?_,?_,?_,conf.feat⟩
      · rw [resetState]; exact readDescDisjoint
      · rw [resetState]; exact maintained (memoryOf .canonical) dataBacked
      · rw [resetState]; exact entryRun (memoryOf .canonical)
      · rw [resetState]; unfold IsaWitness.Std.Cycle.Proof.CfgScope; decide +kernel
      · rw [resetState]; exact emulator (memoryOf .canonical)
      · rw [resetState]; exact Seal.ArchWitness.user (memoryOf .canonical)
      · rw [resetState]; exact cfg
      · rw [resetState]; rfl
    refine ⟨⟨sys,fun j hj => resident (object ⟨j,hj⟩),fun j hj => fetches (code ⟨j,hj⟩)⟩,?_⟩
    intro j hj
    have w := writes (frame ⟨j,hj⟩)
    rw [resetState] at w
    unfold IsaWitness.Std.Leak.el0WritePA?
    rw [Option.isSome_map]
    exact w
  exact ⟨env,footprint,by decide +kernel,
    fun x hx j hj => outside x hx ⟨j,hj⟩,entry,system,quiet,by decide +kernel,image,rt,warm⟩

/-- **XI is inhabited.** -/
theorem iscEntryWitness : IscEntryWitness := ⟨record,args,kernel,cs,iscEntryAt⟩

/-- XI is inhabited by a state whose registers match a core of the chip. -/
theorem iscEntryChipWitness :
    ∃ r e k s, XI r e k s ∧ ∃ i : Fin 20,
      IsaWitness.Chip.CoreMatches (IsaWitness.Chip.GB10.core i) s.regs := by
  have regs : ∀ m : Memory, (Seal.ArchWitness.initial .canonical m).regs =
      (Seal.ArchWitness.initial .canonical ∅).regs := fun _ => rfl
  have chip : IsaWitness.Chip.CoreMatches
      (IsaWitness.Chip.GB10.core IsaWitness.ModelIface.Step.Leak.L3A.Mapped.witnessPe)
      cs.regs := by
    have eq : cs.regs = (Seal.ArchWitness.initial .canonical ∅).regs :=
      regs (Seal.ArchWitness.memoryOf .canonical)
    rw [eq]
    exact (Seal.ArchWitness.core (bt := .canonical)).1
  exact ⟨record,args,kernel,cs,iscEntryAt,_,chip⟩

end CertiFFI.Programs.Signer.Runtime.EntryCard.Canonical
end
