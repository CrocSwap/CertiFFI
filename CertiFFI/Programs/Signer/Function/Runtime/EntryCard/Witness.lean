/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Runtime.EntryCard.WalkAccess
public import CertiFFI.Programs.Signer.Function.Runtime.EntryCard.Callees.FreeObjState
public import CertiFFI.Programs.Signer.Function.Runtime.EntryCard.IscDefs
public import CertiFFI.Programs.Signer.Function.Runtime.SealWitness.Arch.Chip
public import CertiFFI.Programs.Signer.Function.Runtime.SealWitness.Arch.Stores
public import CertiFFI.Programs.Signer.Function.Runtime.SealWitness.Evidence.User
public import CertiFFI.Programs.Signer.Function.Runtime.SealWitness.Evidence.Process
public import CertiFFI.Programs.Signer.Function.Runtime.SealWitness.Program.Loads
public import CertiFFI.Programs.Signer.Function.Runtime.EntryCard.Defs
public import CertiFFI.Programs.Signer.Function.Card.LessThanBit.EntryTransferResident
import CertiFFI.Card.Interrupt.FetchAt

/-! Direct non-vacuity witness for `Words.lessThanBit` (`XL`) on `stateOf .comparator`
(D2975: built directly from the shared `SealWitness` machine without the retired v2 mimalloc
route). Also exports reusable `compState`, `compMem`, `compEnv`, `compImage`, and `compWalks`
for `EntryCT0Witness`, `E2.WrapperWitness`, and `CTKernel.EntryWitness`. -/
@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Runtime.EntryCard
open CertiFFI.Card.Interrupt.Entry
open Seal Seal.ProgramWitness Seal.ArchWitness Seal.Evidence Seal.Evidence.Join
open CertiFFI.Programs.Signer.Function.Card.LessThanBit
open CertiFFI.Card.Rules.Release.Export
open CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary
open OSWitness.Standard OSWitness.Linux OSWitness.Contract OSWitness.Machine
open IsaWitness.Std (State)
open IsaWitness.Std.Cycle (seeReset)
open IsaWitness.ModelIface.Model IsaWitness.Chip
open IsaWitness.ModelIface.Arch.Export.QuietPoll (QuietPend)
open IsaWitness.ModelIface.Step.Leak.L3A.Mapped (witnessPe)
open Callees
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 2500000

attribute [local instance] IsaWitness.Release.Export.SveV1Closed.step_StepFacts

/-- Direct comparator entry state (`PC = pointer Facts.lessThanBitOff`, `X0 = comparatorArg0`,
`X1 = comparatorArg1`, `X30 = entry`, same page tables and image memory as `stateOf .seal`). -/
abbrev compState : State := stateOf .comparator

abbrev compPC : VA := addr record Facts.lessThanBitOff

private theorem byteOf_comp_eq : byteOf .comparator = byteOf .seal := by
  funext j
  unfold byteOf
  rfl

private theorem memoryOf_comp_eq : memoryOf .comparator = memoryOf .seal := by
  unfold memoryOf
  rw [byteOf_comp_eq]

private theorem initial_comp_eq (m : Memory) :
    initial .comparator m = edit (initial .seal m) comparatorEntry (Vector.ofFn comparatorX) := by
  simp only [initial, edit, editRegs, pcOf, xOf]

theorem comp_eq_edit : compState = edit state comparatorEntry (Vector.ofFn comparatorX) := by
  unfold compState state stateOf
  rw [memoryOf_comp_eq]
  exact initial_comp_eq (memoryOf .seal)

theorem comp_hop : Step.Hop (seeReset state) (seeReset compState) := by
  rw [comp_eq_edit, seeReset_edit]
  refine ⟨takenInv_edit _ _ _, fun v => ?_⟩
  exact IsaWitness.Release.Export.S3RebuildCfg.cfgAt_of_agree
    (agree_edit (ls := IsaWitness.Release.Export.S3RebuildCfg.rebuildLocs) (seeReset state).regs comparatorEntry (Vector.ofFn comparatorX)
      (by decide +kernel) (by decide +kernel)) v

theorem compWalks : CertiFFI.Card.Walk.Walks (seeReset state) (seeReset compState) :=
  .snoc (.refl _) comp_hop

theorem compMem {v : VA} (h : mapped v) : userMem compState v = some (virtualByte v) :=
  (readbackOf (bt := .comparator) v h).1

theorem compWord (p w : VA)
    (h : ∀ i : Fin 8, (pageClass (page (p + BitVec.ofNat 64 i.val))).isSome = true ∧
      virtualByte (p + BitVec.ofNat 64 i.val) = octet w i.val) : WordAt compState p w := by
  have hw := IsaWitness.Release.Export.SvebAbiView.read64_of_bytes w
    (CertiFFI.Card.OS.Standard.abiView (userSide compState)) 0 p (by
      intro i hi
      rw [Nat.zero_add]
      exact (compMem (h ⟨i,hi⟩).1).trans (congrArg some (h ⟨i,hi⟩).2))
  have idw : w.extractLsb' 0 64 = w := by
    apply BitVec.eq_of_toNat_eq
    simp
  rw [idw] at hw
  exact hw

theorem compEnv : Environment record (SignerFootprint record) kernel compState := by
  have proc := joint.2.1
  have zeros : ∀ i : Fin 8, let v := ProcessChecks.base + 8 + BitVec.ofNat 64 i.val;
      (pageClass (page v)).isSome = true ∧ virtualByte v = 0 := by decide +kernel
  have four : ∀ i : Fin 4, let v := ProcessChecks.base + 16 + BitVec.ofNat 64 i.val;
      (pageClass (page v)).isSome = true ∧ virtualByte v = 0 := by decide +kernel
  have flags : readLE (userMem compState) (record.rseqArea + 16) 4 = some 0 := by
    apply ProcessChecks.zeroRead
    intro i hi
    exact (compMem (four ⟨i,hi⟩).1).trans (congrArg some (four ⟨i,hi⟩).2)
  have pending : QuietPend compState.regs := by unfold QuietPend; decide +kernel
  exact ⟨rfl,pending,proc.policy.1,proc.policy.2.2.2.1,proc.filter,
    proc.mode.1,quietAt (fun i hi => (compMem (zeros ⟨i,hi⟩).1).trans (congrArg some (zeros ⟨i,hi⟩).2)),
    isolated,proc.registered,flags,proc.tagged⟩

theorem compCore : CoreMatches (GB10.core witnessPe) compState.regs := by
  have regs : ∀ m : Memory, (initial .comparator m).regs = (initial .comparator ∅).regs := fun _ => rfl
  have eq : compState.regs = (initial .comparator ∅).regs := regs (memoryOf .comparator)
  rw [eq]
  exact (core (bt := .comparator)).1

theorem compSys : CardEntryS compPC comparatorArg0 comparatorArg1 compState := by
  have leavesA : ∀ i : Fin 32,
      (pageClass (page (comparatorArg0 + 8 + BitVec.ofNat 64 i.val))).isSome = true := by decide +kernel
  have leavesB : ∀ i : Fin 32,
      (pageClass (page (comparatorArg1 + 8 + BitVec.ofNat 64 i.val))).isSome = true := by decide +kernel
  have conf := chip (bt := .comparator) (memoryOf .comparator)
  have htlb : ArmFull.Register.__tlb_enabled.get (seeReset compState).regs = false := by
    rw [resetState]
    change ArmFull.Register.__tlb_enabled.get (initial .comparator ∅).regs = false
    decide +kernel
  have ha64 : (seeReset compState).regs.«__ThisInstrEnc» ≠ .__T16 := by
    rw [resetState]
    exact fun h => ArmFull.__InstrEnc.noConfusion h
  refine ⟨?_, fun i hi _ => normalMapped (bt := .comparator) (leavesA ⟨i,hi⟩),
    fun i hi _ => normalMapped (bt := .comparator) (leavesB ⟨i,hi⟩),
    fun j _ c hc a ha i hi => fetchBacked (bt := .comparator) _ c hc a ha i hi,
    host (bt := .comparator) (memoryOf .comparator), conf.chip, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    conf.feat, conf.featOff, htlb, ha64⟩
  · rw [resetState]; exact readDescDisjoint
  · rw [resetState]; exact maintained (memoryOf .comparator) dataBacked
  · rw [resetState]; exact entryRun (memoryOf .comparator)
  · rw [resetState]; unfold IsaWitness.Std.Cycle.Proof.CfgScope; decide +kernel
  · rw [resetState]; exact emulator (memoryOf .comparator)
  · rw [resetState]; exact Seal.ArchWitness.user (memoryOf .comparator)
  · rw [resetState]; exact cfg
  · rw [resetState]; rfl

theorem compCodeBytes : ∀ i < 140, let p := compPC + BitVec.ofNat 64 i
    userMem compState p = some (virtualByte p) := by
  have pg : ∀ i : Fin 140, (pageClass (page (compPC + BitVec.ofNat 64 i.val))).isSome = true := by
    decide +kernel
  intro i hi
  exact compMem (pg ⟨i, hi⟩)

theorem compPresent : ∀ p, p = comparatorArg0 ∨ p = comparatorArg1 → ∀ i < 32,
    (userMem compState (p + 8 + BitVec.ofNat 64 i)).isSome := by
  have pgA : ∀ i : Fin 32, (pageClass (page (comparatorArg0 + 8 + BitVec.ofNat 64 i.val))).isSome = true := by
    decide +kernel
  have pgB : ∀ i : Fin 32, (pageClass (page (comparatorArg1 + 8 + BitVec.ofNat 64 i.val))).isSome = true := by
    decide +kernel
  intro p hp i hi
  rcases hp with rfl | rfl
  · rw [compMem (pgA ⟨i, hi⟩)]; rfl
  · rw [compMem (pgB ⟨i, hi⟩)]; rfl

theorem compLink : entry.toNat % 4 = 0 := by decide +kernel

theorem compOutside : ¬ SvebM1b.InLine compPC 35 entry := by
  have n : ∀ j : Fin 35, entry ≠ compPC + BitVec.ofNat 64 (4 * j.val) := by decide +kernel
  rintro ⟨i, hi, e⟩
  exact n ⟨i, hi⟩ e

theorem compLowRet : entry.toNat < 2 ^ 55 := by decide +kernel

theorem compImage : ImageAt record compState where
  readOnly := by
    intro j hj
    have room : Facts.load0Filesz ≤ Facts.load0Memsz := by decide
    have pos : (pointer (Facts.load0Vaddr + j)).toNat = bias + (Facts.load0Vaddr + j) := by
      unfold Facts.load0Filesz at hj
      unfold pointer bias Facts.load0Vaddr
      rw [BitVec.toNat_ofNat]; omega
    have pg := pageCheck_sound roCheck (v := pointer (Facts.load0Vaddr + j))
      (by rw [pos]; omega) (by rw [pos]; omega)
    refine ⟨_, fileByte_eq width0From0 hj, ?_⟩
    rw [pointer_eq (r := record) rfl, compMem (mapped_of_page pg), ro_contents j hj]
  text := by
    have pages : ∀ i < Facts.load1Filesz,
        pageClass (page (pointer Facts.load1Vaddr + BitVec.ofNat 64 i)) = some (false, true) := by
      intro i hi
      apply pageCheck_sound textCheck <;>
        simp only [pointer, BitVec.toNat_add, BitVec.toNat_ofNat, bias, Facts.load1Vaddr,
          Facts.load1Filesz, Facts.load1Memsz] at * <;> omega
    have img := codeImageOf (bt := .comparator) pages
    rw [pointer_eq (r := record) rfl]
    intro i hi
    have at_i := img i hi
    have same : pointer Facts.load1Vaddr + BitVec.ofNat 64 i = pointer (Facts.load1Vaddr + i) := by
      unfold pointer
      rw [← BitVec.ofNat_add, Nat.add_assoc]
    have byte : dataOf .comparator (pointer Facts.load1Vaddr + BitVec.ofNat 64 i) =
        (hexByteAt SignerImage.seg1 i).getD 0 := by
      rw [same]
      exact text_contents i hi
    dsimp only at at_i
    rw [byte] at at_i
    exact at_i
  got := compWord _ _ (by decide +kernel)
  slot := compWord _ _ (by decide +kernel)
  bound := by decide
  aligned := by decide

/-- Direct comparator entry with all entry facts, core match, and OS access. -/
theorem directEntry : ∃ e, CardEntryS compPC comparatorArg0 comparatorArg1 compState ∧
    XL record e kernel compState ∧
    (∃ i : Fin 20, CoreMatches (GB10.core i) compState.regs) ∧
    EntryY.AccessOK (CertiFFI.Card.Rules.Release.Export.KitMem.TagClosed (SignerFootprint record))
      kernel compState ∧
    e.pa = comparatorArg0 ∧ e.pb = comparatorArg1 ∧ e.ret = entry := by
  have hpc : compState.regs._PC = compPC := by
    change pointer Facts.lessThanBitOff = addr record Facts.lessThanBitOff
    exact (pointer_eq (r := record) rfl Facts.lessThanBitOff).symm
  obtain ⟨a0,a1,a2,a3,b0,b1,b2,b3,ent⟩ :=
    Seal.Evidence.Join.user compSys hpc rfl rfl (ret := entry) rfl
      compOutside compLowRet (by decide) (by decide) rfl compWalks compCodeBytes compPresent
  have align : (CertiFFI.Card.OS.Standard.abiView (userSide compState)).sp.toNat % 16 = 0 := by
    change frame.addr.toNat % 16 = 0; decide +kernel
  have hfoot : ∀ v, InFc (record.base + ltbOff) comparatorArg0 comparatorArg1 v →
      SignerFootprint record v :=
    footprint (pa := comparatorArg0) (pb := comparatorArg1) (by decide) (by decide)
  have hpa8 : comparatorArg0.toNat % 8 = 0 := by decide
  have hpb8 : comparatorArg1.toNat % 8 = 0 := by decide
  exact ⟨⟨⟨⟨a0⟩,⟨a1⟩,⟨a2⟩,⟨a3⟩⟩,⟨⟨b0⟩,⟨b1⟩,⟨b2⟩,⟨b3⟩⟩,comparatorArg0,comparatorArg1,entry⟩,
    compSys,
    ⟨compEnv, hfoot, hpa8, hpb8, compLink, align, ent, compSys,
      CertiFFI.Programs.Signer.Function.Card.LessThanBit.EntryTransfer.resident_of_entry ent⟩,
    ⟨witnessPe, compCore⟩,
    accessOfResetWalk (bt := .seal) compWalks,
    rfl, rfl, rfl⟩

/-- Inhabit all entry hypotheses on the same state. -/
theorem entryAccessWitness : ∃ r e k s, XL r e k s ∧
    (∃ i : Fin 20, CoreMatches (GB10.core i) s.regs) ∧
    EntryY.AccessOK (CertiFFI.Card.Rules.Release.Export.KitMem.TagClosed (SignerFootprint r)) k s := by
  obtain ⟨e, _, x, hc, ha, _, _, _⟩ := directEntry
  exact ⟨record, e, kernel, compState, x, hc, ha⟩

theorem entryWithCore : ∃ r e k s, XL r e k s ∧
    ∃ i : Fin 20, CoreMatches (GB10.core i) s.regs := by
  obtain ⟨r, e, k, s, x, core, _⟩ := entryAccessWitness
  exact ⟨r, e, k, s, x, core⟩

theorem entryWitness : ∃ r e k s, XL r e k s := by
  obtain ⟨r, e, k, s, x, _⟩ := entryWithCore
  exact ⟨r, e, k, s, x⟩

end CertiFFI.Programs.Signer.Runtime.EntryCard
end
