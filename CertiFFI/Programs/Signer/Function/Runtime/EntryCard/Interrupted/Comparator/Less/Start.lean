/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Runtime.EntryCard.Interrupted.Comparator.Inputs
/-! The comparator's entry over a memory with nonzero numbers: a = 5 and b = 3 * 2^64 + 7. -/

open IsaWitness.Release.Export.SvebM1b (fetchScopeAt)
@[expose] public noncomputable section

open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.UserView
open IsaWitness.ModelIface.Model IsaWitness.Std.Release IsaWitness.Std.Translate
open CertiFFI.Card.Rules.Release.Export
open CertiFFI.Card.Rules.Release.Export.SvebM1b
open CertiFFI.Card.Rules.Release.Export.CycleKeepsUserSplitPT
open CertiFFI.Card.Rules.Release.Export.CycleKeepsUserSplitPL
open CertiFFI.Card.Rules.Release.Export.S3RebuildCfg
open CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary
open Sail ArmFull ArmFull.Functions
open IsaWitness.Forms.Impl
open IsaWitness.Release.Export.FormInventory (fullInventory)
open OSWitness.Machine
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 300000
open CertiFFI.Programs.Signer.Runtime.Seal.ProgramWitness CertiFFI.Programs.Signer.Runtime.SealWitness.Path
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.missingSysValid IsaWitness.Release.Export.SveV1Closed.step_StepFacts
attribute [local instance] IsaWitness.Release.Export.FormInventory.formsOpen
namespace CertiFFI.Programs.Signer.Runtime.EntryCard.Interrupted.Comparator.Less.Start
local notation "I₀" => (IsaWitness.Forms.Export.instance (Q := @CensusEncQV2)
  (V := IsaWitness.Release.Export.FormInventory.quiet))

attribute [local instance] IsaWitness.Release.Export.SveV1Closed.s3V2Top_Facts
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.modelFacts_ForArch
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.modelFacts_Kit_Memory_Security
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Translate
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Translate_PropsWalk
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Fetch_FetchWord
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.step_S3ExecSet
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.step_S3ExecChain
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.step_S3MemHelpers
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_S3Fetch
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.modelFacts_Add_PairReads
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Translate_L2_TopAddr
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Translate_L2_TopFull
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Translate_L2_TopFrame
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Translate_WpDet
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Translate_L2_Loop
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Translate_L2_Pre
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Translate_L2_AFDB
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Translate_L2_Igp
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Translate_L2_S1Top
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Translate_L2_Tail
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Fetch_FetchTransport
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Fetch_FetchControl
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.s3V2Top_Leaves
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Exception_RestoreAlg
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Exception_RestoreCompose
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Exception_RestoreComposeMono
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.modelFacts_Model_EndOfDecode
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Debug_Off_Pmu
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.step_UserEndFrame
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.modelFacts_Model_LocFrame_Restore
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.step_S3Undef
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_S3ProfileOff
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_S3Interrupt
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.step_S3SyncEnd
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Open_Translate_IgpCongr
open IsaWitness.Release.Export.CodeFetchView (codeWord)
open IsaWitness.ModelIface.Arch.Export.QuietPoll (QuietPend)
open S3Rebuild IsaWitness.Release.Export.S3RebuildCfg.CfgCarry

local instance : IsaWitness.Cycle.Proof.S3V2Top.Facts fullInventory :=
  IsaWitness.Release.s3V2Facts_of_remaining IsaWitness.Release.Export.FormInventory.fullInstance rfl
open Forms.LogicalShift S3RebuildStart CycleKeepsUserOk
open IsaWitness.Release.Export.CodeFetchView (CodeAtPC)

open CertiFFI.Programs.Signer.Runtime.EntryCard.Interrupted.Comparator.Start (compMemEq regsP memP quiet0 views0)
open CertiFFI.Card.Interrupt.Entry
open CertiFFI.Programs.Signer.Runtime.EntryCard.Interrupted CertiFFI.Programs.Signer.Runtime.EntryCard
open CertiFFI.Programs.Signer.Runtime (LaunchRecord SignerFootprint)
open CertiFFI.Programs.Signer.Runtime.Seal CertiFFI.Programs.Signer.Runtime.Seal.ArchWitness
open CertiFFI.Programs.Signer.Runtime.Seal.Evidence CertiFFI.Programs.Signer.Runtime.Seal.Evidence.Join
open CertiFFI.Programs.Signer.Function.Card.LessThanBit (CardEntryU CardEntryS)
open CertiFFI.Card.Interrupt CertiFFI.Card.Walk
open OSWitness.Standard OSWitness.Linux OSWitness.Contract
open IsaWitness.Chip
open IsaWitness.Std (State)
set_option maxRecDepth 40000
set_option maxHeartbeats 2500000

/-- Three bytes of the two numbers: the lowest byte of `a`, and the lowest bytes of the two words of `b`
that the comparator's first instruction loads. -/
def put (m : ArchWitness.Memory) : ArchWitness.Memory :=
  ((m.insert 0x420010108 5#8).insert 0x420010208 7#8).insert 0x420010210 3#8
/-- The byte at the physical address `p`, if it is one of the three. -/
def putAt (p : Nat) : Option (BitVec 8) :=
  if p = 0x420010108 then some 5#8 else if p = 0x420010208 then some 7#8
  else if p = 0x420010210 then some 3#8 else none
theorem put_get (m : ArchWitness.Memory) (p : Nat) : (put m).get? p = (putAt p <|> m.get? p) := by
  unfold put putAt
  simp only [Std.ExtHashMap.get?_eq_getElem?, Std.ExtHashMap.getElem?_insert, beq_iff_eq]
  by_cases h1 : p = 0x420010108
  · subst h1; simp
  by_cases h2 : p = 0x420010208
  · subst h2; simp
  by_cases h3 : p = 0x420010210
  · subst h3; simp
  simp [h1, h2, h3, Ne.symm h1, Ne.symm h2, Ne.symm h3]
theorem put_present (m : ArchWitness.Memory) (p : Nat) (h : (m.get? p).isSome) :
    ((put m).get? p).isSome := by
  rw [put_get]
  cases putAt p
  · exact h
  · rfl
theorem put_high (m : ArchWitness.Memory) (p : Nat) (h : 0x500000000 ≤ p) :
    (put m).get? p = m.get? p := by
  have z : putAt p = none := by
    unfold putAt
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
  rw [put_get, z]; rfl
/-- The comparator's memory with the return instruction of the kernel and the two numbers. -/
def memL : ArchWitness.Memory := put (patch (memoryOf .comparator))
/-- The start state: the comparator's entry over that memory. -/
def sL : State := initial .comparator memL

theorem sL_mem : sL.mem = put (patch compState.mem) := by rw [compMemEq]; exact memP _ _
theorem sL_regs : sL.regs = compState.regs := regsP _ _
theorem sL_reset : seeReset sL = sL := reset _

theorem same : Same compState sL := by
  refine ⟨sL_regs, ?_, fun p h => by rw [sL_mem]; exact put_present _ p (patch_present _ p h),
    fun v c p u => quiet0 v c p u _, fun v p => views0⟩
  intro v c a hc
  apply IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.PropsWalk.Facts.readSetLocal
    (hMF := inferInstance)
  intro d read i hi
  have bound := reads (bt := .comparator) hc a d read
  have byte : sL.mem.get? (d + i) = compState.mem.get? (d + i) := by
    rw [sL_mem, put_high _ _ (by unfold root at bound; omega)]
    exact patch_other _ _ (.inr (by unfold root at bound; omega))
  simp only [Std.ExtHashMap.get?_eq_getElem?] at byte
  simp only [memOf, Std.ExtHashMap.getD_eq_getD_getElem?, byte]

/-- A mapped address whose byte is none of the return instruction. -/
def far (v : VA) : Bool :=
  decide (untag v < 2^31) && (pageClass (vpn v * 4096)).isSome &&
    (decide (physAt v < 0x400510800) || decide (0x400510804 ≤ physAt v)) && !isMMIO (physAt v)

theorem bytes {v : VA} (h : far v = true) : userMem sL v = (putAt (physAt v) <|> userMem compState v) := by
  unfold far at h
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at h
  obtain ⟨⟨⟨low, pg⟩, off⟩, io⟩ := h
  obtain ⟨⟨w,x⟩, pc⟩ := Option.isSome_iff_exists.mp pg
  obtain ⟨new, was⟩ := same.byte (views (bt := .comparator) low pc).1 io
  change el0ReadByte? sL v = (putAt (physAt v) <|> el0ReadByte? compState v)
  rw [new, was, sL_mem, put_get, patch_other _ _ off]
theorem kept {v : VA} (h : far v = true) (n : putAt (physAt v) = none) :
    userMem sL v = userMem compState v := by
  rw [bytes h, n]; rfl

theorem data : DataMemoryBacked sL := by
  have c := (chip (bt := .comparator) (memoryOf .comparator)).chip
  rw [reset] at c
  have r := entryRun (bt := .comparator) (memoryOf .comparator)
  exact same.data ⟨r.el0,r.aarch64,c.noAArch32Above,c.aa64el0⟩ dataBacked

theorem chipC : IsaWitness.Release.Export.Assumptions.ChipPremises (seeReset sL) := (chip memL).chip
theorem osC : OsMaintainedPremises (seeReset sL) := by rw [sL_reset]; exact maintained memL data
theorem runC : IsaWitness.Release.Export.S3RebuildStart.EntryRun (seeReset sL) := by rw [sL_reset]; exact entryRun memL

theorem controls : MemModel.Bridge.EL0.EL0 sL ∧ MachineProfile sL sL := by
  have h : CertiFFI.Card.Interrupt.Entry.HostCfg (seeReset sL) := host memL
  have f := (chip (bt := .comparator) memL).feat
  have bti : featureAt (initial .comparator ∅).regs .FEAT_BTI = true := by decide +kernel
  exact MachineProfile.ofEntry (s := sL) chipC osC runC h.1 h.2.1 h.2.2 f.1 f.2
    (by rw [show sL.regs = (initial .comparator ∅).regs from regsP _ _]; exact bti)
    (by change Register.BTypeNext.get (seeReset sL).regs = 0#2; rw [sL_reset]; rfl)

theorem scope : ∃ (c : Translate.Cfg) (acc : AccessDescriptor),
    ifetchAcc (seeReset sL) = some acc ∧
    Translate.InScope (seeReset sL) (seeReset sL).regs._PC acc c ∧ c.oaBits < 56 := by
  have early := controls.2.early
  have e : resetSeeV42 sL = sL := sL_reset
  rw [e] at early
  have h := chipC
  have o := osC
  have r := runC
  rw [sL_reset] at h o r ⊢
  have ce : CycleExecReady sL :=
    ⟨⟨o.debugOff, ⟨r.el0, r.aarch64, h.noAArch32Above, h.securityEncoding,
      h.aa64el0, h.census.pmuCounters⟩, o.cycleReady, early.noReset⟩, early.ns⟩
  obtain ⟨c, hc⟩ := Option.isSome_iff_exists.mp (data.cfg sL.regs._PC)
  have old := fetchBacked (bt := .comparator) sL.regs._PC
  rw [resetState] at old
  obtain ⟨acc, ha, sc⟩ := fetchScopeAt ce hc (same.fetchBacked old c hc)
  refine ⟨c, acc, ha, sc, ?_⟩
  have sm := small (bt := .comparator)
  apply sm c
  rw [resetState, ← sL_regs, ← same.cfg]
  exact hc

theorem leaf {v : VA} (h : mapped v) :
    IsaWitness.Release.Export.ReadReadyView.NormalLeaf (seeReset sL) v := by
  have old := normalMapped (bt := .comparator) h
  rw [resetState] at old
  rw [sL_reset]
  intro c hc l a d t eq
  rw [same.cfg] at hc
  rw [same.tr v c _ hc] at eq
  exact old c hc l a d t eq

theorem sys : CardEntryS compPC comparatorArg0 comparatorArg1 sL := by
  have leavesA : ∀ i : Fin 32,
      (pageClass (page (comparatorArg0 + 8 + BitVec.ofNat 64 i.val))).isSome = true := by decide +kernel
  have leavesB : ∀ i : Fin 32,
      (pageClass (page (comparatorArg1 + 8 + BitVec.ofNat 64 i.val))).isSome = true := by decide +kernel
  have conf := chip (bt := .comparator) memL
  refine ⟨?_, fun i hi _ => leaf (leavesA ⟨i,hi⟩), fun i hi _ => leaf (leavesB ⟨i,hi⟩), ?_,
    host memL, chipC, osC, runC, ?_, ?_, ?_, scope, ?_, conf.feat, conf.featOff, ?_, ?_⟩
  · rw [sL_reset]; exact same.sep readDescDisjoint
  · intro j _
    have old := fetchBacked (bt := .comparator) (compPC + BitVec.ofNat 64 (4*j))
    rw [resetState] at old
    rw [sL_reset]
    exact same.fetchBacked old
  · have h : IsaWitness.Std.Cycle.Proof.CfgScope (initial .comparator ∅) := by
      unfold IsaWitness.Std.Cycle.Proof.CfgScope; decide +kernel
    rw [sL_reset]
    unfold IsaWitness.Std.Cycle.Proof.CfgScope at h ⊢
    rw [show sL.regs = (initial .comparator ∅).regs from regsP _ _]
    exact h
  · rw [sL_reset]; exact emulator memL
  · rw [sL_reset]; exact ArchWitness.user memL
  · rw [sL_reset]; rfl
  · have h : Register.__tlb_enabled.get (initial .comparator ∅).regs = false := by decide +kernel
    exact h
  · exact fun h => __InstrEnc.noConfusion h

theorem side : userSide sL = { userSide compState with mem := userMem sL } := by
  have m : userMap sL = userMap compState := funext same.map
  have r : OSWitness.Machine.userRegs sL = OSWitness.Machine.userRegs compState := by
    unfold OSWitness.Machine.userRegs IsaWitness.Std.UserView.projRegs; rw [sL_regs]
  unfold userSide
  rw [m, r]

/-- The user part of the entry with other numbers: the code bytes stay, the numbers are read anew. -/
theorem entryWith {a0 a1 a2 a3 b0 b1 b2 b3 base pa pb ret lb : BitVec 64} {xs ys : List (BitVec 64)}
    {img : IsaWitness.Std.UserView.Abi.Image} {u : UserSide} {m : VA → Option (BitVec 8)}
    (h : CardEntryU a0 a1 a2 a3 b0 b1 b2 b3 base pa pb ret lb img u)
    (code : ∀ k < 140, m (IsaWitness.Std.UserView.Abi.addr base k) = u.mem (IsaWitness.Std.UserView.Abi.addr base k))
    (la : ∀ i < 4, IsaWitness.Std.UserView.Abi.read64
      (CertiFFI.Card.OS.Standard.abiView { u with mem := m })
      (IsaWitness.Std.UserView.Abi.addr pa (8 + 8 * i)) = some (xs.getD i 0))
    (lb' : ∀ i < 4, IsaWitness.Std.UserView.Abi.read64
      (CertiFFI.Card.OS.Standard.abiView { u with mem := m })
      (IsaWitness.Std.UserView.Abi.addr pb (8 + 8 * i)) = some (ys.getD i 0)) :
    CardEntryU (xs.getD 0 0) (xs.getD 1 0) (xs.getD 2 0) (xs.getD 3 0) (ys.getD 0 0) (ys.getD 1 0)
      (ys.getD 2 0) (ys.getD 3 0) base pa pb ret lb img { u with mem := m } := by
  refine ⟨h.pc,h.x0,h.x1,h.x30,h.retOut,h.retLine,h.retLow,⟨h.code.1,fun k hk => ?_⟩,h.codeIs,h.start,
    fun i hi => (la i hi).trans ?_, fun i hi => (lb' i hi).trans ?_,
    h.boundA,h.boundB,h.boundBase,h.align,h.btype,h.il⟩
  · obtain ⟨b,x⟩ := h.code.2 k hk
    refine ⟨?_,x⟩
    rw [h.start] at b ⊢
    exact (code k (by rw [h.codeIs, CertiFFI.Programs.Signer.Function.Card.LessThanBit.codeBytes_length] at hk; exact hk)).trans b
  · rcases i with _ | _ | _ | _ | i <;> first | rfl | omega
  · rcases i with _ | _ | _ | _ | i <;> first | rfl | omega

theorem codeFar : ∀ k : Fin 140, far (IsaWitness.Std.UserView.Abi.addr compPC k.val) = true ∧
    putAt (physAt (IsaWitness.Std.UserView.Abi.addr compPC k.val)) = none := by decide +kernel
/-- The two numbers. -/
def numA : CertiFFI.Programs.Signer.Spec.Secp256k1.Words := ⟨5, 0, 0, 0⟩
def numB : CertiFFI.Programs.Signer.Spec.Secp256k1.Words := ⟨7, 3, 0, 0⟩
def wordsA : List (BitVec 64) := [numA.w0.toBitVec, numA.w1.toBitVec, numA.w2.toBitVec, numA.w3.toBitVec]
def wordsB : List (BitVec 64) := [numB.w0.toBitVec, numB.w1.toBitVec, numB.w2.toBitVec, numB.w3.toBitVec]
def holds (p : VA) (ws : List (BitVec 64)) (i : Fin 4) (j : Fin 8) : Bool :=
  let v := IsaWitness.Std.UserView.Abi.addr (IsaWitness.Std.UserView.Abi.addr p (8 + 8 * i.val)) j.val
  far v && (pageClass (page v)).isSome &&
    ((putAt (physAt v)).getD (virtualByte v) == (ws.getD i.val 0).extractLsb' (8 * j.val) 8)
theorem holdsA : ∀ i j, holds comparatorArg0 wordsA i j = true := by decide +kernel
theorem holdsB : ∀ i j, holds comparatorArg1 wordsB i j = true := by decide +kernel
theorem wordAt {p : VA} {ws : List (BitVec 64)} (h : ∀ i j, holds p ws i j = true) (i : Nat)
    (hi : i < 4) : IsaWitness.Std.UserView.Abi.read64 (CertiFFI.Card.OS.Standard.abiView (userSide sL))
      (IsaWitness.Std.UserView.Abi.addr p (8 + 8 * i)) = some (ws.getD i 0) := by
  have r := IsaWitness.Release.Export.SvebAbiView.read64_of_bytes (ws.getD i 0) (CertiFFI.Card.OS.Standard.abiView (userSide sL)) 0
    (IsaWitness.Std.UserView.Abi.addr p (8 + 8 * i)) (fun j hj => by
      rw [Nat.zero_add]
      have k := h ⟨i, hi⟩ ⟨j, hj⟩
      unfold holds at k
      simp only [Bool.and_eq_true, beq_iff_eq] at k
      obtain ⟨⟨f, m⟩, q⟩ := k
      have z := bytes f
      rw [compMem m] at z
      refine Eq.trans z ?_
      rw [← q]
      cases putAt (physAt (IsaWitness.Std.UserView.Abi.addr
        (IsaWitness.Std.UserView.Abi.addr p (8 + 8 * i)) j)) <;> rfl)
  simpa using r

theorem zero : ∀ i < 8, userMem sL (ProcessChecks.base + 8 + BitVec.ofNat 64 i) = some 0 := by
  have z : ∀ i : Fin 8, let v := ProcessChecks.base + 8 + BitVec.ofNat 64 i.val;
      ((pageClass (page v)).isSome = true ∧ virtualByte v = 0) ∧ far v = true ∧ putAt (physAt v) = none := by decide +kernel
  exact fun i hi => (kept (z ⟨i,hi⟩).2.1 (z ⟨i,hi⟩).2.2).trans
    ((compMem (z ⟨i,hi⟩).1.1).trans (congrArg some (z ⟨i,hi⟩).1.2))

/-- The comparator is ready at its entry, over the memory with the return instruction. -/
theorem ready : ∃ e, e.a = numA ∧ e.b = numB ∧ XL record e kernel sL ∧ OnCore sL ∧ InitialAccess record kernel sL ∧
    e.pa = comparatorArg0 ∧ e.pb = comparatorArg1 ∧ e.ret = entry := by
  obtain ⟨e,_,x,core,access,pa,pb,ret⟩ := directEntry
  have on : OnCore sL := by unfold OnCore; rw [sL_regs]; exact core
  have ent := entryWith (m := userMem sL) (xs := wordsA) (ys := wordsB) x.entry
    (fun k hk => kept (codeFar ⟨k,hk⟩).1 (codeFar ⟨k,hk⟩).2)
    (fun i hi => by rw [← side, pa]; exact wordAt holdsA i hi)
    (fun i hi => by rw [← side, pb]; exact wordAt holdsB i hi)
  rw [← side] at ent
  have flags : readLE (userMem sL) (record.rseqArea + 16) 4 = some 0 := by
    have z : ∀ i : Fin 4, let v := ProcessChecks.base + 16 + BitVec.ofNat 64 i.val;
        ((pageClass (page v)).isSome = true ∧ virtualByte v = 0) ∧ far v = true ∧ putAt (physAt v) = none := by decide +kernel
    apply ProcessChecks.zeroRead
    exact fun i hi => (kept (z ⟨i,hi⟩).2.1 (z ⟨i,hi⟩).2.2).trans
      ((compMem (z ⟨i,hi⟩).1.1).trans (congrArg some (z ⟨i,hi⟩).1.2))
  have v := x.env
  have env : Environment record (SignerFootprint record) kernel sL :=
    ⟨by rw [sL_regs]; exact v.level, by rw [sL_regs]; exact v.pending, v.threads, v.signals, v.filter,
      v.mode, quietAt zero, v.isolated, v.registered, flags, v.tagged⟩
  refine ⟨{ e with a := numA, b := numB },rfl,rfl,⟨env,x.footprint,x.left,x.right,x.link,?_,ent,?_,
    CertiFFI.Programs.Signer.Function.Card.LessThanBit.EntryTransfer.resident_of_entry ent⟩,on,
    same.access access,pa,pb,ret⟩
  · rw [side]; exact x.stack
  · rw [pa, pb]; exact sys

end CertiFFI.Programs.Signer.Runtime.EntryCard.Interrupted.Comparator.Less.Start
