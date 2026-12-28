/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Runtime.EntryCard.Interrupted.Comparator.PatchedMemory
public import CertiFFI.Programs.Signer.Function.Runtime.EntryCard.Initial
public import CertiFFI.Programs.Signer.Function.Runtime.EntryCard.Physical
public import CertiFFI.Programs.Signer.Function.Runtime.SealWitness.Evidence.Process
public import CertiFFI.Card.Rules.Release.Export.AbiBytes
public import CertiFFI.Card.Rules.Release.Export.SvebAbiView

/-! The start state of the comparator with the return page in memory. -/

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
namespace CertiFFI.Programs.Signer.Runtime.EntryCard.Interrupted.Comparator.Start
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.missingSysValid IsaWitness.Release.Export.SveV1Closed.step_StepFacts
attribute [local instance] IsaWitness.Release.Export.FormInventory.formsOpen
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

/-- The comparator's memory with the return instruction of the kernel. -/
def memC : ArchWitness.Memory := patch (memoryOf .comparator)
/-- The start state: the comparator's entry over that memory. -/
def sC : State := initial .comparator memC

theorem memP (bt) (m : ArchWitness.Memory) : (initial bt m).mem = m := rfl
theorem compMemEq : compState.mem = memoryOf .comparator := memP _ _
theorem sC_mem : sC.mem = patch compState.mem := by rw [compMemEq]; exact memP _ _
theorem regsP (m n : ArchWitness.Memory) : (initial .comparator m).regs = (initial .comparator n).regs := rfl
theorem sC_regs : sC.regs = compState.regs := regsP _ _
theorem sC_reset : seeReset sC = sC := reset _

theorem quiet0 (v : VA) (c : Cfg) (p : Nat) (u : Option LeafUpdate) (a : Access)
    (hc : cfgAt compState v = some c)
    (o : okResult (translate c (memOf compState) a v) = some (p,u)) : u = none := by
  have here : Present v := by
    apply Classical.byContradiction
    intro no
    have bad := fault (bt := .comparator) hc no a
    unfold okResult at o
    unfold okAttrs UserTranslation.okAttrs at bad
    split at o
    · rename_i e; rw [e] at bad; cases bad
    · cases o
  obtain ⟨d, hd, low, tb⟩ := lowConfig (bt := .comparator) here.1
  have e := Option.some.inj (hc.symm.trans hd)
  subst e
  obtain ⟨⟨w,x⟩, pc⟩ := Option.isSome_iff_exists.mp here.2
  rw [result (bt := .comparator) low tb here.1 pc a] at o
  split at o
  · exact (congrArg Prod.snd (Option.some.inj o)).symm
  · cases o

theorem views0 {v : VA} {p : Nat} (tr : EntryY.translated compState v p) :
    el0ReadPA? compState v = some p := by
  have acc : EntryY.AccessOK (fun _ => True) kernel compState :=
    accessOfResetWalk (bt := .comparator) (.refl _)
  obtain ⟨_, _, m, mm, rfl, _⟩ := acc.ram v p trivial tr
  obtain ⟨pa, _, pc, _⟩ := mapping (bt := .comparator) mm
  rw [pa]
  exact (views (bt := .comparator) (present mm).1 pc).1

theorem same : Same compState sC := by
  refine ⟨sC_regs, ?_, fun p h => by rw [sC_mem]; exact patch_present _ p h,
    fun v c p u => quiet0 v c p u _, fun v p => views0⟩
  intro v c a hc
  apply IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.PropsWalk.Facts.readSetLocal
    (hMF := inferInstance)
  intro d read i hi
  have bound := reads (bt := .comparator) hc a d read
  have byte : sC.mem.get? (d + i) = compState.mem.get? (d + i) := by
    rw [sC_mem]; exact patch_other _ _ (.inr (by unfold root at bound; omega))
  simp only [Std.ExtHashMap.get?_eq_getElem?] at byte
  simp only [memOf, Std.ExtHashMap.getD_eq_getD_getElem?, byte]

/-- A mapped address whose byte is none of the four. -/
def far (v : VA) : Bool :=
  decide (untag v < 2^31) && (pageClass (vpn v * 4096)).isSome &&
    (decide (physAt v < 0x400510800) || decide (0x400510804 ≤ physAt v)) && !isMMIO (physAt v)

theorem kept {v : VA} (h : far v = true) : userMem sC v = userMem compState v := by
  unfold far at h
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at h
  obtain ⟨⟨⟨low, pg⟩, off⟩, io⟩ := h
  obtain ⟨⟨w,x⟩, pc⟩ := Option.isSome_iff_exists.mp pg
  obtain ⟨new, was⟩ := same.byte (views (bt := .comparator) low pc).1 io
  change el0ReadByte? sC v = el0ReadByte? compState v
  rw [new, was, sC_mem, patch_other _ _ off]

theorem data : DataMemoryBacked sC := by
  have c := (chip (bt := .comparator) (memoryOf .comparator)).chip
  rw [reset] at c
  have r := entryRun (bt := .comparator) (memoryOf .comparator)
  exact same.data ⟨r.el0,r.aarch64,c.noAArch32Above,c.aa64el0⟩ dataBacked

theorem chipC : IsaWitness.Release.Export.Assumptions.ChipPremises (seeReset sC) := (chip memC).chip
theorem osC : OsMaintainedPremises (seeReset sC) := by rw [sC_reset]; exact maintained memC data
theorem runC : IsaWitness.Release.Export.S3RebuildStart.EntryRun (seeReset sC) := by rw [sC_reset]; exact entryRun memC

theorem controls : MemModel.Bridge.EL0.EL0 sC ∧ MachineProfile sC sC := by
  have h : CertiFFI.Card.Interrupt.Entry.HostCfg (seeReset sC) := host memC
  have f := (chip (bt := .comparator) memC).feat
  have bti : featureAt (initial .comparator ∅).regs .FEAT_BTI = true := by decide +kernel
  exact MachineProfile.ofEntry (s := sC) chipC osC runC h.1 h.2.1 h.2.2 f.1 f.2
    (by rw [show sC.regs = (initial .comparator ∅).regs from regsP _ _]; exact bti)
    (by change Register.BTypeNext.get (seeReset sC).regs = 0#2; rw [sC_reset]; rfl)

theorem scope : ∃ (c : Translate.Cfg) (acc : AccessDescriptor),
    ifetchAcc (seeReset sC) = some acc ∧
    Translate.InScope (seeReset sC) (seeReset sC).regs._PC acc c ∧ c.oaBits < 56 := by
  have early := controls.2.early
  have e : resetSeeV42 sC = sC := sC_reset
  rw [e] at early
  have h := chipC
  have o := osC
  have r := runC
  rw [sC_reset] at h o r ⊢
  have ce : CycleExecReady sC :=
    ⟨⟨o.debugOff, ⟨r.el0, r.aarch64, h.noAArch32Above, h.securityEncoding,
      h.aa64el0, h.census.pmuCounters⟩, o.cycleReady, early.noReset⟩, early.ns⟩
  obtain ⟨c, hc⟩ := Option.isSome_iff_exists.mp (data.cfg sC.regs._PC)
  have old := fetchBacked (bt := .comparator) sC.regs._PC
  rw [resetState] at old
  obtain ⟨acc, ha, sc⟩ := fetchScopeAt ce hc (same.fetchBacked old c hc)
  refine ⟨c, acc, ha, sc, ?_⟩
  have sm := small (bt := .comparator)
  apply sm c
  rw [resetState, ← sC_regs, ← same.cfg]
  exact hc

theorem leaf {v : VA} (h : mapped v) :
    IsaWitness.Release.Export.ReadReadyView.NormalLeaf (seeReset sC) v := by
  have old := normalMapped (bt := .comparator) h
  rw [resetState] at old
  rw [sC_reset]
  intro c hc l a d t eq
  rw [same.cfg] at hc
  rw [same.tr v c _ hc] at eq
  exact old c hc l a d t eq

theorem sys : CardEntryS compPC comparatorArg0 comparatorArg1 sC := by
  have leavesA : ∀ i : Fin 32,
      (pageClass (page (comparatorArg0 + 8 + BitVec.ofNat 64 i.val))).isSome = true := by decide +kernel
  have leavesB : ∀ i : Fin 32,
      (pageClass (page (comparatorArg1 + 8 + BitVec.ofNat 64 i.val))).isSome = true := by decide +kernel
  have conf := chip (bt := .comparator) memC
  refine ⟨?_, fun i hi _ => leaf (leavesA ⟨i,hi⟩), fun i hi _ => leaf (leavesB ⟨i,hi⟩), ?_,
    host memC, chipC, osC, runC, ?_, ?_, ?_, scope, ?_, conf.feat, conf.featOff, ?_, ?_⟩
  · rw [sC_reset]; exact same.sep readDescDisjoint
  · intro j _
    have old := fetchBacked (bt := .comparator) (compPC + BitVec.ofNat 64 (4*j))
    rw [resetState] at old
    rw [sC_reset]
    exact same.fetchBacked old
  · have h : IsaWitness.Std.Cycle.Proof.CfgScope (initial .comparator ∅) := by
      unfold IsaWitness.Std.Cycle.Proof.CfgScope; decide +kernel
    rw [sC_reset]
    unfold IsaWitness.Std.Cycle.Proof.CfgScope at h ⊢
    rw [show sC.regs = (initial .comparator ∅).regs from regsP _ _]
    exact h
  · rw [sC_reset]; exact emulator memC
  · rw [sC_reset]; exact ArchWitness.user memC
  · rw [sC_reset]; rfl
  · have h : Register.__tlb_enabled.get (initial .comparator ∅).regs = false := by decide +kernel
    exact h
  · exact fun h => __InstrEnc.noConfusion h

theorem side : userSide sC = { userSide compState with mem := userMem sC } := by
  have m : userMap sC = userMap compState := funext same.map
  have r : OSWitness.Machine.userRegs sC = OSWitness.Machine.userRegs compState := by
    unfold OSWitness.Machine.userRegs IsaWitness.Std.UserView.projRegs; rw [sC_regs]
  unfold userSide
  rw [m, r]

/-- The user part of the entry looks at 204 bytes only. -/
theorem entryKeeps {a0 a1 a2 a3 b0 b1 b2 b3 base pa pb ret lb : BitVec 64}
    {img : IsaWitness.Std.UserView.Abi.Image} {u : UserSide} {m : VA → Option (BitVec 8)}
    (h : CardEntryU a0 a1 a2 a3 b0 b1 b2 b3 base pa pb ret lb img u)
    (code : ∀ k < 140, m (IsaWitness.Std.UserView.Abi.addr base k) = u.mem (IsaWitness.Std.UserView.Abi.addr base k))
    (objs : ∀ p, p = pa ∨ p = pb → ∀ i < 4, ∀ j < 8,
      m (IsaWitness.Std.UserView.Abi.addr (IsaWitness.Std.UserView.Abi.addr p (8 + 8 * i)) j) =
        u.mem (IsaWitness.Std.UserView.Abi.addr (IsaWitness.Std.UserView.Abi.addr p (8 + 8 * i)) j)) :
    CardEntryU a0 a1 a2 a3 b0 b1 b2 b3 base pa pb ret lb img { u with mem := m } := by
  have word : ∀ p, p = pa ∨ p = pb → ∀ i < 4, ∀ w,
      IsaWitness.Std.UserView.Abi.read64 (CertiFFI.Card.OS.Standard.abiView u)
        (IsaWitness.Std.UserView.Abi.addr p (8 + 8 * i)) = some w →
      IsaWitness.Std.UserView.Abi.read64 (CertiFFI.Card.OS.Standard.abiView { u with mem := m })
        (IsaWitness.Std.UserView.Abi.addr p (8 + 8 * i)) = some w := by
    intro p hp i hi w old
    have b := IsaWitness.Release.Export.AbiBytes.read64_bytes old
    have := IsaWitness.Release.Export.SvebAbiView.read64_of_bytes w (CertiFFI.Card.OS.Standard.abiView { u with mem := m }) 0
      (IsaWitness.Std.UserView.Abi.addr p (8 + 8 * i))
      (fun j hj => by rw [Nat.zero_add]; exact (objs p hp i hi j hj).trans (b j hj))
    simpa using this
  refine ⟨h.pc,h.x0,h.x1,h.x30,h.retOut,h.retLine,h.retLow,⟨h.code.1,fun k hk => ?_⟩,h.codeIs,h.start,
    fun i hi => word _ (.inl rfl) i hi _ (h.objA i hi),
    fun i hi => word _ (.inr rfl) i hi _ (h.objB i hi),
    h.boundA,h.boundB,h.boundBase,h.align,h.btype,h.il⟩
  obtain ⟨b,x⟩ := h.code.2 k hk
  refine ⟨?_,x⟩
  rw [h.start] at b ⊢
  exact (code k (by rw [h.codeIs, CertiFFI.Programs.Signer.Function.Card.LessThanBit.codeBytes_length] at hk; exact hk)).trans b

theorem codeFar : ∀ k : Fin 140, far (IsaWitness.Std.UserView.Abi.addr compPC k.val) = true := by decide +kernel
theorem objFar : ∀ i : Fin 4, ∀ j : Fin 8,
    far (IsaWitness.Std.UserView.Abi.addr (IsaWitness.Std.UserView.Abi.addr comparatorArg0 (8 + 8 * i.val)) j.val) = true ∧
    far (IsaWitness.Std.UserView.Abi.addr (IsaWitness.Std.UserView.Abi.addr comparatorArg1 (8 + 8 * i.val)) j.val) = true := by
  decide +kernel

theorem zero : ∀ i < 8, userMem sC (ProcessChecks.base + 8 + BitVec.ofNat 64 i) = some 0 := by
  have z : ∀ i : Fin 8, let v := ProcessChecks.base + 8 + BitVec.ofNat 64 i.val;
      ((pageClass (page v)).isSome = true ∧ virtualByte v = 0) ∧ far v = true := by decide +kernel
  exact fun i hi => (kept (z ⟨i,hi⟩).2).trans
    ((compMem (z ⟨i,hi⟩).1.1).trans (congrArg some (z ⟨i,hi⟩).1.2))

/-- The comparator is ready at its entry, over the memory with the return instruction. -/
theorem ready : ∃ e, XL record e kernel sC ∧ OnCore sC ∧ InitialAccess record kernel sC ∧
    e.pa = comparatorArg0 ∧ e.pb = comparatorArg1 ∧ e.ret = entry := by
  obtain ⟨e,_,x,core,access,pa,pb,ret⟩ := directEntry
  have on : OnCore sC := by unfold OnCore; rw [sC_regs]; exact core
  have ent := entryKeeps (m := userMem sC) x.entry (fun k hk => kept (codeFar ⟨k,hk⟩)) (by
    intro p hp i hi j hj
    rw [pa, pb] at hp
    rcases hp with rfl | rfl
    · exact kept (objFar ⟨i,hi⟩ ⟨j,hj⟩).1
    · exact kept (objFar ⟨i,hi⟩ ⟨j,hj⟩).2)
  rw [← side] at ent
  have flags : readLE (userMem sC) (record.rseqArea + 16) 4 = some 0 := by
    have z : ∀ i : Fin 4, let v := ProcessChecks.base + 16 + BitVec.ofNat 64 i.val;
        ((pageClass (page v)).isSome = true ∧ virtualByte v = 0) ∧ far v = true := by decide +kernel
    apply ProcessChecks.zeroRead
    exact fun i hi => (kept (z ⟨i,hi⟩).2).trans
      ((compMem (z ⟨i,hi⟩).1.1).trans (congrArg some (z ⟨i,hi⟩).1.2))
  have v := x.env
  have env : Environment record (SignerFootprint record) kernel sC :=
    ⟨by rw [sC_regs]; exact v.level, by rw [sC_regs]; exact v.pending, v.threads, v.signals, v.filter,
      v.mode, quietAt zero, v.isolated, v.registered, flags, v.tagged⟩
  refine ⟨e,⟨env,x.footprint,x.left,x.right,x.link,?_,ent,?_,
    CertiFFI.Programs.Signer.Function.Card.LessThanBit.EntryTransfer.resident_of_entry ent⟩,on,
    same.access access,pa,pb,ret⟩
  · rw [side]; exact x.stack
  · rw [pa, pb]; exact sys

end CertiFFI.Programs.Signer.Runtime.EntryCard.Interrupted.Comparator.Start
