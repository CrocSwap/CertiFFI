/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Runtime.EntryCard.Interrupted.Caller.Regs
public import CertiFFI.Card.Entry.Interrupted
public import CertiFFI.Card.Entry.CallSafety.Static

/-! The start state of the example: the signer witness machine with a caller, `pick`, and the function
it calls, `scale`, in free executable memory, and with the kernel's return instruction. It meets every
entry condition of an interrupted run. -/

open IsaWitness.Release.Export.S3Rebuild (NextWordFacts)
open IsaWitness.Release.Export.SvebM1b (fetchScopeAt)
@[expose] public noncomputable section
open CertiFFI.Card.Interrupt.Entry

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
open CertiFFI.Programs.Signer.Runtime.Seal.ProgramWitness
open CertiFFI.Programs.Signer.Runtime.SealWitness.Path
namespace CertiFFI.Programs.Signer.Runtime.EntryCard.Interrupted.Caller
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

open CertiFFI.Programs.Signer.Runtime.Seal
open CertiFFI.Programs.Signer.Runtime.EntryCard
open CertiFFI.Card.Walk CertiFFI.Card.Interrupt
open OSWitness.Standard OSWitness.Linux
open IsaWitness.Std (State)
open IsaWitness.Chip
open IsaWitness.Forms.Impl.Forms
open CertiFFI.Card.Rules.Release.Export.KitMem (TagClosed)

open CertiFFI.Programs.Signer.Runtime.Seal.ProgramWitness
open CertiFFI.Programs.Signer.Runtime.Seal.ArchWitness
open CertiFFI.Programs.Signer.Runtime.EntryCard.Callees
open IsaWitness.Cycle.Proof.User.Translation (ReadDescDisjoint)

open CertiFFI.Programs.Signer.Runtime.Seal.Evidence.Join (kernel record)
open CertiFFI.Programs.Signer.Runtime (SignerFootprint)
open IsaWitness.Std.Regime IsaWitness.Release.Export.Assumptions

open PageOne (Same patch patch_other patch_present edit_with_mem edit_with_regs initial_with)

/-! ## The program: 11 words of `pick`, one free word, 3 words of `scale` -/
def wordsC : List (BitVec 32) := [0xa9be7bfd, 0x910003fd, 0xf9000bf3, 0xaa0103f3, 0xb4000060, 0x94000007, 0x8b000273, 0xaa1303e0, 0xf9400bf3, 0xa8c27bfd, 0xd65f03c0, 0, 0x8b000400, 0x91001400, 0xd65f03c0]
def codeB (i : Nat) : BitVec 8 := (wordsC.getD (i / 4) 0).extractLsb' (8 * (i % 4)) 8
def base : Nat := 0x4007db300
def putCode (m : ArchWitness.Memory) : ArchWitness.Memory :=
  (List.range 60).foldl (fun m i => m.insert (base + i) (codeB i)) m

theorem put_get (m : ArchWitness.Memory) (p : Nat) :
    (putCode m).get? p = if base ≤ p ∧ p < base + 60 then some (codeB (p - base)) else m.get? p := by
  unfold putCode
  generalize 60 = n
  induction n with
  | zero => rw [ite_eq_right (by omega)]; rfl
  | succ n ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
      Std.ExtHashMap.get?_eq_getElem?, Std.ExtHashMap.getElem?_insert,
      ← Std.ExtHashMap.get?_eq_getElem?, ih]
    by_cases h : base + n = p
    · subst h
      rw [ite_eq_left (by simp), ite_eq_left (by omega), Nat.add_sub_cancel_left]
    · rw [ite_eq_right (by simpa using h)]
      by_cases q : base ≤ p ∧ p < base + n
      · rw [ite_eq_left q, ite_eq_left (by omega)]
      · rw [ite_eq_right q, ite_eq_right (by omega)]
theorem put_other (m : ArchWitness.Memory) (p : Nat) (h : p < base ∨ base + 60 ≤ p) :
    (putCode m).get? p = m.get? p := by rw [put_get, ite_eq_right (by omega)]
theorem put_present (m : ArchWitness.Memory) (p : Nat) (h : (m.get? p).isSome) :
    ((putCode m).get? p).isSome := by
  rw [put_get]; split
  · rfl
  · exact h

/-- The memory of the example. -/
def memC : ArchWitness.Memory := putCode (patch memory)
def state3 : State := { state with mem := putCode (patch state.mem) }
/-- The start state: `pick` is about to run with 7 and 100. -/
def sC : State := edit state3 pcC (Vector.ofFn callX)
theorem sC_mk : sC = mk memC := by
  have projection : ∀ m, (initial .seal m).mem = m := fun _ => rfl
  have pm : (stateOf .seal).mem = memoryOf .seal := projection _
  have st : state3 = initial .seal memC := by
    unfold state3
    rw [pm]
    exact initial_with (memoryOf .seal) (putCode (patch (memoryOf .seal)))
  unfold sC mk
  rw [st]
theorem sC_mem : sC.mem = putCode (patch s0.mem) := by
  rw [s0_mem]; unfold sC state3
  exact edit_with_mem state (putCode (patch state.mem)) pcC (Vector.ofFn callX)
theorem sC_regs : sC.regs = s0.regs := by
  unfold sC state3 s0
  exact edit_with_regs state (putCode (patch state.mem)) pcC (Vector.ofFn callX)

/-! ## Before the memory was changed -/
theorem hop0 : Step.Hop state s0 := ⟨takenInv_edit _ _ _, cfgEq⟩
theorem sep0 : ReadDescDisjoint (seeReset s0) := by
  rw [s0_reset]; exact hop0.rdd readDescDisjoint
theorem small0 : Small s0 := by
  intro c hc
  rw [s0_reset, cfgEq] at hc
  obtain ⟨d,hd,low,_⟩ := lowConfig (bt := .seal) (v := s0.regs._PC) (by rw [s0_pc]; decide +kernel)
  have e : cfgAt state s0.regs._PC = some d := hd
  rw [e] at hc
  cases hc
  exact low.oa.2
theorem next0 : Register.BTypeNext.get s0.regs = 0#2 := rfl
theorem s0_views {v : VA} {p : Nat} (tr : EntryY.translated s0 v p) : el0ReadPA? s0 v = some p := by
  have acc : EntryY.AccessOK
    (fun _ => True) CertiFFI.Programs.Signer.Runtime.Seal.Evidence.Join.kernel s0 := by
    have w : CertiFFI.Card.Walk.Walks (seeReset (stateOf .seal)) (seeReset s0) := by
      rw [resetState, s0_reset]; exact .snoc (.refl _) hop0
    exact accessOfResetWalk (bt := .seal) w
  obtain ⟨_, _, m, mm, rfl, _⟩ := acc.ram v p trivial tr
  have pas (x : BitVec 64) : el0ReadPA? s0 x = el0ReadPA? state x := by
    simp only [el0ReadPA?, cfgEq, memEq]
  have same : userMap s0 v = userMap state v := by
    simp only [userMap, readTranslation, fetchTranslation, UserTranslation.readTranslation,
      UserTranslation.fetchTranslation, el0ReadPA?, el0FetchPA?, el0Write?, cfgEq, memEq]
  rw [same] at mm
  obtain ⟨pa, _, pc, _⟩ := mapping (bt := .seal) mm
  rw [pas, pa]
  exact (views (bt := .seal) (present mm).1 pc).1

theorem s0_quiet (a : Access) (v : VA) (c : Cfg) (p : Nat) (u : Option LeafUpdate)
    (hc : cfgAt s0 v = some c)
    (o : okResult (translate c (memOf s0) a v) = some (p,u)) : u = none := by
  rw [cfgEq] at hc
  rw [memEq] at o
  have here : Present v := by
    apply Classical.byContradiction
    intro no
    have bad := fault (bt := .seal) hc no a
    unfold okResult at o
    unfold okAttrs UserTranslation.okAttrs at bad
    split at o
    · rename_i e; rw [e] at bad; cases bad
    · cases o
  obtain ⟨d, hd, low, tb⟩ := lowConfig (bt := .seal) here.1
  have e := Option.some.inj (hc.symm.trans hd)
  subst e
  obtain ⟨⟨w,x⟩, pc⟩ := Option.isSome_iff_exists.mp here.2
  rw [result (bt := .seal) low tb here.1 pc a] at o
  split at o
  · exact (congrArg Prod.snd (Option.some.inj o)).symm
  · cases o

theorem same : Same s0 sC := by
  refine ⟨sC_regs, ?_,
    fun p h => by
      rw [sC_mem]
      exact put_present _ p (patch_present _ p h), fun v c p u => s0_quiet _ v c p u, fun v p => s0_views⟩
  intro v c a hc
  apply IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.PropsWalk.Facts.readSetLocal
    (hMF := inferInstance)
  intro d read i hi
  rw [memEq] at read
  have bound := reads (bt := .seal) ((cfgEq _).symm.trans hc) a d read
  have byte : sC.mem.get? (d + i) = s0.mem.get? (d + i) := by
    rw [sC_mem, put_other _ _ (.inr (by unfold root at bound; unfold base; omega))]
    exact patch_other _ _ (.inr (by unfold root at bound; omega))
  simp only [Std.ExtHashMap.get?_eq_getElem?] at byte
  simp only [memOf, Std.ExtHashMap.getD_eq_getD_getElem?, byte]

theorem sC_reset : seeReset sC = sC := by rw [sC_mk]; exact reset _
theorem s0_pre : IsaWitness.Std.LdstKit.BigEnd.bigEndPre s0.regs := by
  have now := entryRun memory
  exact ⟨now.el0,now.aarch64,s0_chip.noAArch32Above,s0_chip.aa64el0⟩
theorem sC_data : DataMemoryBacked sC := same.data s0_pre s0_data
theorem sC_chip : IsaWitness.Release.Export.Assumptions.ChipPremises sC := by
  have h := (chip (memC)).chip
  rw [reset] at h
  rw [sC_mk]; exact h
theorem sC_os : OsMaintainedPremises sC := by
  have b := sC_data
  rw [sC_mk] at b ⊢
  exact maintained _ b
theorem sC_run : IsaWitness.Release.Export.S3RebuildStart.EntryRun sC := by rw [sC_mk]; exact entryRun _
theorem s0_dit : featureAt s0.regs .FEAT_DIT = true := by decide +kernel
theorem s0_ssbs : featureAt s0.regs .FEAT_SSBS = true := by decide +kernel
theorem s0_bti : featureAt s0.regs .FEAT_BTI = true := by decide +kernel
theorem sC_controls : MemModel.Bridge.EL0.EL0 sC ∧ MachineProfile sC sC := by
  have e : resetSeeV42 sC = sC := sC_reset
  have hc : CertiFFI.Card.Interrupt.Entry.HostCfg (seeReset sC) := by
    rw [sC_mk]; exact host _
  rw [sC_reset] at hc
  exact MachineProfile.ofEntry (s := sC) (e.symm ▸ sC_chip) (e.symm ▸ sC_os) (e.symm ▸ sC_run)
    (e.symm ▸ hc.1) (e.symm ▸ hc.2.1) (e.symm ▸ hc.2.2) (by rw [sC_regs]; exact s0_dit)
    (by rw [sC_regs]; exact s0_ssbs) (by rw [sC_regs]; exact s0_bti)
    (by rw [e, sC_regs]; exact next0)
theorem sC_access {F : VA → Prop} : EntryY.AccessOK F kernel sC := by
  have w : CertiFFI.Card.Walk.Walks (seeReset (stateOf .seal)) (seeReset s0) := by
    rw [resetState, s0_reset]; exact .snoc (.refl _) hop0
  exact same.access (accessOfResetWalk (bt := .seal) w)
theorem sC_small : Small sC := by
  intro c hc
  rw [sC_reset, same.cfg, sC_regs] at hc
  exact small0 c (by rw [s0_reset]; exact hc)
theorem sC_sep : ReadDescDisjoint (seeReset sC) := by
  have h := sep0
  rw [s0_reset] at h
  rw [sC_reset]; exact same.sep h

theorem codePA : ∀ i < 60,
    el0ReadPA? s0 (pcC + BitVec.ofNat 64 i) = some (base + i) ∧
    (el0FetchPA? s0 (pcC + BitVec.ofNat 64 i)).isSome ∧ isMMIO (base + i) = false := by
  intro i hi
  have num : (List.range 60).all (fun i => decide (untag (pcC + BitVec.ofNat 64 i) < 2^31) &&
      (pageClass (vpn (pcC + BitVec.ofNat 64 i) * 4096) == some (false,true)) &&
      decide (physAt (pcC + BitVec.ofNat 64 i) = base + i) && !isMMIO (base + i)) = true := by
    decide +kernel
  have n := List.all_eq_true.mp num i (List.mem_range.mpr hi)
  simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', beq_iff_eq] at n
  obtain ⟨⟨⟨low, pg⟩, eq⟩, io⟩ := n
  obtain ⟨r, _, f, _⟩ := views (bt := .seal) low pg
  refine ⟨?_, ?_, io⟩
  · rw [← eq, ← r]; simp only [el0ReadPA?, cfgEq, memEq]
  · have e : el0FetchPA? s0 (pcC + BitVec.ofNat 64 i) = el0FetchPA? state (pcC + BitVec.ofNat 64 i) := by
      simp only [el0FetchPA?, cfgEq, memEq]
    rw [e, f]; rfl
theorem back0 (v : VA) : IsaWitness.Release.Export.CodeFetchView.FetchBacked s0 v := by
  have b := fetchBacked (bt := .seal) v
  rw [resetState] at b
  intro c hc a ha i hi
  rw [cfgEq] at hc
  rw [memEq] at ha
  have h := b c hc a ha i hi
  exact ⟨by rw [s0_mem]; exact h.1, h.2⟩
theorem sC_image : Step.CodeImg (seeReset sC) pcC 60 codeB := by
  rw [sC_reset]
  intro i hi
  obtain ⟨pa, f, io⟩ := codePA i hi
  refine ⟨?_, by rw [same.fetchPA]; exact f, same.fetchBacked (back0 _)⟩
  rw [(same.byte pa io).1, sC_mem, put_get, ite_eq_left (by omega), Nat.add_sub_cancel_left]

/-- Every word of the two functions can be fetched where the listing says. -/
theorem word_static : ∀ i < 15, i ≠ 11 → LineCert.WordStatic (wordsC.getD i 0) := by
  have c : ∀ i : Fin 15, i.val ≠ 11 →
      CertiFFI.Card.Entry.CallSafety.Static.staticCheck (wordsC.getD i.val 0) = true := by decide +kernel
  exact fun i hi ne => CertiFFI.Card.Entry.CallSafety.Static.static_of_check (c ⟨i,hi⟩ ne)
theorem word_bytes : ∀ i : Fin 15, codeWord (codeB (4 * i.val)) (codeB (4 * i.val+1)) (codeB (4 * i.val+2))
    (codeB (4 * i.val+3)) = wordsC.getD i.val 0 := by decide +kernel
theorem word_aligned : ∀ i : Fin 15, (pcC + BitVec.ofNat 64 (4 * i.val)).toNat % 4 = 0 := by decide +kernel
theorem fetchAt (i : Nat) (hi : i < 15) (ne : i ≠ 11) :
    CertiFFI.Card.Walk.FetchAt sC (pcC + BitVec.ofNat 64 (4 * i)) (wordsC.getD i 0) := by
  refine ⟨word_aligned ⟨i,hi⟩, word_static i hi ne, fun j => codeB (4 * i+j), fun j hj => ?_,
    word_bytes ⟨i,hi⟩⟩
  have h := sC_image (4 * i+j) (by omega)
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact h

theorem sC_pc : sC.regs._PC = pcC := by rw [sC_regs]; exact s0_pc

theorem sC_scope : ∃ (c : Translate.Cfg) (acc : AccessDescriptor), ifetchAcc sC = some acc ∧
    Translate.InScope sC sC.regs._PC acc c ∧ c.oaBits < 56 := by
  have early := sC_controls.2.early
  have e : resetSeeV42 sC = sC := sC_reset
  rw [e] at early
  have ce : CycleExecReady sC :=
    ⟨⟨sC_os.debugOff, ⟨sC_run.el0, sC_run.aarch64, sC_chip.noAArch32Above, sC_chip.securityEncoding,
      sC_chip.aa64el0, sC_chip.census.pmuCounters⟩, sC_os.cycleReady, early.noReset⟩, early.ns⟩
  obtain ⟨c, hc⟩ := Option.isSome_iff_exists.mp (sC_data.cfg sC.regs._PC)
  have back := (sC_image 0 (by decide)).2.2
  rw [sC_reset] at back
  have z : pcC + BitVec.ofNat 64 0 = pcC := by simp
  rw [z, ← sC_pc] at back
  obtain ⟨acc, ha, sc⟩ := fetchScopeAt ce hc (back c hc)
  exact ⟨c, acc, ha, sc, sC_small c (by rw [sC_reset]; exact hc)⟩

theorem sC_ready : IsaWitness.Release.Export.Walk.Ready sC pcC (wordsC.getD 0 0) := by
  have st := word_static 0 (by decide) (by decide)
  have wb := word_bytes ⟨0, by decide⟩
  change codeWord (codeB 0) (codeB 1) (codeB 2) (codeB 3) = wordsC.getD 0 0 at wb
  have code : CodeAtPC sC sC.regs._PC (codeB 0) (codeB 1) (codeB 2) (codeB 3) := by
    have h := sC_image.codeAt (k := 0) (by decide)
    rw [sC_reset] at h
    simp only [BitVec.add_zero] at h
    rw [sC_pc]; exact h
  rw [← wb] at st ⊢
  obtain ⟨cls, l, i, e, k, retry, _, _⟩ := st
  have nextWord : NextWordFacts fullInventory sC (codeB 0) (codeB 1) (codeB 2) (codeB 3) :=
    ⟨sC_scope, by rw [sC_pc]; decide +kernel, code, cls, l, i, e, k, retry⟩
  have quiet : QuietPend sC.regs := by
    rw [sC_regs]
    have h : QuietPend s0.regs := by unfold QuietPend; decide +kernel
    exact h
  have scope : CfgScope sC := by
    have h : CfgScope s0 := by unfold CfgScope; decide +kernel
    unfold CfgScope at h ⊢
    rw [sC_regs]; exact h
  have next : Register.BTypeNext.get (seeReset sC).regs = 0#2 := by
    rw [sC_reset, sC_regs]; exact next0
  refine ⟨sC_pc, sC_run.el0, quiet, next,
    by decide +kernel, ⟨codeB 0, codeB 1, codeB 2, codeB 3,rfl,?_⟩,
    fun i hi => (sC_image i (by omega)).2.2,?_⟩
  · rw [sC_reset, ← sC_pc]; exact code
  · exact start_of_entry (s := sC) (by rw [sC_reset]; exact sC_chip)
      (by rw [sC_reset]; exact sC_os) (by rw [sC_reset]; exact sC_run)
      (by rw [sC_reset]; exact scope)
      (by rw [sC_reset, sC_mk]; exact emulator _) (by rw [sC_reset, sC_mk]; exact user _)
      (by rw [sC_reset]; exact nextWord)
      (fun h => by
        rw [sC_reset, sC_regs] at h
        have no : featureAt s0.regs .FEAT_LS64 = false := by decide +kernel
        rw [no] at h; cases h) (fun _ _ h => h)
theorem sC_bt : sC.regs.PSTATE.BTYPE = 0#2 := by
  rw [sC_regs]; have h : s0.regs.PSTATE.BTYPE = 0#2 := by decide +kernel
  exact h
theorem startCore : CoreMatches
    (GB10.core IsaWitness.ModelIface.Step.Leak.L3A.Mapped.witnessPe) sC.regs := by
  have f : ∀ m, (mk m).regs = (mk ∅).regs := fun _ => rfl
  rw [sC_mk, f]; exact core.1

/-- What the caller and the system provide holds at the start state, for every declared memory. -/
theorem entryHolds (P : VA → Prop) : CertiFFI.Card.Entry.Interrupted.Entry P kernel sC where
  core := ⟨_, startCore⟩
  chip := by rw [sC_reset]; exact sC_chip
  os := by rw [sC_reset]; exact sC_os
  «run» := by rw [sC_reset]; exact sC_run
  host := by rw [sC_mk]; exact host _
  access := sC_access
end CertiFFI.Programs.Signer.Runtime.EntryCard.Interrupted.Caller
