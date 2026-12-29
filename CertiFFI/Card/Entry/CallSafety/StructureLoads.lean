/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Entry.CallSafety.StructureStores
public import CertiFFI.Card.Walk.OpStepVectorLoadPair
public import IsaWitness.Release.Export.TwoRunStructure
open IsaWitness.Release.Export.KitStoreVec (Ok15Agree VecWriteCallPost cycleExecReady_of_ok15 ok15_debugCounts ok15_rebuildLocs vecWriteCall_post)
open IsaWitness.Release.Export.S3RebuildCfg (rLocs rLocs_sub rebuildLocs)
open IsaWitness.Release.Export.SvebM1b (run_call)
open IsaWitness.Release.Export.Walk.Simd (shapeOffset shapePost shapePre)
open IsaWitness.Release.Export.CycleKeepsUser (census_of_agree keepLocs seeSet_restore)
open IsaWitness.Release.Export.CycleKeepsUserSplitPL (userPcall_at_exec)
open IsaWitness.Release.Export.KitMem (WriteNoAlias)
open IsaWitness.Release.Export.ReadReadyView.MachineScope (aa64el0 aarch64 curSS debugQuiet execEL0 noA32 noSPE s1on)
open IsaWitness.Std.Simd (KeepsControls pairPrefixRun s1Same sameSeparation writeTaken)
open IsaWitness.Release.Export.SvebM1b (canon_eq_full reachFetchHyp run_peek site_mem)
@[expose] public noncomputable section
namespace CertiFFI.Card.Walk.Simd
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.UserView
open IsaWitness.ModelIface.Model IsaWitness.Std.Release IsaWitness.Std.Translate
open IsaWitness.ModelIface.ModelFacts IsaWitness.Std.Cycle.InstrFrame
open IsaWitness.Cycle.Proof.User.Translation (ReadDescDisjoint)
open CertiFFI.Card.Rules.Release.Export CertiFFI.Card.Rules.Release.Export.SvebM1b
open CertiFFI.Card.Rules.Release.Export.CycleKeepsUser
open CertiFFI.Card.Rules.Release.Export.CycleKeepsUserSplitPL
open CertiFFI.Card.Rules.Release.Export.CycleKeepsUserSplitPT
open CertiFFI.Card.Rules.Release.Export.S3RebuildCfg
open CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary
open KitMem KitStoreVec
open IsaWitness.Release.Export.TwoRunStepParts IsaWitness.Release.Export.TwoRunStepParts.Structure
open IsaWitness.Forms.Impl IsaWitness.Forms.Impl.Forms.SimdFpPair
open IsaWitness.Forms.Impl.LdstKit (VectorPairSize VectorPairAddressing strVectorPairProg storeVectorPair vectorPairExit)
open IsaWitness.Release.Export.FormInventory (fullInventory)
open IsaWitness.Std.Cycle.Proof.S3V2Surge (takenInv_store' takenInv_update_at' takenInv_congr')
open CertiFFI.Card.Walk.Region (Env)
open Sail ArmFull ArmFull.Functions
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 3500000
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.missingSysValid IsaWitness.Release.Export.SveV1Closed.step_StepFacts
attribute [local instance] IsaWitness.Release.Export.FormInventory.formsOpen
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
attribute [local instance] IsaWitness.ModelIface.Step.StepFacts.Arch_ArchFacts_Memory_Internal_StorePair_Facts

local notation "I₀" => (IsaWitness.Forms.Export.instance (Q := @CensusEncQV2)
  (V := IsaWitness.Release.Export.FormInventory.quiet))

/-! ## One load as a `TakenInv` step -/

variable {s₀ s a u st mid : State} {x : Snap} {pc nextPC va va₂ : BitVec 64} {w nextW : BitVec 32}
  {see : Int} {E : Env} {n : Nat}

open IsaWitness.Release.Export.ReadReadyView
open IsaWitness.Std.Simd (writeEnd writeMem writeRegs)
open IsaWitness.ModelIface.ModelFacts.Model.LocFrame.Restore.Facts (agree_of_restore agree_refl)

variable {t : State}

variable {acc : AccessDescriptor}

/- Chain -/

open IsaWitness.Release.Export.SvebM1b (site_view plannedRead_view eq_of_bytes)
open IsaWitness.Std.Simd (readyElement)

structure ReadChain (s₀ s a : State) (x : Snap) (acc : AccessDescriptor) (st : State) : Prop where
  regs : TransferRegs a st x
  controls : ReadControls st
  cfg : ∀ q, cfgAt st q = cfgAt (seeReset s) q
  view : ∀ q, el0ReadByte? st q = el0ReadByte? (seeReset s) q
  dis : ReadDescDisjoint st
  ready : ∀ {va n} {v : BitVec (n * 8)}, Table.Width n → ReadGrant s₀ x.core.V va n v →
    IsaWitness.Std.Leak.ReadReady st va acc n false ∧
    ∀ i < n, el0ReadByte? st (va + BitVec.ofNat 64 i) = some (v.extractLsb' (8 * i) 8) ∧
      NormalLeaf st (va + BitVec.ofNat 64 i)

theorem TransferSite.beginReads (site : TransferSite s₀ x s a u pc w see)
    (er : st.regs = u.regs) (em : st.mem = u.mem) (tc : Bool) (D : AccessDescriptor) :
    ReadChain s₀ s a x (IsaWitness.Forms.Impl.Mem.accASIMD0 .MemOp_LOAD false tc D st.regs) st := by
  obtain ⟨_, _, _, B⟩ := site.ready.start
  obtain ⟨sf, draw, reach⟩ := site.exec
  have H := B.H
  obtain ⟨bu, -, eu, -, -⟩ := site_mem see H reach
  obtain ⟨ti₀, cfg₀, -⟩ := IsaWitness.Std.SveV1.fetchTaken IsaWitness.Export.C2.cfgAtControlLocal
    IsaWitness.Export.S4.s4_fetchInstr (reachFetchHyp B.H) reach
  rw [← canon_eq_full I₀ rfl] at H
  have user := userPcall_at_exec IsaWitness.Export.S4.s4_fetchInstr H B.hK B.hP sf a draw w reach
  have agree : Agree keepLocs a.regs (Register.SEE.set see a.regs) :=
    agree_of_singletons fun l hl =>
      IsaWitness.ModelIface.ModelFacts.Model.LocFrame.Restore.Facts.agree_of_restore
        (seeSet_restore see a.regs) (fun z hz => by
          rw [List.mem_singleton] at hz
          subst z
          exact (by decide : ∀ k ∈ keepLocs, (Loc.bInt .SEE).overlaps k = false) l hl)
  have census : CensusReady (Register.SEE.set see a.regs) := census_of_agree agree user.2.1
  let U : State := { a with regs := Register.SEE.set see a.regs }
  have hrU : st.regs = U.regs := er.trans site.regs
  have hmU : st.mem = U.mem := em.trans site.mem
  have hopU : Step.Hop (seeReset s) U := ⟨takenInv_congr' (e := a) rfl rfl ti₀, fun q =>
    (IsaWitness.ModelIface.Step.S3Undef.Facts.see_cfgAt a see q).trans (cfg₀ q)⟩
  have control : ReadControls U :=
    ⟨cycleExecReady_of_ok15 eu census (fun _ _ => agree_refl) rfl, bu.littleEndian⟩
  have hr := er.trans site.regs
  have hm := em.trans site.mem
  obtain ⟨view, dis, _⟩ := site_view IsaWitness.Export.C2.cfgAtControlLocal
    IsaWitness.Export.S4.s4_fetchInstr B.H reach site.sep hr hm
  refine ⟨site.start.same er,control.same hrU,fun q =>
    (IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchTransport.Facts.cfgAt_regs_only U st q hrU).trans
      (hopU.2 q),view,dis,?_⟩
  intro va n v size grant
  have elem := site.element size grant
  refine ⟨readyElement site.ready.start site.sep site.exec elem hr hm tc D, fun i hi => ?_⟩
  exact ⟨(view _).trans (elem.bytes i hi), IsaWitness.Release.Export.SvebLeafFlags.normalLeaf_site
    IsaWitness.Export.C2.cfgAtControlLocal IsaWitness.Export.S4.s4_fetchInstr B.H reach hr hm (elem.normal i hi)⟩

theorem ReadChain.read (h : ReadChain s₀ s a x acc st) (size : Table.Width n)
    {d : BitVec (n * 8)} (grant : ReadGrant s₀ x.core.V va n d) :
    ∃ t, (Call.mem (Mem.Call.read va n acc)).run st = .ok d t ∧ ReadChain s₀ s a x acc t := by
  obtain ⟨first, bytes⟩ := h.ready size grant
  obtain ⟨got, t, run, post⟩ := IsaWitness.Release.Export.KitLoad.plannedReadU_run first
  have present : ∀ i < n, (el0ReadByte? st (va + BitVec.ofNat 64 i)).isSome = true :=
    fun i hi => Option.isSome_iff_exists.mpr ⟨_, (bytes i hi).1⟩
  have seen := plannedRead_view post h.dis present (fun _ i hi =>
    unalignedReadOk_of_normal (present i hi) (bytes i hi).2)
  have value : got = d := eq_of_bytes fun i hi => Option.some.inj ((seen i hi).symm.trans (bytes i hi).1)
  subst got
  obtain ⟨_, regs, dis, normal, same⟩ := IsaWitness.Release.Export.ReadPair.readReady_after_read
    first first h.dis (.inr ⟨rfl, run⟩)
  refine ⟨t, run, h.regs.same regs, h.controls.same regs, fun q =>
    (IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchTransport.Facts.cfgAt_regs_only st t q regs).trans (h.cfg q),
    fun q => (same q).trans (h.view q), dis, ?_⟩
  intro b m v width g
  obtain ⟨second, data⟩ := h.ready width g
  exact ⟨(IsaWitness.Release.Export.ReadPair.readReady_after_read first second h.dis (.inr ⟨rfl,run⟩)).1,
    fun i hi => ⟨(same _).trans (data i hi).1, normal _ (data i hi).2⟩⟩

theorem ReadChain.load (h : ReadChain s₀ s a x acc st) (rt : BitVec 5) {bits : Nat} (v : BitVec bits) :
    ReadChain s₀ s a (withLoad x rt v) acc (writeEnd rt.toFin v st) := by
  let t := writeEnd rt.toFin v st
  obtain ⟨ctl, ag⟩ := h.controls.written rt.toFin v
  have mem : t.mem = st.mem := writeMem ..
  have mo : memOf t = memOf st := by unfold memOf; rw [mem]
  have cfg := IsaWitness.Release.Export.S3RebuildCfg.cfgAt_of_agree (a := st) (b := t) ag
  have view : ∀ q, el0ReadByte? t q = el0ReadByte? st q :=
    IsaWitness.Cycle.Proof.User.Translation.el0ReadByte_of_cfg cfg mem
  refine ⟨h.regs.load rt v, ctl, fun q => (cfg q).trans (h.cfg q),
    fun q => (view q).trans (h.view q), ?_, ?_⟩
  · change ReadDescDisjoint t
    simp only [ReadDescDisjoint, el0ReadPA?, cfg, mo]
    exact h.dis
  · intro b m d width grant
    obtain ⟨ready, data⟩ := h.ready width grant
    refine ⟨ctl.transport ag mem ready, fun i hi => ⟨(view _).trans (data i hi).1, ?_⟩⟩
    change NormalLeaf t _
    simp only [NormalLeaf, cfg, mo]
    exact (data i hi).2

/- Reads -/
open IsaWitness.Release.Export.TwoRunStructure
open IsaWitness.Forms.Impl.LdstKit (StructureSize StructureLaneSize structureElemPut loadStructureLane
  repeatedLaneN replicateProgN)
open IsaWitness.Std.Simd (writeThen)

def readsFor (s₀ : State) (V : Bytes) (base : BitVec 64)
    (sz : StructureSize) (n : Nat) (off : BitVec 64) (d : Nat → BitVec (sz.lane.bytes * 8)) : Prop :=
  ∀ j < n, ReadGrant s₀ V (base + skipParts sz j off) sz.lane.bytes (d j)

def loadPart (x : Snap) (sz : StructureSize) (p : Part) (d : BitVec (sz.lane.bytes * 8)) : Snap :=
  withLoad x (BitVec.ofFin p.reg) (match p.lane with
    | none => repeatedLaneN sz d
    | some e => structureElemPut sz e ((x.v p.reg).extractLsb' 0 sz.bits) d)

def loadedParts (x : Snap) (sz : StructureSize) :
    List Part → (Nat → BitVec (sz.lane.bytes * 8)) → Snap
  | [], _ => x
  | p::ps, d => loadedParts (loadPart x sz p (d 0)) sz ps (fun i => d (i+1))

theorem loadedParts_core (x : Snap) (sz : StructureSize) (ps : List Part) (d : Nat → BitVec (sz.lane.bytes * 8)) :
    (loadedParts x sz ps d).core = x.core := by
  induction ps generalizing x d with
  | nil => rfl
  | cons p ps ih => rw [loadedParts, ih]; rfl

theorem ReadChain.many (h : ReadChain s₀ s a x acc st)
    (sz : StructureSize) (base : BitVec 64) (ps : List Part) (off : BitVec 64)
    (d : Nat → BitVec (sz.lane.bytes * 8)) (perm : readsFor s₀ x.core.V base sz ps.length off d)
    (k : BitVec 64 → IsaWitness.Std.Prog) :
    ∃ t, (transfers sz true base acc ps off k).run st = (k (skipParts sz ps.length off)).run t ∧
      ReadChain s₀ s a (loadedParts x sz ps d) acc t := by
  induction ps generalizing off st x d with
  | nil =>
    refine ⟨st, ?_, h⟩
    simp [transfers, skipParts]
  | cons p ps ih =>
    have size : Table.Width sz.lane.bytes := by
      unfold Table.Width
      rcases sz with ⟨q,l⟩
      cases q <;> cases l <;> decide
    have first : ReadGrant s₀ x.core.V (base + off) sz.lane.bytes (d 0) := by
      simpa [skipParts] using perm 0 (by simp)
    have more : readsFor s₀ x.core.V base sz ps.length (advance sz off) (fun i => d (i+1)) := by
      intro j hj
      rw [← skipParts_succ]
      exact perm (j+1) (Nat.succ_lt_succ hj)
    obtain ⟨mid,run,next⟩ := h.read size first
    rcases p with ⟨rt, _|e⟩
    · have written := next.load (BitVec.ofFin rt) (repeatedLaneN sz (d 0))
      obtain ⟨t,rest,last⟩ := ih written _ _ more
      refine ⟨t, ?_, last⟩
      rw [transfers, List.length_cons, skipParts_succ]
      simp only [piece, ite_true, replicateProgN]
      rw [run_call _ _ _ (d 0) mid run, writeThen]
      exact rest
    · have written := next.load (BitVec.ofFin rt)
        (structureElemPut sz e ((x.v rt).extractLsb' 0 sz.bits) (d 0))
      obtain ⟨t,rest,last⟩ := ih written _ _ more
      refine ⟨t, ?_, last⟩
      rw [transfers, List.length_cons, skipParts_succ]
      simp only [piece, ite_true, loadStructureLane]
      rw [run_peek, h.regs.readSize, run_call _ _ _ (d 0) mid run, writeThen]
      exact rest

end CertiFFI.Card.Walk.Simd
end
open CertiFFI.Card.Walk.Simd
