/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Walk.OpStepVectorStorePair
public import IsaWitness.Release.Export.TwoRunStructure
public import IsaWitness.Release.Export.TwoRunStepParts
/-!
Extending the argument of OpStepVectorStorePair.nextReadyAny to arbitrarily many stores.
The descriptor stays fixed. The translation of a later element may see updated leaf flags.
-/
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
open IsaWitness.Release.Export.TwoRunStepParts.Structure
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

/-! ## One store as a `TakenInv` step -/

variable {s₀ s a u st mid : State} {x : Snap} {pc nextPC va va₂ : BitVec 64} {w nextW : BitVec 32}
  {see : Int} {E : Env} {n : Nat}

/-- At every boundary, the original grants still suffice. The auxiliary state
keeps the tags for the walk argument. Its registers and memory match the machine. -/
structure StoreChain (E : Env) (s₀ s a : State) (x : Snap) (acc : AccessDescriptor)
    (st : State) (V : Bytes) : Prop where
  regs : TransferRegs a st x
  view : StoreView E s st V
  kind : acc.acctype = .AccessType_ASIMD
  plain : (acc.acqsc || acc.acqpc || acc.relsc) = false
  debug : st.regs.bank_Int .NUM_BREAKPOINTS ≠ -1 ∧ st.regs.bank_Int .NUM_WATCHPOINTS ≠ -1 ∧
    st.regs.bank_Int .__num_ctx_breakpoints ≠ -1
  ready : ∀ {va n}, Table.Width n → WriteGrant E s₀ va n →
    IsaWitness.Std.Leak.WriteReady st va acc n false false
  history : ∃ root U : State, ExecInvW [] root root ∧ CensusReady root.regs ∧
    Ok15Agree root.regs U.regs ∧ U.regs.PSTATE = root.regs.PSTATE ∧
    DataMemoryBacked U ∧ ReadDescDisjoint U ∧ Walks (seeReset s₀) U ∧
    st.regs = U.regs ∧ st.mem = U.mem

theorem TransferSite.beginStores (site : TransferSite s₀ x s a u pc w see)
    (er : st.regs = u.regs) (em : st.mem = u.mem) (tc : Bool) (D : AccessDescriptor) :
    StoreChain E s₀ s a x (IsaWitness.Forms.Impl.Mem.accASIMD0 .MemOp_STORE false tc D st.regs) st x.core.V := by
  refine ⟨site.start.same er, (site.storeView er em).1, rfl, rfl, site.debugCounts er,
    fun sz grant => site.writeReady sz grant er em tc D, ?_⟩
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

  exact ⟨U,U,eu,census,(fun _ _ => IsaWitness.ModelIface.ModelFacts.Model.LocFrame.Restore.Facts.agree_refl),
    rfl,bu,hopU.rdd site.sep,site.pre.1.1.snoc hopU,hrU,hmU⟩

variable {acc : AccessDescriptor} {V : Bytes}

theorem StoreChain.write (h : StoreChain E s₀ s a x acc st V)
    (size : Table.Width n) (lo : WriteGrant E s₀ va n) (v : BitVec (n * 8)) :
    ∃ mid, (Call.mem (Mem.Call.write va n acc v)).run st = .ok () mid ∧
      StoreChain E s₀ s a x acc mid (storeBytes V va n v) := by
  obtain ⟨root,U,eu,census,prev,psU,bu,sep,path,hrU,hmU⟩ := h.history
  have wr := h.ready size lo
  obtain ⟨bp,wp,cb⟩ := h.debug
  obtain ⟨mid, run, post⟩ := vecWriteCall_post wr h.plain bp wp cb (distinctBytes st va n size) v
  have cfg : ∀ q, cfgAt st q = cfgAt U q := fun q =>
    IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchTransport.Facts.cfgAt_regs_only U st q hrU
  obtain ⟨dis,na⟩ := sameSeparation sep (path.alias lo.access.alias) cfg (by unfold memOf; rw [hmU])
  obtain ⟨bp',wp',cb'⟩ := ok15_debugCounts post.1
  refine ⟨mid, run, ?_⟩
  let M : State := { mid with tags := U.tags }
  have cMid : ∀ q, cfgAt mid q = cfgAt M q := fun q =>
    IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchTransport.Facts.cfgAt_regs_only M mid q rfl
  have hopM : Step.Hop U M := ⟨writeTaken bu wr h.plain hrU hmU v run, fun q =>
    (cMid q).symm.trans ((post.2.2.1 q).trans
      (IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchTransport.Facts.cfgAt_regs_only U st q hrU))⟩

  have ok : Ok15Agree st.regs M.regs := post.1
  have okU : Ok15Agree U.regs M.regs := hrU ▸ ok
  have total : Ok15Agree root.regs M.regs := fun l hl =>
    IsaWitness.ModelIface.ModelFacts.Model.LocFrame.Restore.Facts.agree_trans (prev l hl) (okU l hl)
  have ps : M.regs.PSTATE = root.regs.PSTATE :=
    post.2.1.trans ((congrArg Regs.PSTATE hrU).trans psU)
  have ready : CycleExecReady M := cycleExecReady_of_ok15 eu census total ps
  have before : CycleExecReady U := cycleExecReady_of_ok15 eu census prev psU
  have hAg : Agree rebuildLocs st.regs M.regs := ok15_rebuildLocs ok
  have back : DataMemoryBacked M := IsaWitness.Release.Export.S3RebuildMem.dataBacked_of_taken bu hopM.2 hopM.1
    (IsaWitness.Release.Export.S3RebuildMem.littleEndian_of_agree (a := U) (ok15_rebuildLocs okU)
      ⟨before.1.user.el0, before.1.user.aarch64, before.1.user.noAArch32Above, before.1.user.aa64el0⟩
      ⟨ready.1.user.el0, ready.1.user.aarch64, ready.1.user.noAArch32Above, ready.1.user.aa64el0⟩ bu.littleEndian)
  have history := path.snoc hopM
  refine ⟨h.regs.store post.1 post.2.1,h.view.write lo post dis na,h.kind,h.plain,
    ⟨by rw [bp']; exact bp, by rw [wp']; exact wp, by rw [cb']; exact cb⟩,?_, root, M, eu, census, total, ps, back, hopM.rdd sep, history, rfl, rfl⟩
  intro va₂ m width hi
  obtain ⟨C, _, I, A, P, -⟩ := wr
  have eF : ∀ f, featureAt M.regs f = featureAt st.regs f := fun f =>
    (featureAt_of_agree hAg (rLocs_sub (.field .FeatureImpl) (by simp [rLocs, cfgLocs])) f).symm
  have hss : IsaWitness.Std.Mem.security0 M.regs = .SS_NonSecure := by
    unfold IsaWitness.Std.Mem.security0
    simp only [ready.2.1, ready.2.2.1, ready.2.2.2, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true]
    rfl
  have prem : Mem.Store.MemPremises M :=
    ⟨(eF .FEAT_LSE2).trans P.lse2, (eF .FEAT_MTE2).trans P.noMTE2,
      IsaWitness.Release.Export.S3RebuildCfg.noAlignCheck_of_agree hAg I.execEL0 I.noA32 ⟨va, by rw [I.cfg]; rfl⟩ P.noAlignCheck⟩
  have machine : IsaWitness.Release.Export.ReadReadyView.MachineScope M
      acc := {
    s1on := fun y c hc => by
      obtain ⟨_, F⟩ := IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.Facts.Facts.cfgAt_facts hc
      exact (s1Same F.v1 M).trans F.s1
    execEL0 := ready.1.user.el0
    aarch64 := ready.1.user.aarch64
    aa64el0 := ready.1.user.aa64el0
    noA32 := ready.1.user.noAArch32Above
    curSS := by
      rw [I.nonsecure]
      exact IsaWitness.Std.Leak.FetchND.V3.currentSecurity M ready hss
    noSPE := ready.1.off.speIdle
    debugQuiet := IsaWitness.ModelIface.Step.S3MemHelpers.Facts.el0_scope_debug
      ready.1.user ready.1.off ready.2.1 hss }

  have next := WriteReadyView.writeReady_normal (pair := false) (hi := false) back prem A
    ⟨I.el0, I.nonsecure, Or.inr h.kind, I.plain⟩ machine
    (fun i hi' => history.writable (hi.access.wr i hi'))
    (fun i hi' => history.normal (hi.normal i hi'))
    h.plain width (fun bad => Bool.noConfusion bad) hi.access.low
  exact IsaWitness.Release.Export.WriteReadyView.writeReady_congr (s := M) (t := mid) rfl rfl next

/- Many -/
open IsaWitness.Release.Export.TwoRunStructure
open IsaWitness.Forms.Impl.LdstKit (StructureSize StructureLaneSize structureElemRead storeStructureLane)
open IsaWitness.Std.Simd (Bank bank)

theorem TransferRegs.readSize (r : TransferRegs a st x) (sz : StructureSize) (rt : Fin 32) :
    IsaWitness.Forms.Impl.SimdReg.readV rt sz.bits st.regs =
      (x.v rt).extractLsb' 0 sz.bits := by
  rw [← r.vec]
  have src : IsaWitness.Forms.Impl.SimdReg.readV rt sz.bits st.regs =
      st.regs._Z[rt].extractLsb' 0 sz.bits := by rcases sz with ⟨q,l⟩; cases q <;> rfl
  have bound : sz.bits ≤ 128 := by unfold StructureSize.bits; split <;> decide
  rw [src]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [bank, BitVec.getLsbD_extractLsb', Nat.zero_add, hi, decide_true, Bool.true_and,
    show i < 128 by omega]

/-- Apply the patches in memory order. Register values come from the initial bank. -/
def saveParts (v : Bank) (sz : StructureSize) (base : BitVec 64) :
    List Part → BitVec 64 → Bytes → Bytes
  | [], _, V => V
  | p::ps, off, V => saveParts v sz base ps (advance sz off)
      (storeBytes V (base + off) sz.lane.bytes (partData v sz p))

theorem StoreChain.many (h : StoreChain E s₀ s a x acc st V)
    (sz : StructureSize) (base : BitVec 64) (ps : List Part) (off : BitVec 64)
    (perm : grantsFor (WriteGrant E s₀) base sz ps.length off) (k : BitVec 64 → IsaWitness.Std.Prog) :
    ∃ t, (transfers sz false base acc ps off k).run st = (k (skipParts sz ps.length off)).run t ∧
      StoreChain E s₀ s a x acc t (saveParts x.v sz base ps off V) := by
  induction ps generalizing off st V with
  | nil =>
    refine ⟨st, ?_, h⟩
    simp [transfers, skipParts]
  | cons p ps ih =>
    have size : Table.Width sz.lane.bytes := by
      unfold Table.Width
      rcases sz with ⟨q,l⟩
      cases q <;> cases l <;> decide
    have first : WriteGrant E s₀ (base + off) sz.lane.bytes := by
      simpa [skipParts] using perm 0 (by simp)
    have more : grantsFor (WriteGrant E s₀) base sz ps.length (advance sz off) := by
      intro j hj
      rw [← skipParts_succ]
      exact perm (j+1) (Nat.succ_lt_succ hj)
    obtain ⟨mid,run,next⟩ := h.write size first (partData x.v sz p)
    obtain ⟨t,rest,last⟩ := ih next _ more
    refine ⟨t, ?_, last⟩
    rw [transfers, List.length_cons, skipParts_succ]
    simp only [piece, Bool.false_eq_true, ite_false, storeStructureLane]
    rw [run_peek, h.regs.readSize, run_call _ _ _ () mid run]
    exact rest

end CertiFFI.Card.Walk.Simd
end
open CertiFFI.Card.Walk.Simd
