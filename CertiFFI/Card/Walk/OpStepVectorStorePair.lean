/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Walk.VectorStore
public import CertiFFI.Card.Walk.VectorLoad
public import IsaWitness.Cycle.Export.InstructionFacts.Proof.S3V2.StraddleWriteP

/-! STP of two vector registers with no premise about the flags of the page. The first store may set the access flag or
make a writable page dirty. Its whole effect is one more `TakenInv` step, and a write grant is kept by such a step. -/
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
local instance : IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.StorePair.Facts :=
  IsaWitness.ModelIface.Step.StepFacts.Arch_ArchFacts_Memory_Internal_StorePair_Facts

local notation "I₀" => (IsaWitness.Forms.Export.instance (Q := @CensusEncQV2)
  (V := IsaWitness.Release.Export.FormInventory.quiet))

/-! ## One store as a `TakenInv` step -/

variable {s₀ s a u st mid : State} {x : Snap} {pc nextPC va va₂ : BitVec 64} {w nextW : BitVec 32}
  {see : Int} {E : Env} {n : Nat}

/-- After the first store the second one is ready, and its bytes are still apart from all descriptors. -/
private theorem nextReadyAny (site : TransferSite s₀ x s a u pc w see) (size : Table.Width n)
    (lo : WriteGrant E s₀ va n) (hi : WriteGrant E s₀ va₂ n) (er : st.regs = u.regs) (em : st.mem = u.mem)
    (tc : Bool) (D : AccessDescriptor) (v : BitVec (n * 8))
    (run : (Mem.Call.write va n (IsaWitness.Forms.Impl.Mem.accASIMD0 .MemOp_STORE false tc D st.regs) v).run st = .ok () mid)
    (post : VecWriteCallPost st va n v mid) :
    IsaWitness.Std.Leak.WriteReady mid va₂ (IsaWitness.Forms.Impl.Mem.accASIMD0 .MemOp_STORE false tc D st.regs) n false false ∧
      ReadDescDisjoint mid ∧ WriteNoAlias mid va₂ n := by
  have wr := site.writeReady size lo er em tc D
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
  let M : State := { mid with tags := U.tags }
  have hopU : Step.Hop (seeReset s) U := ⟨takenInv_congr' (e := a) rfl rfl ti₀, fun q =>
    (IsaWitness.ModelIface.Step.S3Undef.Facts.see_cfgAt a see q).trans (cfg₀ q)⟩
  have cMid : ∀ q, cfgAt mid q = cfgAt M q := fun q =>
    IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchTransport.Facts.cfgAt_regs_only M mid q rfl
  have hopM : Step.Hop U M := ⟨writeTaken bu wr rfl hrU hmU v run, fun q =>
    (cMid q).symm.trans ((post.2.2.1 q).trans
      (IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchTransport.Facts.cfgAt_regs_only U st q hrU))⟩
  have path := site.pre.1.1
  have ok : Ok15Agree st.regs M.regs := post.1
  have okU : Ok15Agree U.regs M.regs := hrU ▸ ok
  have ps : M.regs.PSTATE = U.regs.PSTATE := post.2.1.trans (congrArg Regs.PSTATE hrU)
  have ready : CycleExecReady M := cycleExecReady_of_ok15 eu census okU ps
  have hAg : Agree rebuildLocs st.regs M.regs := ok15_rebuildLocs ok
  have back : DataMemoryBacked M := S3RebuildMem.dataBacked_of_taken bu hopM.2 hopM.1
    (S3RebuildMem.littleEndian_of_agree (a := U) (ok15_rebuildLocs okU)
      ⟨eu.1.1.1.1.user.el0, eu.1.1.1.1.user.aarch64, eu.1.1.1.1.user.noAArch32Above, eu.1.1.1.1.user.aa64el0⟩
      ⟨ready.1.user.el0, ready.1.user.aarch64, ready.1.user.noAArch32Above, ready.1.user.aa64el0⟩ bu.littleEndian)
  obtain ⟨C, _, I, A, P, -⟩ := wr
  have eF : ∀ f, featureAt M.regs f = featureAt st.regs f := fun f =>
    (featureAt_of_agree hAg (rLocs_sub (.field .FeatureImpl) (by simp [rLocs, cfgLocs])) f).symm
  have hss : IsaWitness.Std.Mem.security0 M.regs = .SS_NonSecure := by
    unfold IsaWitness.Std.Mem.security0
    simp only [ready.2.1, ready.2.2.1, ready.2.2.2, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true]
    rfl
  have prem : Mem.Store.MemPremises M :=
    ⟨(eF .FEAT_LSE2).trans P.lse2, (eF .FEAT_MTE2).trans P.noMTE2,
      S3RebuildCfg.noAlignCheck_of_agree hAg I.execEL0 I.noA32 ⟨va, by rw [I.cfg]; rfl⟩ P.noAlignCheck⟩
  have machine : IsaWitness.Release.Export.ReadReadyView.MachineScope M
      (IsaWitness.Forms.Impl.Mem.accASIMD0 .MemOp_STORE false tc D st.regs) := {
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
    ⟨I.el0, I.nonsecure, Or.inr rfl, I.plain⟩ machine
    (fun i h => hopM.writable (hopU.writable (path.writable (hi.access.wr i h))))
    (fun i h => IsaWitness.Release.Export.SvebLeafFlags.normalLeaf_of_taken hopM.1 hopM.2
      (IsaWitness.Release.Export.SvebLeafFlags.normalLeaf_of_taken hopU.1 hopU.2 (path.normal (hi.normal i h))))
    rfl size (fun h => Bool.noConfusion h) hi.access.low
  exact ⟨WriteReadyView.writeReady_congr (s := M) (t := mid) rfl rfl next,
    sameSeparation (hopM.rdd (hopU.rdd site.sep)) (hopM.wna (hopU.wna (path.alias hi.access.alias))) cMid rfl⟩

/-- **Two stores, one after the other**, with no premise about the flags of the pages. -/
theorem TransferSite.twoStoresAny (site : TransferSite s₀ x s a u pc w see)
    (size : Table.Width n) (lo : WriteGrant E s₀ va n) (hi : WriteGrant E s₀ va₂ n)
    (er : st.regs = u.regs) (em : st.mem = u.mem)
    (tc : Bool) (D : AccessDescriptor) (v d : BitVec (n * 8)) :
    ∃ mid t, (Call.mem (Mem.Call.write va n
      (IsaWitness.Forms.Impl.Mem.accASIMD0 .MemOp_STORE false tc D st.regs) v)).run st =
      .ok () mid ∧ (Call.mem (Mem.Call.write va₂ n
      (IsaWitness.Forms.Impl.Mem.accASIMD0 .MemOp_STORE false tc D st.regs) d)).run mid =
      .ok () t ∧ TransferRegs a t x ∧
      StoreView E s t (storeBytes (storeBytes x.core.V va n v) va₂ n d) := by
  obtain ⟨view, sep, alias⟩ := site.storeView (E := E) er em
  obtain ⟨bp, wp, cb⟩ := site.debugCounts er
  obtain ⟨mid, run₁, p₁⟩ :=
    vecWriteCall_post (site.writeReady size lo er em tc D) rfl bp wp cb (distinctBytes st va n size) v
  obtain ⟨wr₂, sep₂, na₂⟩ := nextReadyAny site size lo hi er em tc D v run₁ p₁
  obtain ⟨bp', wp', cb'⟩ := ok15_debugCounts p₁.1
  obtain ⟨t, run₂, p₂⟩ := vecWriteCall_post wr₂ rfl (by rw [bp']; exact bp)
    (by rw [wp']; exact wp) (by rw [cb']; exact cb) (distinctBytes mid va₂ n size) d
  have regs := (site.start.same er).store p₁.1 p₁.2.1
  exact ⟨mid, t, run₁, run₂, regs.store p₂.1 p₂.2.1,
    (view.write lo p₁ sep (alias va n lo.access.alias)).write hi p₂ sep₂ na₂⟩

/-! ## The three STP forms -/

/-- The state after a pair store at `va`: both sources come from the old bank. -/
def withPair (x : Snap) (sz : VectorPairSize) (rt rt2 : BitVec 5) (va : BitVec 64) : Snap :=
  withStore (withStore x sz.transfer rt va) sz.transfer rt2 (va + BitVec.ofNat 64 sz.transfer.bytes)

private theorem runPair (site : TransferSite s₀ x s a u pc w see) (mode : VectorPairAddressing) (nt : mode.nonTemp = false)
    (sz : VectorPairSize) (rn rt rt2 : BitVec 5) (off : BitVec 64) (stack : OpStep.stackOK x.core.sp rn)
    (lo : WriteGrant E s₀ (mode.accessAddress (address x rn) off) sz.transfer.bytes)
    (hi : WriteGrant E s₀ (mode.accessAddress (address x rn) off + BitVec.ofNat 64 sz.transfer.bytes) sz.transfer.bytes) :
    ∃ b, (strVectorPairProg mode sz rn rt.toFin rt2.toFin off).run u = .ok () b ∧
      Mid (fun a b => TransferEnd E s a b (withBase (withPair x sz rt rt2 (mode.accessAddress (address x rn) off))
        mode.writeback rn (address x rn + off))) a b := by
  let va := mode.accessAddress (address x rn) off
  let k := fun acc base => storeVectorPair sz.transfer rt.toFin rt2.toFin (mode.accessAddress base off)
    acc (vectorPairExit mode rn (base + off))
  obtain ⟨st, D, er, em, run⟩ := pairPrefixRun mode .MemOp_STORE rn k u site.enabled (site.spOk stack)
  rw [nt] at run
  obtain ⟨mid, t, h₁, h₂, regs, view⟩ :=
    site.twoStoresAny (elementWidth sz.transfer) lo hi er em (mode.writeback || rn.toNat != 31) D
      (storeValue x sz.transfer rt) (storeValue x sz.transfer rt2)
  have finalRegs : TransferRegs a t (withPair x sz rt rt2 va) :=
    ⟨regs.pc, regs.bt, regs.ps, regs.extra, regs.idle, regs.gpr, regs.sp, regs.vec⟩
  obtain ⟨b, he, mb, out⟩ := finalRegs.exit mode rn (address x rn + off)
  refine ⟨b, ?_, out.mid (view.finish mb (withBase_view (withPair x sz rt rt2 va) _ _ _))⟩
  change (IsaWitness.Forms.Impl.LdstKit.pairPrefix mode .MemOp_STORE rn k).run u = _
  rw [run]
  have base : IsaWitness.Release.Export.KitLdpPost.baseVal rn st.regs = address x rn := by rw [er]; exact site.base rn
  rw [base]
  have zero : Sail.BitVec.addInt (mode.accessAddress (address x rn) off) 0 = mode.accessAddress (address x rn) off := by
    simpa using IsaWitness.Std.Mem.Store.addInt_natCast (mode.accessAddress (address x rn) off) 0
  unfold k storeVectorPair
  have start := site.start.same er
  rw [run_peek, run_peek, start.source sz.transfer rt, start.source sz.transfer rt2,
    zero, run_call _ _ _ () mid h₁, IsaWitness.Std.Mem.Store.addInt_natCast, run_call _ _ _ () t h₂]
  exact he

private theorem shapeOffset (f : StpOffset.Fields) (sz : VectorPairSize) (size : pairSize f.opc = some sz) :
    ∀ c ∈ StpOffset.data.cases, BtiShape StpOffset.form.seeIndex []
      (strVectorPairProg .offset sz f.rn f.rt.toFin f.rt2.toFin (pairOffset sz f.imm)) (c.prog Rat f) := by
  have hp : StpOffset.program f = strVectorPairProg .offset sz f.rn f.rt.toFin f.rt2.toFin (pairOffset sz f.imm) := by
    unfold StpOffset.program
    rw [size]
    rfl
  rw [← hp]
  intro c hc
  rcases List.mem_cons.mp hc with rfl | h
  · exact ⟨false, rfl⟩
  rcases List.mem_cons.mp h with rfl | h
  · exact ⟨true, rfl⟩
  · cases h

private theorem shapePost (f : StpPost.Fields) (sz : VectorPairSize) (size : pairSize f.opc = some sz) :
    ∀ c ∈ StpPost.data.cases, BtiShape StpPost.form.seeIndex []
      (strVectorPairProg .postIndexed sz f.rn f.rt.toFin f.rt2.toFin (pairOffset sz f.imm)) (c.prog Rat f) := by
  have hp : StpPost.program f = strVectorPairProg .postIndexed sz f.rn f.rt.toFin f.rt2.toFin (pairOffset sz f.imm) := by
    unfold StpPost.program
    rw [size]
    rfl
  rw [← hp]
  intro c hc
  rcases List.mem_cons.mp hc with rfl | h
  · exact ⟨false, rfl⟩
  rcases List.mem_cons.mp h with rfl | h
  · exact ⟨true, rfl⟩
  · cases h

private theorem shapePre (f : StpPre.Fields) (sz : VectorPairSize) (size : pairSize f.opc = some sz) :
    ∀ c ∈ StpPre.data.cases, BtiShape StpPre.form.seeIndex []
      (strVectorPairProg .preIndexed sz f.rn f.rt.toFin f.rt2.toFin (pairOffset sz f.imm)) (c.prog Rat f) := by
  have hp : StpPre.program f = strVectorPairProg .preIndexed sz f.rn f.rt.toFin f.rt2.toFin (pairOffset sz f.imm) := by
    unfold StpPre.program
    rw [size]
    rfl
  rw [← hp]
  intro c hc
  rcases List.mem_cons.mp hc with rfl | h
  · exact ⟨false, rfl⟩
  rcases List.mem_cons.mp h with rfl | h
  · exact ⟨true, rfl⟩
  · cases h

def stpVResult (x : Snap) (f : StpOffset.Fields) (sz : VectorPairSize) : Snap :=
  let va := address x f.rn + pairOffset sz f.imm
  withStore (withStore x sz.transfer f.rt va) sz.transfer f.rt2
    (va + BitVec.ofNat 64 sz.transfer.bytes)

/-- **STP, offset form.** No premise about the flags of the page. Both sources are read from the old bank, and may be the same register. -/
theorem stepStpVAny {E : Env} {pc nextPC : BitVec 64} {w nextW : BitVec 32} {s₀ : State}
    (good : E.Safe) (det : OpStep.CodeDet E.code)
    (mem : E.code pc w) (nextMem : E.code nextPC nextW) (hw : Continues w)
    (nr : CardNoRetry.NonRaiserWord w = true) (hnext : pc + 4#64 = nextPC) (hc : KeepsControls w)
    (x : Snap) (f : StpOffset.Fields)
    (cf : classifyForm w = some StpOffset.form) (enc : StpOffset.encode f = w)
    (sz : VectorPairSize) (size : pairSize f.opc = some sz) (stack : OpStep.stackOK x.core.sp f.rn)
    (lo : WriteGrant E s₀ (address x f.rn + pairOffset sz f.imm) sz.transfer.bytes)
    (hi : WriteGrant E s₀ (address x f.rn + pairOffset sz f.imm + BitVec.ofNat 64 sz.transfer.bytes)
      sz.transfer.bytes) :
    Timed 1 E pc nextPC (atSnap s₀ x) (atSnap s₀ (stpVResult x f sz)) := by
  refine memoryTimed good det mem nextMem hw hnext hc nr StpOffset.data rfl cf f enc _ _ _
    (shapeOffset f sz size) rfl ?_
  intro s a u site
  exact runPair site .offset rfl sz f.rn f.rt f.rt2 (pairOffset sz f.imm) stack lo hi

/-- **STP, post-index form**: store at the base, then add the offset to the base. -/
theorem stepStpVPostAny {E : Env} {pc nextPC : BitVec 64} {w nextW : BitVec 32} {s₀ : State}
    (good : E.Safe) (det : OpStep.CodeDet E.code)
    (mem : E.code pc w) (nextMem : E.code nextPC nextW) (hw : Continues w)
    (nr : CardNoRetry.NonRaiserWord w = true) (hnext : pc + 4#64 = nextPC) (hc : KeepsControls w)
    (x : Snap) (f : StpPost.Fields)
    (cf : classifyForm w = some StpPost.form) (enc : StpPost.encode f = w)
    (sz : VectorPairSize) (size : pairSize f.opc = some sz) (stack : OpStep.stackOK x.core.sp f.rn)
    (lo : WriteGrant E s₀ (address x f.rn) sz.transfer.bytes)
    (hi : WriteGrant E s₀ (address x f.rn + BitVec.ofNat 64 sz.transfer.bytes) sz.transfer.bytes) :
    Timed 1 E pc nextPC (atSnap s₀ x) (atSnap s₀
      (withBase (withPair x sz f.rt f.rt2 (address x f.rn)) true f.rn (address x f.rn + pairOffset sz f.imm))) := by
  refine memoryTimed good det mem nextMem hw hnext hc nr StpPost.data rfl cf f enc _ _ _
    (shapePost f sz size) (withBase_flags (withPair x sz f.rt f.rt2 (address x f.rn)) _ _ _) ?_
  intro s a u site
  exact runPair site .postIndexed rfl sz f.rn f.rt f.rt2 (pairOffset sz f.imm) stack lo hi

/-- **STP, pre-index form**: add the offset to the base, store there. -/
theorem stepStpVPreAny {E : Env} {pc nextPC : BitVec 64} {w nextW : BitVec 32} {s₀ : State}
    (good : E.Safe) (det : OpStep.CodeDet E.code)
    (mem : E.code pc w) (nextMem : E.code nextPC nextW) (hw : Continues w)
    (nr : CardNoRetry.NonRaiserWord w = true) (hnext : pc + 4#64 = nextPC) (hc : KeepsControls w)
    (x : Snap) (f : StpPre.Fields)
    (cf : classifyForm w = some StpPre.form) (enc : StpPre.encode f = w)
    (sz : VectorPairSize) (size : pairSize f.opc = some sz) (stack : OpStep.stackOK x.core.sp f.rn)
    (lo : WriteGrant E s₀ (address x f.rn + pairOffset sz f.imm) sz.transfer.bytes)
    (hi : WriteGrant E s₀ (address x f.rn + pairOffset sz f.imm + BitVec.ofNat 64 sz.transfer.bytes)
      sz.transfer.bytes) :
    Timed 1 E pc nextPC (atSnap s₀ x) (atSnap s₀
      (withBase (withPair x sz f.rt f.rt2 (address x f.rn + pairOffset sz f.imm)) true f.rn
        (address x f.rn + pairOffset sz f.imm))) := by
  refine memoryTimed good det mem nextMem hw hnext hc nr StpPre.data rfl cf f enc _ _ _
    (shapePre f sz size) (withBase_flags (withPair x sz f.rt f.rt2 (address x f.rn + pairOffset sz f.imm)) _ _ _) ?_
  intro s a u site
  exact runPair site .preIndexed rfl sz f.rn f.rt f.rt2 (pairOffset sz f.imm) stack lo hi

end CertiFFI.Card.Walk.Simd
end
