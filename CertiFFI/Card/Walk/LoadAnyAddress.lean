/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Walk.OpStepMem

/-! Loads of 2, 4 or 8 bytes at an address that need not be a multiple of their size: `LDUR`, `LDURH`, `LDRH` and the sign-extending `LDRSH`, `LDRSW`, `LDURSH`, `LDURSW`
with a fixed offset, and `LDRH` with post-increment. For `LDR` see `ldrNormal` (LoadImm.lean). As there, every byte must lie in ordinary memory; alignment checking is off (part of `At`, the state of the processor). -/

section
open IsaWitness.Release.Export.KitLdpPost (baseVal_see)
open IsaWitness.Release.Export.KitLoad (extraKept_loadRegs loadRegs loadRegs_frame loadRegs_gpr userKept_loadRegs)
open IsaWitness.Release.Export.SvebM1b (UserKeptV1 btiShape_run extraKept_see gpr_of_endAgree gpr_of_projRegs userKeptV1_trans userKept_see)
open IsaWitness.Release.Export.Walk (BranchOk loadRegs_all loadRunWithTag)
open IsaWitness.Release.Export.SvebM1b (BtiShape)
open IsaWitness.Release.Export.Walk (Ready)
open IsaWitness.Release.Export.KitLdpPost (baseVal)
open IsaWitness.Release.Export.KitLoad (plannedReadU_run)
open IsaWitness.Release.Export.SvebM1b (PlannedReadPost reachFetchHyp run_bump run_choose run_peek run_setRegs run_skip run_test site_view)
open IsaWitness.Release.Export.Walk (AtExec)
@[expose] public noncomputable section
namespace CertiFFI.Card.Walk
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
open Forms.LoadStore KitLoad IsaWitness.Release.Export.KitLdpPost
open IsaWitness.Forms.Impl.LdstKit (dbytes loadVal)
open IsaWitness.Std.Mem.Store
open CertiFFI.Card.Walk.Site


/-- `loadOffset` for ANY address: nothing is asked about its alignment. Beside the bytes it needs what `LoadNormalView` says: ordinary memory at each byte. -/
theorem loadOffsetNormal {s : State} {pc : BitVec 64} {w : BitVec 32} (r : Ready s pc w)
    (j : OffsetRead) (cf : classifyForm w = some j.form) (enc : j.data.encode j.x = w)
    (bt : BranchOk s) (d : BitVec (dbytes j.sz * 8))
    (g : LoadNormalView s w j.form.seeIndex j.sz j.rn j.off d)
    (effect : ∀ v r, (loadRegs j.rt v r).gpr = r.gpr.setIfInBounds j.rt.toNat v :=
      loadRegs_all j.rt) :
    ∃ t, SailCycleV42 Rat s t ∧ t.regs.PSTATE.EL = 0#2 ∧
      LoadPost s t j.rt (loadVal j.sz j.rs j.signed (Sail.BitVec.castWidth d)) := by
  obtain ⟨c, acc, F, B⟩ := r.start
  have H := B.H
  have hCL := IsaWitness.Export.C2.cfgAtControlLocal
  have hS4 := IsaWitness.Export.S4.s4_fetchInstr
  let see := j.form.seeIndex
  let sz := j.sz
  let rs := j.rs
  let off := j.off
  let val := loadVal sz rs j.signed (Sail.BitVec.castWidth d)
  have site := siteLoadUB_of_view (inv := fullInventory) (hCL := hCL) (hS4 := hS4)
    w see sz j.rn off H bt g.sep g.sp g.size (fun i hi => (g.bytes i hi).symm ▸ rfl) g.normal g.low
  have bind : LineCert.loadBindsB w see sz rs j.signed j.rn off
      (loadVal sz rs j.signed (Sail.BitVec.castWidth d)) (seeReset s) := by
    intro s0 ⟨sF, drawn, reach⟩ st t1 v hr hm hp
    obtain ⟨rd, dis, hg⟩ := site_view hCL hS4 H reach g.sep hr hm
    have hg0 : s0.regs.gpr = (seeReset s).regs.gpr := by rw [← hg, hr]; rfl
    have hsp : s0.regs.SP_EL0 = (seeReset s).regs.SP_EL0 :=
      (IsaWitness.Std.SveV1.prefixView hS4 (reachFetchHyp H) reach).2.2.2.1
    rw [IsaWitness.Release.Export.KitLdpPost.baseVal_congr j.rn hg0 hsp] at hp
    have hrd : ∀ i < dbytes sz, el0ReadByte? st
        (IsaWitness.Release.Export.KitLdpPost.baseVal j.rn (seeReset s).regs + off + BitVec.ofNat 64 i) =
          some (d.extractLsb' (8 * i) 8) :=
      fun i hi => by rw [rd]; exact g.bytes i hi
    have pv := IsaWitness.Release.Export.SvebM1b.plannedRead_view hp dis (fun i hi => by rw [hrd i hi]; rfl)
      (fun _ i hi => IsaWitness.Release.Export.ReadReadyView.unalignedReadOk_of_normal (by rw [hrd i hi]; rfl)
        (IsaWitness.Release.Export.SvebLeafFlags.normalLeaf_site
          hCL hS4 H reach hr hm (g.normal i hi)))
    have hv : v = d := IsaWitness.Release.Export.SvebM1b.eq_of_bytes fun i hi =>
      Option.some.inj ((pv i hi).symm.trans (hrd i hi))
    rw [hv]
  let body := IsaWitness.Forms.Impl.LdstKit.loadProg j.start (j.start + 1) sz rs j.signed j.rn j.rt off
    false false false (j.rn.toNat != 31)
  have go : ∀ a, AtExec s w a → ∀ p, BtiShape see j.ks body p →
      ∃ b, p.run a = .ok () b ∧ Mid (Loaded s j.rt val) a b := by
    intro a hr p hp
    obtain ⟨hb, hsp, hc⟩ := site a hr
    obtain ⟨z, hz, ez, mz⟩ := btiShape_run _ _ _ _ hp a (fun t e => by
      unfold btiFault at hb ⊢
      rw [e]; exact hb)
    obtain ⟨st, v, u, b, est, mst, ⟨hv, hu⟩, hok, hmem, hreg⟩ :=
      loadRunWithTag j.start (j.start + 1) (j.rn.toNat != 31) sz rs j.signed j.rn j.rt off z (fun h => by rw [ez]; exact hsp h)
        IsaWitness.Release.Export.DrawsPure.pure_AccessDescriptor
        (fun v st t => PlannedReadPost st (baseVal j.rn a.regs + off) (dbytes sz) v t ∧
          loadVal sz rs j.signed (Sail.BitVec.castWidth v) = val)
        (fun st D e m => by
          obtain ⟨v, t, hrun, post⟩ := plannedReadU_run (hc st D (e.trans ez) (m.trans mz))
          rw [ez, baseVal_see]
          exact ⟨v, t, hrun, post, bind a hr st t v (e.trans ez) (m.trans mz) post⟩)
    rw [hu, hv.1, est, ez] at hreg
    obtain ⟨ep, eb, es⟩ := loadRegs_frame j.rt val (Register.SEE.set see a.regs)
    refine ⟨b, hz.trans hok, ?_⟩
    constructor
    · rw [hreg]; exact ep
    · rw [hreg]; exact eb
    · rw [hreg]; exact es
    · constructor
      · rw [hreg]
        exact userKeptV1_trans ⟨userKept_see _ _, extraKept_see _ _⟩
          ⟨userKept_loadRegs _ _ _, extraKept_loadRegs _ _ _⟩
      · rw [hreg, effect]; rfl
      · obtain ⟨sf, draw, reach⟩ := hr
        have hsv := site_view hCL hS4 H reach g.sep (est.trans ez) (mst.trans mz)
        obtain ⟨-, cfg, -⟩ := IsaWitness.Std.SveV1.fetchTaken hCL hS4 (reachFetchHyp H) reach
        obtain ⟨-, -, -, -, -, hfr⟩ := hv.2
        refine ⟨u, hmem, fun q hq => (hfr hsv.2.1 q hq).trans (hsv.1 q), fun q => ?_⟩
        exact ((IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchTransport.Facts.cfgAt_regs_only
          st u q hv.1).trans
          ((IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchTransport.Facts.cfgAt_regs_only
            { a with regs := Register.SEE.set see a.regs } st q (est.trans ez)).trans
            (IsaWitness.ModelIface.Step.S3Undef.Facts.see_cfgAt a _ q))).trans (cfg q)
  obtain ⟨t, cyc, a, b, f, post⟩ := straight r g.nr g.av j.data j.hdata cf j.x enc _ j.shape
    (Loaded s j.rt val) go
  exact ⟨t, cyc.1, cyc.2.2.2, post.finish f cyc r.el⟩

theorem ldurNormal {s : State} {pc : BitVec 64} {w : BitVec 32}
    (r : Ready s pc w) (x : Ldur.Fields) (cf : classifyForm w = some Ldur.form)
    (enc : Ldur.encode x = w) (rt : x.Rt.toNat ≠ 31) (bt : BranchOk s)
    (d : BitVec (dbytes (Ldur.dsz x) * 8))
    (g : LoadNormalView s w Ldur.form.seeIndex (Ldur.dsz x) x.Rn (Ldur.offset x) d) :
    ∃ t, SailCycleV42 Rat s t ∧ t.regs.PSTATE.EL = 0#2 ∧
      LoadPost s t x.Rt (loadVal (Ldur.dsz x) (Ldur.regsz x) false (Sail.BitVec.castWidth d)) := by
  let j : OffsetRead := ⟨Ldur.form, Ldur.data, rfl, x, Ldur.dsz x, Ldur.regsz x, false,
    x.Rn, x.Rt, Ldur.offset x, 4614, [4616,4617,4618], by
      intro k hk
      rcases List.mem_cons.mp hk with rfl | h
      · exact ⟨false, rfl⟩
      · rcases List.mem_cons.mp h with rfl | h
        · exact ⟨true, rfl⟩
        · cases h⟩
  exact loadOffsetNormal r j cf enc bt d g (fun v r => loadRegs_gpr _ v r rt)

theorem ldrhNormal {s : State} {pc : BitVec 64} {w : BitVec 32}
    (r : Ready s pc w) (x : LdrhImmU.Fields) (cf : classifyForm w = some LdrhImmU.form)
    (enc : LdrhImmU.encode x = w) (rt : x.Rt.toNat ≠ 31)
    (d : BitVec (dbytes (LdrhImmU.dsz x) * 8))
    (g : LoadNormalView s w LdrhImmU.form.seeIndex (LdrhImmU.dsz x) x.Rn (LdrhImmU.offset x) d) :
    ∃ t, SailCycleV42 Rat s t ∧ t.regs.PSTATE.EL = 0#2 ∧
      LoadPost s t x.Rt (loadVal (LdrhImmU.dsz x) (LdrhImmU.regsz x) false (Sail.BitVec.castWidth d)) :=
  loadUNormal r LdrhImmU.data rfl cf LdrhImmU.execSpec _ _ rfl x enc (LdrhImmU.dsz x) (LdrhImmU.regsz x)
    false x.Rn x.Rt (LdrhImmU.offset x) rfl rt d g
end CertiFFI.Card.Walk
end
end

section
open IsaWitness.Release.Export.SvebM1b (formAvoidsOkPL_append_left pair16 site_bti)
open IsaWitness.Release.Export.KitMem (InFoot)
@[expose] public noncomputable section
namespace CertiFFI.Card.Walk.OpStep
open OSWitness.Machine OSWitness.Contract OSWitness.Linux OSWitness.Deploy
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Translate IsaWitness.Std.UserView
open CertiFFI.Card.Rules.Release.Export
open CertiFFI.Card.Walk
open CertiFFI.Card.Walk.Region
open KitMem S3Rebuild S3RebuildCfg SvebM1b CycleKeepsUser
open IsaWitness.Forms.Impl IsaWitness.Forms.Impl.Forms
open IsaWitness.Forms.Impl.Forms.LoadStore
open IsaWitness.Forms.Impl.LdstKit (dbytes pbytes2 storeData loadVal)
open CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Step
set_option autoImplicit false
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.step_StepFacts

theorem stepLdrhUNormalTimed {E : Env} (good : E.Safe) (det : CodeDet E.code)
    {pc nextPC : BitVec 64} {w nextW : BitVec 32}
    {s₀ : State} {g : Vector (BitVec 64) 31} {sp : BitVec 64}
    {fl : Option (BitVec 4)} {V : Bytes} {b : BitVec 64}
    (x : LdrhImmU.Fields) (d : BitVec (dbytes (LdrhImmU.dsz x) * 8))
    (mem : E.code pc w) (nextMem : E.code nextPC nextW) (hw : Continues w)
    (nr : IsaWitness.Release.Export.CardNoRetry.NonRaiserWord w = true)
    (hnext : pc + 4#64 = nextPC)
    (cf : classifyForm w = some LdrhImmU.form)
    (enc : LdrhImmU.encode x = w)
    (rt : x.Rt.toNat ≠ 31)
    (addr : baseOf g sp x.Rn + LdrhImmU.offset x = b)
    (hsp : stackOK sp x.Rn)
    (sz : Table.Width (dbytes (LdrhImmU.dsz x)))
    (read : ReadOK s₀ V b (dbytes (LdrhImmU.dsz x)) d) :
    Timed 1 E pc nextPC (atState s₀ g sp fl V)
      (atState s₀ (g.setIfInBounds x.Rt.toNat
        (loadVal (LdrhImmU.dsz x) (LdrhImmU.regsz x) false (Sail.BitVec.castWidth d))) sp fl V) :=
  contractOfLoadTimed good det mem nextMem hw hnext fun _ _ cur hSt =>
    ldrhNormal cur.ready x cf enc rt d (loadNormalView_of_atState cur hw nr hSt addr hsp sz read)

theorem stepLdurNormalTimed {E : Env} (good : E.Safe) (det : CodeDet E.code)
    {pc nextPC : BitVec 64} {w nextW : BitVec 32}
    {s₀ : State} {g : Vector (BitVec 64) 31} {sp : BitVec 64}
    {fl : Option (BitVec 4)} {V : Bytes} {b : BitVec 64}
    (x : Ldur.Fields) (d : BitVec (dbytes (Ldur.dsz x) * 8))
    (mem : E.code pc w) (nextMem : E.code nextPC nextW) (hw : Continues w)
    (nr : IsaWitness.Release.Export.CardNoRetry.NonRaiserWord w = true)
    (hnext : pc + 4#64 = nextPC)
    (cf : classifyForm w = some Ldur.form)
    (enc : Ldur.encode x = w)
    (rt : x.Rt.toNat ≠ 31)
    (addr : baseOf g sp x.Rn + Ldur.offset x = b)
    (hsp : stackOK sp x.Rn)
    (sz : Table.Width (dbytes (Ldur.dsz x)))
    (read : ReadOK s₀ V b (dbytes (Ldur.dsz x)) d) :
    Timed 1 E pc nextPC (atState s₀ g sp fl V)
      (atState s₀ (g.setIfInBounds x.Rt.toNat
        (loadVal (Ldur.dsz x) (Ldur.regsz x) false (Sail.BitVec.castWidth d))) sp fl V) :=
  contractOfLoadTimed good det mem nextMem hw hnext fun _ _ cur hSt =>
    ldurNormal cur.ready x cf enc rt cur.bt d (loadNormalView_of_atState cur hw nr hSt addr hsp sz read)

theorem stepOffsetLoadNormalTimed {E : Env} (good : E.Safe) (det : CodeDet E.code)
    {pc nextPC : BitVec 64} {w nextW : BitVec 32}
    {s₀ : State} {g : Vector (BitVec 64) 31} {sp : BitVec 64}
    {fl : Option (BitVec 4)} {V : Bytes} {b : BitVec 64}
    (j : OffsetRead) (d : BitVec (dbytes j.sz * 8))
    (mem : E.code pc w) (nextMem : E.code nextPC nextW) (hw : Continues w)
    (nr : IsaWitness.Release.Export.CardNoRetry.NonRaiserWord w = true)
    (hnext : pc + 4#64 = nextPC)
    (cf : classifyForm w = some j.form)
    (enc : j.data.encode j.x = w)
    (addr : baseOf g sp j.rn + j.off = b)
    (hsp : stackOK sp j.rn)
    (sz : Table.Width (dbytes j.sz))
    (read : ReadOK s₀ V b (dbytes j.sz) d) :
    Timed 1 E pc nextPC (atState s₀ g sp fl V)
      (atState s₀ (g.setIfInBounds j.rt.toNat
        (loadVal j.sz j.rs j.signed (Sail.BitVec.castWidth d))) sp fl V) :=
  contractOfLoadTimed good det mem nextMem hw hnext fun _ _ cur hSt =>
    loadOffsetNormal cur.ready j cf enc cur.bt d (loadNormalView_of_atState cur hw nr hSt addr hsp sz read)

/-- `LDRH` post-index (`LdrhImmPost`) at an address that need not be even. `stepLdrhPost` is the same with an even one. -/
theorem stepLdrhPostNormalTimed {E : Env} (good : E.Safe) (det : CodeDet E.code)
    {pc nextPC : BitVec 64} {w nextW : BitVec 32}
    {s₀ : State} {g : Vector (BitVec 64) 31} {sp : BitVec 64}
    {fl : Option (BitVec 4)} {V : Bytes} {b : BitVec 64}
    (x : LdrhImmPost.Fields) (d : BitVec (dbytes 16 * 8))
    (mem : E.code pc w) (nextMem : E.code nextPC nextW) (hw : Continues w)
    (nr : IsaWitness.Release.Export.CardNoRetry.NonRaiserWord w = true)
    (hnext : pc + 4#64 = nextPC)
    (cf : classifyForm w = some LdrhImmPost.form)
    (enc : LdrhImmPost.encode x = w)
    (hov : LdrhImmPost.overlap x = false)
    (addr : baseOf g sp x.Rn = b)
    (hsp : stackOK sp x.Rn)
    (sz : Table.Width (dbytes 16))
    (read : ReadOK s₀ V b (dbytes 16) d) :
    Timed 1 E pc nextPC (atState s₀ g sp fl V)
      (atState s₀
        (if x.Rn.toNat = 31 then g.setIfInBounds x.Rt.toNat
            (loadVal 16 32 false (Sail.BitVec.castWidth d))
         else (g.setIfInBounds x.Rt.toNat
            (loadVal 16 32 false (Sail.BitVec.castWidth d))).setIfInBounds
            x.Rn.toNat (b + LdrhImmPost.offset x))
        (if x.Rn.toNat = 31 then b + LdrhImmPost.offset x else sp) fl V) := by
  intro s hAt hSt
  obtain ⟨atPC, w', mem', cur'⟩ := hAt
  have heq : w' = w := det pc w' w mem' mem
  subst heq
  obtain ⟨t, _, _, r⟩ := loadWbNormal cur'.ready LdrhImmPost.data rfl cf x enc
    LdrhImmPost.form.seeIndex [4483, 4484, 4485] 4463 4464 16 32 false x.Rn x.Rt (LdrhImmPost.offset x) true true
    (IsaWitness.Release.Export.KitLoadPost.ldrhPost_shape x hov Rat) d (loadWbNormal_of_atState cur' hw nr hSt addr hsp sz read)
  have hp : t.regs._PC = nextPC := by rw [r.pc, atPC, hnext]
  obtain ⟨run, hAt'⟩ := stepNoWrite good mem nextMem atPC cur' hw r.cycle hp
    r.extra r.vec (fun q hq => r.frame q hq)
  refine ⟨t, .succ r.cycle (.zero _), run, hAt', hSt.1.trans run.walk, ?_, ?_,
    flagsMatch_of_eq hSt.2.2.2.1 r.flags.1 r.flags.2.1 r.flags.2.2.1 r.flags.2.2.2, ?_⟩
  · rw [r.gpr, hSt.2.1, baseVal_of_atState hSt, addr]
  · rw [r.sp, hSt.2.2.1, baseVal_of_atState hSt, addr]
  · intro q hq
    rw [IsaWitness.Release.Export.Walk.Site.el0ReadByte_seeReset, r.frame q hq.low]
    exact hSt.2.2.2.2 q hq

theorem stepLdrhPostNormal {E : Env} (good : E.Safe) (det : CodeDet E.code)
    {pc nextPC : BitVec 64} {w nextW : BitVec 32}
    {s₀ : State} {g : Vector (BitVec 64) 31} {sp : BitVec 64}
    {fl : Option (BitVec 4)} {V : Bytes} {b : BitVec 64}
    (x : LdrhImmPost.Fields) (d : BitVec (dbytes 16 * 8))
    (mem : E.code pc w) (nextMem : E.code nextPC nextW) (hw : Continues w)
    (nr : IsaWitness.Release.Export.CardNoRetry.NonRaiserWord w = true)
    (hnext : pc + 4#64 = nextPC)
    (cf : classifyForm w = some LdrhImmPost.form)
    (enc : LdrhImmPost.encode x = w)
    (hov : LdrhImmPost.overlap x = false)
    (addr : baseOf g sp x.Rn = b)
    (hsp : stackOK sp x.Rn)
    (sz : Table.Width (dbytes 16))
    (read : ReadOK s₀ V b (dbytes 16) d) :
    Contract E pc nextPC (atState s₀ g sp fl V)
      (atState s₀
        (if x.Rn.toNat = 31 then g.setIfInBounds x.Rt.toNat
            (loadVal 16 32 false (Sail.BitVec.castWidth d))
         else (g.setIfInBounds x.Rt.toNat
            (loadVal 16 32 false (Sail.BitVec.castWidth d))).setIfInBounds
            x.Rn.toNat (b + LdrhImmPost.offset x))
        (if x.Rn.toNat = 31 then b + LdrhImmPost.offset x else sp) fl V) :=
  Timed.forget (stepLdrhPostNormalTimed good det x d mem nextMem hw nr hnext cf enc hov addr hsp sz read)

end CertiFFI.Card.Walk.OpStep
end
end
