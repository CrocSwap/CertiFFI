/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Walk.Unscaled
public import IsaWitness.Release.Export.TwoRunOrdered
public import IsaWitness.Release.Export.TwoRunStepParts
public import CertiFFI.Card.Entry.CallSafety.LoadPost

@[expose] public noncomputable section
-- The frame proof follows Walk.Unscaled.loadOffset.
namespace CertiFFI.Card.Walk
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
open Forms.LoadStore KitLoad IsaWitness.Release.Export.KitLdpPost
open IsaWitness.Forms.Impl.LdstKit (dbytes loadVal)
open IsaWitness.Std.Mem.Store
open CertiFFI.Card.Walk.Site

open IsaWitness.Release.Export.TwoRunOrdered
open IsaWitness.Release.Export.TwoRunStepParts
open Forms.LoadStore.Ordered

theorem loadAcquire {s : State} {pc : BitVec 64} {w : BitVec 32} (r : Ready s pc w)
    (j : Acquire) (cf : classifyForm w = some j.form) (enc : j.data.encode j.x = w)
    (bt : BranchOk s) (d : BitVec (dbytes j.sz * 8))
    (g : LoadView s w j.form.seeIndex j.sz j.rn (0#64) d)
    :
    ∃ t, SailCycleV42 Rat s t ∧ t.regs.PSTATE.EL = 0#2 ∧
      LoadPost s t j.rt (loadVal j.sz j.rs false (Sail.BitVec.castWidth d)) := by
  obtain ⟨c, acc, F, B⟩ := r.start
  have H := B.H
  have hCL := IsaWitness.Export.C2.cfgAtControlLocal
  have hS4 := IsaWitness.Export.S4.s4_fetchInstr
  let see := j.form.seeIndex
  let sz := j.sz
  let rs := j.rs
  let off := (0#64)
  let val := loadVal sz rs false (Sail.BitVec.castWidth d)
  have site := siteLoadUB_of_view (inv := fullInventory) (hCL := hCL) (hS4 := hS4)
    w see sz j.rn off H bt g.sep g.sp g.size (fun i hi => (g.bytes i hi).symm ▸ rfl) g.normal g.low
  have bind := LineCert.loadBindsB_of_view_n fullInventory hCL hS4 H g.sep w see sz rs false
    j.rn off d g.aligned g.bytes
  let body := acquireBody j.rcpc sz rs j.rn j.rt
  have go : ∀ a, AtExec s w a → ∀ p, BtiShape see [] body p →
      ∃ b, p.run a = .ok () b ∧ Mid (Loaded s j.rt val) a b := by
    intro a hr p hp
    obtain ⟨hb, hsp, hc⟩ := site a hr
    obtain ⟨z, hz, ez, mz⟩ := btiShape_run _ _ _ _ hp a (fun t e => by
      unfold btiFault at hb ⊢
      rw [e]; exact hb)
    obtain ⟨st, D, est, mst, prefixRun⟩ :=
      acquirePrefix j.rcpc sz rs j.rn j.rt z (fun h => by rw [ez]; exact hsp h)
    have er := est.trans ez
    have em := mst.trans mz
    have aligned : isAligned (baseVal j.rn a.regs + off) (dbytes sz) = true := by
      obtain ⟨sf, draw, reach⟩ := hr
      have pv := IsaWitness.Std.SveV1.prefixView hS4 (reachFetchHyp H) reach
      rw [IsaWitness.Release.Export.KitLdpPost.baseVal_congr j.rn pv.2.2.1 pv.2.2.2.1]
      exact g.aligned
    have ready := acquireReady j.rcpc er (hc st D er em) aligned
    have idle : Register.SPESampleInFlight.get st.regs = false := by
      obtain ⟨_, _, scope, _⟩ := ready
      exact scope.noSPE
    obtain ⟨v, u, run, hv⟩ := plannedReadU_run ready
    have hu := bind a hr st u v er em hv
    obtain ⟨b, finish, hmem, hreg⟩ := acquireFinish sz rs j.rt v u (hv.1.symm ▸ idle)
    have hok : body.run z = .ok () b := by
      rw [prefixRun, ez, baseVal_see]
      unfold off at run
      rw [BitVec.add_zero] at run
      rw [IsaWitness.Release.Export.SvebM1b.run_call _ _ _ _ _ run]
      exact finish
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
      · rw [hreg, loadRegs_all]; rfl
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

namespace OpStep
open CertiFFI.Card.Interrupt CertiFFI.Card.Walk.Region

variable {E : Env} {pc nextPC : VA} {w nextW : BitVec 32} {scope : VA → Prop}
  {s₀ : State} {g : Vector (BitVec 64) 31} {sp : VA} {fl : Option (BitVec 4)} {V : Bytes}

theorem stepAcquireTimed (good : E.Safe) (det : CodeDet E.code)
    (j : Acquire) (d : BitVec (dbytes j.sz * 8))
    (mem : E.code pc w) (nextMem : E.code nextPC nextW) (hw : Continues w)
    (nr : IsaWitness.Release.Export.CardNoRetry.NonRaiserWord w = true)
    (hnext : pc + 4#64 = nextPC)
    (cf : classifyForm w = some j.form) (enc : j.data.encode j.x = w)
    (hsp : stackOK sp j.rn) (sz : Table.Width (dbytes j.sz))
    (span : SpanAt scope (baseOf g sp j.rn) (dbytes j.sz) (dbytes j.sz))
    (read : ReadOK s₀ V (baseOf g sp j.rn) (dbytes j.sz) d) :
    Timed 1 E pc nextPC (atState s₀ g sp fl V)
      (atState s₀ (g.setIfInBounds j.rt.toNat
        (loadVal j.sz j.rs false (Sail.BitVec.castWidth d))) sp fl V) :=
  contractOfLoadTimed good det mem nextMem hw hnext fun _ _ cur hSt =>
    loadAcquire cur.ready j cf enc cur.bt d (loadView_of_atState cur hw nr hSt
      (BitVec.add_zero _) hsp sz read (by unfold isAligned; exact beq_iff_eq.mpr span.aligned))

theorem stepLdarTimed (good : E.Safe) (det : CodeDet E.code)
    (x : LDAR.Fields) (d : BitVec (dbytes (LDAR.dsz x) * 8))
    (mem : E.code pc w) (nextMem : E.code nextPC nextW) (hw : Continues w)
    (nr : IsaWitness.Release.Export.CardNoRetry.NonRaiserWord w = true)
    (hnext : pc + 4#64 = nextPC)
    (cf : classifyForm w = some LDAR.form) (enc : LDAR.encode x = w)
    (hsp : stackOK sp x.Rn)
    (span : SpanAt scope (baseOf g sp x.Rn) (dbytes (LDAR.dsz x)) (dbytes (LDAR.dsz x)))
    (read : ReadOK s₀ V (baseOf g sp x.Rn) (dbytes (LDAR.dsz x)) d) :
    Timed 1 E pc nextPC (atState s₀ g sp fl V)
      (atState s₀ (g.setIfInBounds x.Rt.toNat
        (loadVal (LDAR.dsz x) (LDAR.dsz x) false (Sail.BitVec.castWidth d))) sp fl V) := by
  have sz : Table.Width (dbytes (LDAR.dsz x)) := by
    unfold LDAR.dsz
    split <;> unfold Table.Width <;> decide +kernel
  exact stepAcquireTimed good det (.ldar x) d mem nextMem hw nr hnext cf enc hsp sz span read

theorem stepLdaprTimed (good : E.Safe) (det : CodeDet E.code)
    (x : LDAPR.Fields) (d : BitVec (dbytes (LDAPR.dsz x) * 8))
    (mem : E.code pc w) (nextMem : E.code nextPC nextW) (hw : Continues w)
    (nr : IsaWitness.Release.Export.CardNoRetry.NonRaiserWord w = true)
    (hnext : pc + 4#64 = nextPC)
    (cf : classifyForm w = some LDAPR.form) (enc : LDAPR.encode x = w)
    (hsp : stackOK sp x.Rn)
    (span : SpanAt scope (baseOf g sp x.Rn) (dbytes (LDAPR.dsz x)) (dbytes (LDAPR.dsz x)))
    (read : ReadOK s₀ V (baseOf g sp x.Rn) (dbytes (LDAPR.dsz x)) d) :
    Timed 1 E pc nextPC (atState s₀ g sp fl V)
      (atState s₀ (g.setIfInBounds x.Rt.toNat
        (loadVal (LDAPR.dsz x) (LDAPR.dsz x) false (Sail.BitVec.castWidth d))) sp fl V) := by
  have sz : Table.Width (dbytes (LDAPR.dsz x)) := by
    unfold LDAPR.dsz
    split <;> unfold Table.Width <;> decide +kernel
  exact stepAcquireTimed good det (.ldapr x) d mem nextMem hw nr hnext cf enc hsp sz span read

theorem stepLdarhTimed (good : E.Safe) (det : CodeDet E.code)
    (x : LDARH.Fields) (d : BitVec (dbytes 16 * 8))
    (mem : E.code pc w) (nextMem : E.code nextPC nextW) (hw : Continues w)
    (nr : IsaWitness.Release.Export.CardNoRetry.NonRaiserWord w = true)
    (hnext : pc + 4#64 = nextPC)
    (cf : classifyForm w = some LDARH.form) (enc : LDARH.encode x = w)
    (hsp : stackOK sp x.Rn)
    (span : SpanAt scope (baseOf g sp x.Rn) (dbytes 16) (dbytes 16))
    (read : ReadOK s₀ V (baseOf g sp x.Rn) (dbytes 16) d) :
    Timed 1 E pc nextPC (atState s₀ g sp fl V)
      (atState s₀ (g.setIfInBounds x.Rt.toNat
        (loadVal 16 32 false (Sail.BitVec.castWidth d))) sp fl V) := by
  have sz : Table.Width (dbytes 16) := by
    unfold Table.Width
    decide +kernel
  exact stepAcquireTimed good det (.ldarh x) d mem nextMem hw nr hnext cf enc hsp sz span read

theorem stepLdarbTimed (good : E.Safe) (det : CodeDet E.code)
    (x : LDARB.Fields) (d : BitVec (dbytes 8 * 8))
    (mem : E.code pc w) (nextMem : E.code nextPC nextW) (hw : Continues w)
    (nr : IsaWitness.Release.Export.CardNoRetry.NonRaiserWord w = true)
    (hnext : pc + 4#64 = nextPC)
    (cf : classifyForm w = some LDARB.form) (enc : LDARB.encode x = w)
    (hsp : stackOK sp x.Rn)
    (span : SpanAt scope (baseOf g sp x.Rn) (dbytes 8) (dbytes 8))
    (read : ReadOK s₀ V (baseOf g sp x.Rn) (dbytes 8) d) :
    Timed 1 E pc nextPC (atState s₀ g sp fl V)
      (atState s₀ (g.setIfInBounds x.Rt.toNat
        (loadVal 8 32 false (Sail.BitVec.castWidth d))) sp fl V) := by
  have sz : Table.Width (dbytes 8) := by
    unfold Table.Width
    decide +kernel
  exact stepAcquireTimed good det (.ldarb x) d mem nextMem hw nr hnext cf enc hsp sz span read

end OpStep

open IsaWitness.Release.Export.KitStore (storeVAB storeData_congr)
open IsaWitness.Forms.Impl.LdstKit (storeData orderedStoreProg)
open IsaWitness.Release.Export.SvebM1b (gpr_of_endAgree gpr_of_projRegs)

/-- Release store. The frame follows Walk.UnscaledStore. -/
theorem storeRelease {s : State} {pc : VA} {w : BitVec 32} (r : Ready s pc w)
    {f : Form} (D : FormData f) (hdata : IsaWitness.Forms.Export.Inventory.fullData f = some D)
    (cf : classifyForm w = some f) (x : D.Fields) (enc : D.encode x = w)
    (sz : Nat) (Rn Rt : BitVec 5)
    (shape : ∀ k ∈ D.cases, BtiShape f.seeIndex [] (orderedStoreProg sz false Rn Rt 0) (k.prog Rat x))
    (g : WriteGuard s w Rn (storeVAB Rn 0 s.regs) (dbytes sz)) :
    ∃ t, SailCycleV42 Rat s t ∧ t.regs.PSTATE.EL = 0#2 ∧
      WritePost s t (storeVAB Rn 0 s.regs) (dbytes sz)
        (Sail.BitVec.castWidth (storeData sz Rt s.regs)) := by
  obtain ⟨_, _, _, B⟩ := r.start
  have H := B.H
  have hCL := IsaWitness.Export.C2.cfgAtControlLocal
  have hS4 := IsaWitness.Export.S4.s4_fetchInstr
  let va := storeVAB Rn 0 s.regs
  let dat : BitVec (dbytes sz * 8) := Sail.BitVec.castWidth (storeData sz Rt s.regs)
  have site := siteStoreUB_of_view (inv := fullInventory) (hCL := hCL) (hS4 := hS4)
    w f.seeIndex sz Rn 0 H g.bt g.sep g.sp g.wr g.al g.size g.low
  have go : ∀ a, AtExec s w a → ∀ p, BtiShape f.seeIndex [] (orderedStoreProg sz false Rn Rt 0) p →
      ∃ b, p.run a = .ok () b ∧ Mid (Stored s va (dbytes sz) dat) a b := by
    intro a hr p hp
    obtain ⟨hb, hsp, -⟩ := site a hr
    obtain ⟨u, hu, eu, mu⟩ := btiShape_run _ _ _ _ hp a (fun t e => by
      unfold btiFault at hb ⊢
      rw [e]; exact hb)
    obtain ⟨sf, draw, reach⟩ := hr
    obtain ⟨-, -, hg⟩ := site_view hCL hS4 H reach g.sep (st := u) eu mu
    have hspu : u.regs.SP_EL0 = (seeReset s).regs.SP_EL0 := by
      rw [eu]
      exact (IsaWitness.Std.SveV1.prefixView hS4 (reachFetchHyp H) reach).2.2.2.1
    have addr : baseVal Rn u.regs = va := by
      change _ = baseVal Rn s.regs + 0#64
      rw [BitVec.add_zero]
      exact baseVal_congr Rn hg hspu
    have value : storeData sz Rt u.regs = storeData sz Rt s.regs := storeData_congr sz Rt hg
    obtain ⟨st, desc, est, mst, prefixRun⟩ := releasePrefix sz Rn Rt u (fun h => by rw [eu]; exact hsp h)
    haveI : IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.StorePair.Facts :=
      IsaWitness.ModelIface.Step.StepFacts.Arch_ArchFacts_Memory_Internal_StorePair_Facts
    have ready := WriteReadyViewAF.store_writeReady_af hCL hS4 H reach (est.trans eu)
      (mst.trans mu) g.wr g.al g.size (pair := false)
      (fun h => absurd h (by decide)) g.low (Rn.toNat != 31) desc
    obtain ⟨b, run, post⟩ := releasePost ready g.al dat
    change (Call.mem (.write va (dbytes sz) (releaseAcc (Rn.toNat != 31) desc st.regs) dat)).run st = .ok () b at run
    have idle : Register.SPESampleInFlight.get b.regs = false := by
      obtain ⟨_, _, sc, _⟩ := ready
      rw [post.1]
      exact sc.noSPE
    have eq := post.1.trans (est.trans eu)
    refine ⟨b, hu.trans (prefixRun.trans ?_), ?_⟩
    · rw [addr, value, IsaWitness.Release.Export.SvebM1b.run_call _ _ _ _ _ run]
      simp only [IsaWitness.Forms.Impl.LdstKit.speExtendedTail, IsaWitness.Std.Prog.run_test,
        idle, Bool.false_eq_true, ↓reduceIte, IsaWitness.Std.Prog.run_done]
    · constructor
      · rw [eq]; rfl
      · rw [eq]; rfl
      · rw [eq]; rfl
      · refine ⟨?_, ?_, fun t hmt hcfg => ?_⟩
        · rw [eq]; exact ⟨userKept_see _ _, extraKept_see _ _⟩
        · rw [eq]; rfl
        · exact Step.bytes_of_store hCL hS4 H reach g.sep (est.trans eu) (mst.trans mu)
            post g.na hmt.symm hcfg
  obtain ⟨t, cyc, a, b, f, post⟩ := straight r g.nr g.av D hdata cf x enc _ shape
    (Stored s va (dbytes sz) dat) go
  have hk := IsaWitness.Release.Export.KitBranch.userKeptV1_cycle f.proj f.ps r.el post.kept f.agree
  have hg : a.regs.gpr = s.regs.gpr := gpr_of_projRegs f.proj
  have hgb : t.regs.gpr = s.regs.gpr := by rw [gpr_of_endAgree f.agree, post.gpr, hg]
  obtain ⟨fr, rb⟩ := post.post t f.mem.symm f.cfg
  exact ⟨t, cyc.1, cyc.2.2.2, cyc, logged cyc.1, hk, f.pc, hgb, fr, rb⟩

namespace OpStep
open CertiFFI.Card.Interrupt CertiFFI.Card.Walk.Region
variable {E : Env} {pc nextPC : VA} {w nextW : BitVec 32} {scope : VA → Prop}
  {s₀ : State} {g : Vector (BitVec 64) 31} {sp : VA} {fl : Option (BitVec 4)} {V : Bytes}

theorem stepStlrTimed (good : E.Safe) (det : CodeDet E.code)
    (x : STLR.Fields)
    (mem : E.code pc w) (nextMem : E.code nextPC nextW) (hw : Continues w)
    (nr : IsaWitness.Release.Export.CardNoRetry.NonRaiserWord w = true)
    (hnext : pc + 4#64 = nextPC)
    (cf : classifyForm w = some STLR.form) (enc : STLR.encode x = w)
    (hsp : stackOK sp x.Rn)
    (span : SpanAt scope (baseOf g sp x.Rn) (dbytes (STLR.dsz x)) (dbytes (STLR.dsz x)))
    (wr : WriteNormalOK E s₀ (baseOf g sp x.Rn) (dbytes (STLR.dsz x))) :
    Timed 1 E pc nextPC (atState s₀ g sp fl V)
      (atState s₀ g sp fl (patch V (baseOf g sp x.Rn) (dbytes (STLR.dsz x))
        (fun j => (Sail.BitVec.castWidth (m := dbytes (STLR.dsz x) * 8)
          (storeData (STLR.dsz x) x.Rt (IsaWitness.Release.Export.KitL1.onGpr g))).extractLsb' (8 * j) 8))) := by
  have sz : Table.Width (dbytes (STLR.dsz x)) := by
    unfold STLR.dsz
    split <;> unfold Table.Width <;> decide +kernel
  refine contractOfStoreTimed good det mem nextMem hw hnext wr.access.low wr.inW ?_
  intro s _ cur hSt
  have hva : storeVAB x.Rn 0 s.regs = baseOf g sp x.Rn := by
    change baseVal x.Rn s.regs + 0#64 = _
    rw [baseVal_of_atState hSt, BitVec.add_zero]
  obtain ⟨t, hc, hel, wp⟩ := storeRelease cur.ready STLR.data rfl cf x enc (STLR.dsz x) x.Rn x.Rt
    (IsaWitness.Release.Export.SvebM1b.btiCases_shapeG STLR.execSpec _ [] x _ (stlr_program x) Rat)
    (writeGuard_of_atState cur hw nr hSt hva hsp sz wr.access (beq_iff_eq.mpr span.aligned))
  rw [hva, storeData_of_atState hSt] at wp
  exact ⟨t, hc, hel, wp⟩

theorem stepStlrhTimed (good : E.Safe) (det : CodeDet E.code)
    (x : STLRH.Fields)
    (mem : E.code pc w) (nextMem : E.code nextPC nextW) (hw : Continues w)
    (nr : IsaWitness.Release.Export.CardNoRetry.NonRaiserWord w = true)
    (hnext : pc + 4#64 = nextPC)
    (cf : classifyForm w = some STLRH.form) (enc : STLRH.encode x = w)
    (hsp : stackOK sp x.Rn)
    (span : SpanAt scope (baseOf g sp x.Rn) (dbytes 16) (dbytes 16))
    (wr : WriteNormalOK E s₀ (baseOf g sp x.Rn) (dbytes 16)) :
    Timed 1 E pc nextPC (atState s₀ g sp fl V)
      (atState s₀ g sp fl (patch V (baseOf g sp x.Rn) (dbytes 16)
        (fun j => (Sail.BitVec.castWidth (m := dbytes 16 * 8)
          (storeData 16 x.Rt (IsaWitness.Release.Export.KitL1.onGpr g))).extractLsb' (8 * j) 8))) := by
  have sz : Table.Width (dbytes 16) := by
    unfold Table.Width
    decide +kernel
  refine contractOfStoreTimed good det mem nextMem hw hnext wr.access.low wr.inW ?_
  intro s _ cur hSt
  have hva : storeVAB x.Rn 0 s.regs = baseOf g sp x.Rn := by
    change baseVal x.Rn s.regs + 0#64 = _
    rw [baseVal_of_atState hSt, BitVec.add_zero]
  obtain ⟨t, hc, hel, wp⟩ := storeRelease cur.ready STLRH.data rfl cf x enc 16 x.Rn x.Rt
    (IsaWitness.Release.Export.SvebM1b.btiCases_shapeG STLRH.execSpec _ [] x _ (stlrh_program x) Rat)
    (writeGuard_of_atState cur hw nr hSt hva hsp sz wr.access (beq_iff_eq.mpr span.aligned))
  rw [hva, storeData_of_atState hSt] at wp
  exact ⟨t, hc, hel, wp⟩

theorem stepStlrbTimed (good : E.Safe) (det : CodeDet E.code)
    (x : STLRB.Fields)
    (mem : E.code pc w) (nextMem : E.code nextPC nextW) (hw : Continues w)
    (nr : IsaWitness.Release.Export.CardNoRetry.NonRaiserWord w = true)
    (hnext : pc + 4#64 = nextPC)
    (cf : classifyForm w = some STLRB.form) (enc : STLRB.encode x = w)
    (hsp : stackOK sp x.Rn)
    (span : SpanAt scope (baseOf g sp x.Rn) (dbytes 8) (dbytes 8))
    (wr : WriteNormalOK E s₀ (baseOf g sp x.Rn) (dbytes 8)) :
    Timed 1 E pc nextPC (atState s₀ g sp fl V)
      (atState s₀ g sp fl (patch V (baseOf g sp x.Rn) (dbytes 8)
        (fun j => (Sail.BitVec.castWidth (m := dbytes 8 * 8)
          (storeData 8 x.Rt (IsaWitness.Release.Export.KitL1.onGpr g))).extractLsb' (8 * j) 8))) := by
  have sz : Table.Width (dbytes 8) := by
    unfold Table.Width
    decide +kernel
  refine contractOfStoreTimed good det mem nextMem hw hnext wr.access.low wr.inW ?_
  intro s _ cur hSt
  have hva : storeVAB x.Rn 0 s.regs = baseOf g sp x.Rn := by
    change baseVal x.Rn s.regs + 0#64 = _
    rw [baseVal_of_atState hSt, BitVec.add_zero]
  obtain ⟨t, hc, hel, wp⟩ := storeRelease cur.ready STLRB.data rfl cf x enc 8 x.Rn x.Rt
    (IsaWitness.Release.Export.SvebM1b.btiCases_shapeG STLRB.execSpec _ [] x _ (stlrb_program x) Rat)
    (writeGuard_of_atState cur hw nr hSt hva hsp sz wr.access (beq_iff_eq.mpr span.aligned))
  rw [hva, storeData_of_atState hSt] at wp
  exact ⟨t, hc, hel, wp⟩

end OpStep

namespace OpStep
open CertiFFI.Card.Walk.Region
variable {E : Env} {pc nextPC : VA} {w nextW : BitVec 32}
  {s₀ : State} {g : Vector (BitVec 64) 31} {sp : VA} {fl : Option (BitVec 4)} {V : Bytes}

open IsaWitness.Release.Export.SvebM1b (UserKeptV1 site_mem userKept_of_ambient
  extraKept_of_ambient gpr_of_ambient)

theorem stepBarrierTimed (good : E.Safe) (det : CodeDet E.code)
    (mem : E.code pc w) (nextMem : E.code nextPC nextW) (hw : Continues w)
    (nr : IsaWitness.Release.Export.CardNoRetry.NonRaiserWord w = true)
    (hnext : pc + 4#64 = nextPC)
    {f : Form} (D : FormData f) (hdata : IsaWitness.Forms.Export.Inventory.fullData f = some D)
    (cf : classifyForm w = some f) (x : D.Fields) (enc : D.encode x = w)
    (ks : List Nat) (body : Prog)
    (shape : ∀ k ∈ D.cases, BtiShape f.seeIndex ks body (k.prog Rat x))
    (exec : ∀ s a u : State, Ready s pc w → AtExec s w a →
       u.regs = Register.SEE.set f.seeIndex a.regs →
       ∃ b, body.run u = .ok () b ∧ Mid (fun a b => barrierEnd a u b) a b) :
    Timed 1 E pc nextPC (atState s₀ g sp fl V) (atState s₀ g sp fl V) := by
  -- The load frame with a discarded result preserves every general register.
  have discard (r : Vector (BitVec 64) 31) : r.setIfInBounds (31#5).toNat 0 = r := by
    simp [Vector.setIfInBounds, Array.setIfInBounds]
  refine Eq.mp (congrArg (fun r => Timed 1 E pc nextPC (atState s₀ g sp fl V) (atState s₀ r sp fl V)) (discard g)) ?_
  refine contractOfLoadTimed good det mem nextMem hw hnext ?_
  intro s _ cur _
  have guard := regGuardOf cur hw nr
  obtain ⟨_, _, _, B⟩ := cur.ready.start
  have go : ∀ a, AtExec s w a → ∀ p, BtiShape f.seeIndex ks body p →
      ∃ b, p.run a = .ok () b ∧ Mid (Loaded s 31 0) a b := by
    intro a hr p hp
    obtain ⟨sf, draw, reach⟩ := hr
    have hb := IsaWitness.Release.Export.SvebM1b.site_bti IsaWitness.Export.S4.s4_fetchInstr
      f.seeIndex B.H reach guard.bt
    obtain ⟨u, hu, eu, mu⟩ := btiShape_run _ _ _ _ hp a (fun t e => by
      unfold btiFault at hb ⊢
      rw [e]; exact hb)
    obtain ⟨b, run, hp, hb', ps, mb, hg, hk⟩ := exec s a u cur.ready ⟨sf, draw, reach⟩ eu
    refine ⟨b, hu.trans run, hp, hb', ps, hk, ?_, ?_⟩
    · exact hg.trans (discard a.regs.gpr).symm
    · have sv := site_view IsaWitness.Export.C2.cfgAtControlLocal IsaWitness.Export.S4.s4_fetchInstr
        B.H reach guard.sep eu mu
      obtain ⟨-, cfg, -⟩ := IsaWitness.Std.SveV1.fetchTaken IsaWitness.Export.C2.cfgAtControlLocal
        IsaWitness.Export.S4.s4_fetchInstr (reachFetchHyp B.H) reach
      refine ⟨u, mb, fun q _ => sv.1 q, fun q => ?_⟩
      exact ((IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchTransport.Facts.cfgAt_regs_only
        { a with regs := Register.SEE.set f.seeIndex a.regs } u q eu).trans
        (IsaWitness.ModelIface.Step.S3Undef.Facts.see_cfgAt a _ q)).trans (cfg q)
  obtain ⟨t, cyc, a, b, frame, post⟩ := straight cur.ready nr guard.av D hdata cf x enc _ shape
    (Loaded s 31 0) go
  exact ⟨t, cyc.1, cyc.2.2.2, post.finish frame cyc cur.ready.el⟩

theorem stepDmbTimed (good : E.Safe) (det : CodeDet E.code) (x : Forms.System.Dmb.Fields)
    (mem : E.code pc w) (nextMem : E.code nextPC nextW) (hw : Continues w)
    (nr : IsaWitness.Release.Export.CardNoRetry.NonRaiserWord w = true)
    (hnext : pc + 4#64 = nextPC)
    (cf : classifyForm w = some Forms.System.Dmb.form) (enc : Forms.System.Dmb.encode x = w) :
    Timed 1 E pc nextPC (atState s₀ g sp fl V) (atState s₀ g sp fl V) :=
  stepBarrierTimed good det mem nextMem hw nr hnext Forms.System.Dmb.data rfl cf x enc
    [4096,4097] _ (IsaWitness.Release.Export.SvebM1b.btiCases_shapeG
      (Forms.System.callBody Forms.System.Dmb.operation) _ _ x _ rfl Rat)
    (fun _ _ u _ _ eu => by
      obtain ⟨b, run, eb, mb⟩ := dmb_run x u
      have eq := eb.trans eu
      refine ⟨b, run, ?_, ?_, ?_, mb, ?_, ?_⟩
      · rw [eq]; rfl
      · rw [eq]; rfl
      · rw [eq]; rfl
      · rw [eq]; rfl
      · rw [eq]; exact ⟨userKept_see _ _, extraKept_see _ _⟩)

set_option maxHeartbeats 200000 in
theorem stepIsbTimed (good : E.Safe) (det : CodeDet E.code) (x : Forms.System.Isb.Fields)
    (mem : E.code pc w) (nextMem : E.code nextPC nextW) (hw : Continues w)
    (nr : IsaWitness.Release.Export.CardNoRetry.NonRaiserWord w = true)
    (hnext : pc + 4#64 = nextPC)
    (cf : classifyForm w = some Forms.System.Isb.form) (enc : Forms.System.Isb.encode x = w) :
    Timed 1 E pc nextPC (atState s₀ g sp fl V) (atState s₀ g sp fl V) := by
  refine stepBarrierTimed good det mem nextMem hw nr hnext Forms.System.Isb.data rfl cf x enc
    [] _ (IsaWitness.Release.Export.SvebM1b.btiCases_shapeG
      Forms.System.Isb.exec _ _ x _ (isb_program x) Rat) ?_
  rintro s a u ready ⟨sf,draw,reach⟩ eu
  obtain ⟨_, _, _, B⟩ := ready.start
  obtain ⟨_, _, inv, _, _⟩ := site_mem Forms.System.Isb.form.seeIndex B.H reach
  let K := fun b => StepReady b ∧ Mid (fun a b => barrierEnd a u b) a b
  have start : ∀ b : State, b.regs = u.regs → b.mem = u.mem → K b := by
    intro b eb mb
    have eq := eb.trans eu
    refine ⟨CycleReads.stepReady_same_regs (s := { a with regs := Register.SEE.set Forms.System.Isb.form.seeIndex a.regs }) eq inv.1.1.1.1, ?_, ?_, ?_, mb, ?_, ?_⟩
    · rw [eq]; rfl
    · rw [eq]; rfl
    · rw [eq]; rfl
    · rw [eq]; rfl
    · rw [eq]; exact ⟨userKept_see _ _, extraKept_see _ _⟩
  have preserve : ∀ b op, K b → ∃ t, (Call.profile op).run b = .ok () t ∧ K t := by
    rintro b op ⟨hs, pc', bt, ps, mb, hg, hk⟩
    obtain ⟨t, run, mt, tags, events, _, rest⟩ :=
      IsaWitness.ModelIface.Arch.S3ProfileOff.Facts.profileOff b op hs.off hs.user
    have dbg := IsaWitness.ModelIface.Arch.S3ProfileOff.Facts.call_profile_readinessDebug_of_off hs.off op run
    obtain ⟨ep, eb⟩ := IsaWitness.Release.Export.KitBranch.pc_bt_of_ambient rest
    have es : t.regs.PSTATE = b.regs.PSTATE := ambientPs rest
    exact ⟨t, run, CycleExecuteFrames.stepReady_of_quiet hs mt tags events rest dbg,
      ep.trans pc', eb.trans bt, es.trans ps, mt.trans mb, (gpr_of_ambient rest).trans hg,
      userKeptV1_trans hk ⟨userKept_of_ambient rest, extraKept_of_ambient rest⟩⟩
  obtain ⟨b, run, _, post⟩ := isb_run u K start preserve
  exact ⟨b, run, post⟩

end OpStep

open IsaWitness.Release.Export.S3RebuildCfg (rebuildAvoid)
open IsaWitness.Release.Export.SvebM1b (btLocs eretTop formAvoidsOkPL_of_checkL form_mem_filter writesOkL)
open IsaWitness.Release.Export.Walk (candidates)
open IsaWitness.Release.Export.CycleKeepsUserSplitPL (userPcall)
open IsaWitness.Release.Export.CycleKeepsUserSplitPT (callOkUnder_scallPT hk_exc)
open IsaWitness.Release.Export.ExcCallOk (ExcCtx excCallOk_bti excCtx_of)
open IsaWitness.Release.Export.GcsCallsPT (profilePT_user)
open IsaWitness.Release.Export.ProfileCallOk (profileWs)

/-- The public pathCalls list omits the barrier call. Check its frame here. -/
def barrierOk (w : BitVec 32) : Bool :=
  writesOkL (rebuildAvoid ++ btLocs) w &&
  ((candidates w).all fun f =>
    match fullInventory f with
    | none => true
    | some W => W.effects.calls.all fun k =>
        decide (k ∈ [CallKind.branchTargetException, .profile, .barrier])) &&
  decide (w.extractLsb' 12 20 ≠ eretTop)

theorem barrierContinues {w : BitVec 32} (h : barrierOk w = true) : Continues w := by
  simp only [barrierOk, Bool.and_eq_true, decide_eq_true_eq] at h
  refine ⟨formAvoidsOkPL_of_checkL h.1.1 ?_, h.2⟩
  intro d hd k hk
  have hc := List.all_eq_true.mp h.1.2 d.form (form_mem_filter hd)
  rw [d.inInv] at hc
  have kinds : k ∈ [CallKind.branchTargetException, .profile, .barrier] :=
    of_decide_eq_true (List.all_eq_true.mp hc k hk)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at kinds
  rcases kinds with rfl | rfl | rfl
  · have ctx : ∀ s, userPcall s → ExcCtx s :=
      fun _ h => excCtx_of h.2.2.1 h.2.2.2.1 h.2.2.2.2.1
    exact ⟨[], .inr (callOkUnder_scallPT (hk_exc rfl) (excCallOk_bti _ _ ctx)), by simp⟩
  · have safe : ∀ y ∈ profileWs, ∀ l ∈ rebuildAvoid ++ btLocs, y.overlaps l = false :=
      by decide +kernel
    exact ⟨_, .inr profilePT_user, safe⟩
  · exact ⟨[], .inl barrierFrame, by simp⟩

end CertiFFI.Card.Walk
end
