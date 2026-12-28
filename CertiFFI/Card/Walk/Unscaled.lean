/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.TwoRunWalkUnscaled
public import IsaWitness.Release.Export.KitBranchFrame
import CertiFFI.Card.Bridge.Release.Export.UserSveReached
public import CertiFFI.Card.Walk.Straight
public import CertiFFI.Card.Walk.Site.Sites2
public import CertiFFI.Card.Walk.Site.Store
public import CertiFFI.Card.Walk.Site.Load
public import CertiFFI.Card.Walk.Site.PairCycle
public import CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Step.CycleHop
public import CertiFFI.Card.Rules.Release.Export.LineCert.LdpStp
public import CertiFFI.Card.Rules.Release.Export.LineCert.Rebuild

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

structure Loaded (s : State) (rt : BitVec 5) (val : BitVec 64) (a b : State) : Prop where
  kept : UserKeptV1 a.regs b.regs
  gpr : b.regs.gpr = a.regs.gpr.setIfInBounds rt.toNat val
  read : ∃ u, b.mem = u.mem ∧
    (∀ q : BitVec 64, q.getLsbD 55 = false → el0ReadByte? u q = el0ReadByte? (seeReset s) q) ∧
    ∀ q, cfgAt u q = cfgAt (seeReset s) q

theorem Loaded.finish {s t a b : State} {w : BitVec 32} {rt : BitVec 5} {val : BitVec 64}
    (l : Loaded s rt val a b) (f : Frame s t w a b)
    (cyc : UserCycle Rat fullInventory s t) (el : s.regs.PSTATE.EL = 0#2) :
    LoadPost s t rt val := by
  have hk := IsaWitness.Release.Export.KitBranch.userKeptV1_cycle f.proj f.ps el l.kept f.agree
  have hg : a.regs.gpr = s.regs.gpr := gpr_of_projRegs f.proj
  refine ⟨cyc, logged cyc.1, hk, f.pc, ?_, ?_, ?_⟩
  · rw [gpr_of_endAgree f.agree, l.gpr, hg]
  · exact f.flags
  · obtain ⟨u, hm, fr, cfg⟩ := l.read
    intro q hq
    rw [IsaWitness.Cycle.Proof.User.Translation.el0ReadByte_of_cfg
      (fun q => (f.cfg q).trans (cfg q).symm) (f.mem.trans hm) q]
    exact fr q hq

/-- A scalar read at an immediate offset without writeback. The tag check
depends on the base register. The result may be discarded at Rt = 31. -/
structure OffsetRead where
  form : Form
  data : FormData form
  hdata : IsaWitness.Forms.Export.Inventory.fullData form = some data
  x : data.Fields
  sz : Nat
  rs : Nat
  signed : Bool
  rn : BitVec 5
  rt : BitVec 5
  off : BitVec 64
  start : Nat
  ks : List Nat
  shape : ∀ k ∈ data.cases, BtiShape form.seeIndex ks
    (IsaWitness.Forms.Impl.LdstKit.loadProg start (start + 1) sz rs signed rn rt off
      false false false (rn.toNat != 31)) (k.prog Rat x)

def OffsetRead.ldrsbU (x : LdrsbImmU.Fields) : OffsetRead :=
  ⟨LdrsbImmU.form, LdrsbImmU.data, rfl, x, LdrsbImmU.dsz x, LdrsbImmU.regsz x, true,
    x.Rn, x.Rt, LdrsbImmU.offset x, 4463, [4498, 4499, 4500], by
      intro c hc
      rcases List.mem_cons.mp hc with rfl | h
      · exact ⟨false, rfl⟩
      · rcases List.mem_cons.mp h with rfl | h
        · exact ⟨true, rfl⟩
        · cases h⟩

def OffsetRead.ldrshU (x : LdrshImmU.Fields) : OffsetRead :=
  ⟨LdrshImmU.form, LdrshImmU.data, rfl, x, LdrshImmU.dsz x, LdrshImmU.regsz x, true,
    x.Rn, x.Rt, LdrshImmU.offset x, 4463, [4507, 4508, 4509], by
      intro c hc
      rcases List.mem_cons.mp hc with rfl | h
      · exact ⟨false, rfl⟩
      · rcases List.mem_cons.mp h with rfl | h
        · exact ⟨true, rfl⟩
        · cases h⟩

def OffsetRead.ldrswU (x : LdrswImmU.Fields) : OffsetRead :=
  ⟨LdrswImmU.form, LdrswImmU.data, rfl, x, LdrswImmU.dsz x, LdrswImmU.regsz x, true,
    x.Rn, x.Rt, LdrswImmU.offset x, 4463, [4516, 4517, 4518], by
      intro c hc
      rcases List.mem_cons.mp hc with rfl | h
      · exact ⟨false, rfl⟩
      · rcases List.mem_cons.mp h with rfl | h
        · exact ⟨true, rfl⟩
        · cases h⟩

def OffsetRead.ldurb (x : Ldurb.Fields) : OffsetRead :=
  ⟨Ldurb.form, Ldurb.data, rfl, x, Ldurb.dsz x, Ldurb.regsz x, false,
    x.Rn, x.Rt, Ldurb.offset x, 4614, [4619, 4620, 4621], by
      intro c hc
      rcases List.mem_cons.mp hc with rfl | h
      · exact ⟨false, rfl⟩
      · rcases List.mem_cons.mp h with rfl | h
        · exact ⟨true, rfl⟩
        · cases h⟩

def OffsetRead.ldurh (x : Ldurh.Fields) : OffsetRead :=
  ⟨Ldurh.form, Ldurh.data, rfl, x, Ldurh.dsz x, Ldurh.regsz x, false,
    x.Rn, x.Rt, Ldurh.offset x, 4614, [4622, 4623, 4624], by
      intro c hc
      rcases List.mem_cons.mp hc with rfl | h
      · exact ⟨false, rfl⟩
      · rcases List.mem_cons.mp h with rfl | h
        · exact ⟨true, rfl⟩
        · cases h⟩

def OffsetRead.ldursb (x : Ldursb.Fields) : OffsetRead :=
  ⟨Ldursb.form, Ldursb.data, rfl, x, Ldursb.dsz x, Ldursb.regsz x, true,
    x.Rn, x.Rt, Ldursb.offset x, 4614, [4625, 4626, 4627], by
      intro c hc
      rcases List.mem_cons.mp hc with rfl | h
      · exact ⟨false, rfl⟩
      · rcases List.mem_cons.mp h with rfl | h
        · exact ⟨true, rfl⟩
        · cases h⟩

def OffsetRead.ldursh (x : Ldursh.Fields) : OffsetRead :=
  ⟨Ldursh.form, Ldursh.data, rfl, x, Ldursh.dsz x, Ldursh.regsz x, true,
    x.Rn, x.Rt, Ldursh.offset x, 4614, [4628, 4629, 4630], by
      intro c hc
      rcases List.mem_cons.mp hc with rfl | h
      · exact ⟨false, rfl⟩
      · rcases List.mem_cons.mp h with rfl | h
        · exact ⟨true, rfl⟩
        · cases h⟩

def OffsetRead.ldursw (x : Ldursw.Fields) : OffsetRead :=
  ⟨Ldursw.form, Ldursw.data, rfl, x, Ldursw.dsz x, Ldursw.regsz x, true,
    x.Rn, x.Rt, Ldursw.offset x, 4614, [4631, 4632, 4633], by
      intro c hc
      rcases List.mem_cons.mp hc with rfl | h
      · exact ⟨false, rfl⟩
      · rcases List.mem_cons.mp h with rfl | h
        · exact ⟨true, rfl⟩
        · cases h⟩

theorem loadOffset {s : State} {pc : BitVec 64} {w : BitVec 32} (r : Ready s pc w)
    (j : OffsetRead) (cf : classifyForm w = some j.form) (enc : j.data.encode j.x = w)
    (bt : BranchOk s) (d : BitVec (dbytes j.sz * 8))
    (g : LoadView s w j.form.seeIndex j.sz j.rn j.off d)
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
  have bind := LineCert.loadBindsB_of_view_n fullInventory hCL hS4 H g.sep w see sz rs j.signed
    j.rn off d g.aligned g.bytes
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

theorem ldur {s : State} {pc : BitVec 64} {w : BitVec 32}
    (r : Ready s pc w) (x : Ldur.Fields) (cf : classifyForm w = some Ldur.form)
    (enc : Ldur.encode x = w) (rt : x.Rt.toNat ≠ 31) (bt : BranchOk s)
    (d : BitVec (dbytes (Ldur.dsz x) * 8))
    (g : LoadView s w Ldur.form.seeIndex (Ldur.dsz x) x.Rn (Ldur.offset x) d) :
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
  exact loadOffset r j cf enc bt d g (fun v r => loadRegs_gpr _ v r rt)
end CertiFFI.Card.Walk
end
