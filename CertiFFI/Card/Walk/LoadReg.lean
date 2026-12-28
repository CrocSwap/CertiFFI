/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Step.LdrRegFrame
public import CertiFFI.Card.Walk.LoadU
public import CertiFFI.Card.Walk.Site.SitesC3
public import CertiFFI.Card.Walk.Site.Store
public import CertiFFI.Card.Walk.Site.Load
public import CertiFFI.Card.Walk.Site.PairCycle
public import CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Step.CycleHop
public import CertiFFI.Card.Rules.Release.Export.LineCert.LdpStp
public import CertiFFI.Card.Rules.Release.Export.LineCert.Rebuild

open IsaWitness.Release.Export.SvebM1b (UserKeptV1 hfw_of_fetch kit_hend_of)
open IsaWitness.Release.Export.Walk (BranchOk)
open IsaWitness.Release.Export.Walk.Site (baseVal_rd64)
open IsaWitness.Release.Export.Walk (Ready)
open IsaWitness.Release.Export.SvebM1b (canon_eq_full site_view)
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
open Forms.LoadStore
open CertiFFI.Card.Walk.Site

open CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Step
open CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Step.KitLoadReg
open IsaWitness.Forms.Impl.LdstKit (dbytes loadVal)

structure MemLoadPost (s t : State) (Rt : BitVec 5) (v : BitVec 64) : Prop where
  cycle : UserCycle Rat fullInventory s t
  log : Logged s t
  kept : UserKeptV1 s.regs t.regs
  pc : t.regs._PC = s.regs._PC + 4#64
  gpr : t.regs.gpr = s.regs.gpr.setIfInBounds Rt.toNat v
  frame : ∀ q : BitVec 64, q.getLsbD 55 = false →
    el0ReadByte? t q = el0ReadByte? (seeReset s) q

theorem MemLoadPost.toLoad {s t : State} {rt : BitVec 5} {v : BitVec 64}
    (r : MemLoadPost s t rt v) : LoadPost s t rt v :=
  ⟨r.cycle,r.log,r.kept,r.pc,r.gpr,
    ⟨r.kept.1.2.2.1,r.kept.1.2.2.2.1,r.kept.1.2.2.2.2.1,r.kept.1.2.2.2.2.2.1⟩,r.frame⟩

theorem loadReg {s : State} {pc : BitVec 64} {w : BitVec 32}
    (r : Ready s pc w) {f : Form} (D : FormData f)
    (hdata : IsaWitness.Forms.Export.Inventory.fullData f = some D)
    (hcf : classifyForm w = some f)
    (Dp : Bool → D.Fields → Prog) (see : Int) (ks ks' : List Nat)
    (hc : D.cases = IsaWitness.Forms.Impl.EodCases.cases Dp see ks) (x : D.Fields)
    (hx : D.encode x = w)
    (dsz regsz : Nat) (sg : Bool) (Rn Rt Rm : BitVec 5) (ext : ExtendType) (sh : Nat)
    (hD : ∀ b, Dp b x = IsaWitness.Forms.Impl.LdstKit.regDecode true b ks'
      (IsaWitness.Forms.Impl.LdstKit.regLoadProg dsz regsz sg Rn Rt Rm ext sh))
    (hRn : Rn.toNat ≠ 31) (hRt : Rt.toNat ≠ 31) (hRm : Rm.toNat ≠ 31)
    (d : BitVec (dbytes dsz * 8)) (bt : BranchOk s)
    (g : LoadView s w see dsz Rn (regOff Rm ext sh (seeReset s).regs) d) :
    ∃ t, SailCycleV42 Rat s t ∧ t.regs.PSTATE.EL = 0#2 ∧
      MemLoadPost s t Rt (loadVal dsz regsz sg (Sail.BitVec.castWidth d)) := by
  obtain ⟨c, a, F, B⟩ := r.start
  have H := B.H
  rw [← canon_eq_full I₀ rfl] at H
  have hCL := IsaWitness.Export.C2.cfgAtControlLocal
  have hS4 := IsaWitness.Export.S4.s4_fetchInstr
  have sep := g.sep
  have site := siteLoadR_of_view (inv := fullInventory) (hCL := hCL) (hS4 := hS4)
    w see dsz Rn Rm ext sh hRn hRm H bt sep g.size
    (fun i hi => by rw [← baseVal_rd64 hRn]; exact (g.bytes i hi).symm ▸ rfl)
    (by rw [← baseVal_rd64 hRn]; exact g.normal) (by rw [← baseVal_rd64 hRn]; exact g.low)
  have hbind := LineCert.loadBindsB_of_view_n fullInventory hCL hS4 H sep w see dsz regsz sg Rn
    (regOff Rm ext sh (seeReset s).regs) d g.aligned g.bytes
  have bind : loadBindsR w see dsz regsz sg Rn Rm ext sh
      (loadVal dsz regsz sg (Sail.BitVec.castWidth d)) (seeReset s) := by
    intro m h st t v hr hm hv
    apply hbind m h st t v hr hm
    obtain ⟨sf,drawn,reach⟩ := h
    obtain ⟨_,_,hg⟩ := site_view hCL hS4 H reach sep hr hm
    have hg0 : m.regs.gpr = (seeReset s).regs.gpr := by rw [← hg, hr]; rfl
    have ho : regOff Rm ext sh m.regs = regOff Rm ext sh (seeReset s).regs := by
      unfold regOff IsaWitness.Std.Forms.AddSubShift.rd64
      rw [hg0]
    rw [baseVal_rd64 hRn, ← ho]
    exact hv
  have arm := armLoadR (real := Rat) I₀ rfl fullInventory hS4 (fun _ _ h => h)
    H w D hdata hcf Dp see ks ks' hc x hx dsz regsz sg Rn Rt Rm ext sh hD hRn site
  obtain ⟨t, cyc⟩ := IsaWitness.Release.Export.Walk.Ready.progress r g.nr arm
  obtain ⟨_, h1, h2⟩ := Step.cycle_hops B g.av cyc
  have hcfg : ∀ q, cfgAt t q = cfgAt (seeReset s) q := by
    intro q
    rw [← IsaWitness.Std.Leak.AtEL.Irq.cfgAt_seeReset t q]
    exact (h2.2 q).trans (h1.2 q)
  have hend := kit_hend_of (w := w) H B.hcs B.hWR B.hRS cyc.1
  have hf := hfw_of_fetch B.hfetch
  obtain ⟨_, _, _, _, _, hpc, hg, hb⟩ :=
    regLoad_gprR I₀ rfl IsaWitness.Export.C2.cfgAtControlLocal IsaWitness.Export.S4.s4_fetchInstr
    ⟨IsaWitness.Export.CallNoSee.primNoSee_call
      IsaWitness.ModelIface.Step.Export.ModelCallsNoSee.modelCallsNoSee⟩
    (IsaWitness.Release.Export.CanonDraws.canon_seeClean _ rfl) (IsaWitness.Release.Export.CanonDraws.canon_drawsSafe _ rfl Rat)
      H cyc r.el _ hf D hdata hcf Dp see ks ks' hc x hx dsz regsz sg Rn Rt Rm ext sh hD hRn hRt
      IsaWitness.Release.Export.DrawsPure.pure_AccessDescriptor
      _ (fun s0 h => ⟨(site s0 h).1, bind s0 h, (site s0 h).2⟩) hend sep hcfg
  have hu := regLoad_userV1R I₀ rfl IsaWitness.Export.C2.cfgAtControlLocal IsaWitness.Export.S4.s4_fetchInstr
    ⟨IsaWitness.Export.CallNoSee.primNoSee_call
      IsaWitness.ModelIface.Step.Export.ModelCallsNoSee.modelCallsNoSee⟩
    (IsaWitness.Release.Export.CanonDraws.canon_seeClean _ rfl) (IsaWitness.Release.Export.CanonDraws.canon_drawsSafe _ rfl Rat)
    H cyc r.el _ hf D hdata hcf Dp see ks ks' hc x hx dsz regsz sg Rn Rt Rm ext sh hD hRn
    IsaWitness.Release.Export.DrawsPure.pure_AccessDescriptor site hend
  exact ⟨t, cyc.1, cyc.2.2.2, cyc, logged cyc.1, hu, hpc, hg, hb⟩
end CertiFFI.Card.Walk
end
