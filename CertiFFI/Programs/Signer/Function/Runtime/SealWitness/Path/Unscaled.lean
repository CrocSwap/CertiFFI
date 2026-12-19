/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Rules.Release.Export.KitBranchFrame
import CertiFFI.Card.Bridge.Release.Export.UserSveReached
public import CertiFFI.Programs.Signer.Function.Runtime.SealWitness.Path.Straight
public import CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.Step.Sites2
public import CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.Step.Store
public import CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.Step.Load
public import CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.Step.PairCycle
public import CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Step.CycleHop
public import CertiFFI.Card.Rules.Release.Export.LineCert.LdpStp
public import CertiFFI.Card.Rules.Release.Export.LineCert.Rebuild

@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Runtime.SealWitness.Path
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
attribute [local instance] D2049.RatCarrier.ratReal D2049.RatCarrier.ratLaws
attribute [local instance] SveV1Closed.missingSysValid SveV1Closed.step_StepFacts
attribute [local instance] IsaWitness.Release.Export.FormInventory.formsOpen
local notation "I₀" => (IsaWitness.Forms.Export.instance (Q := @CensusEncQV2)
  (V := IsaWitness.Release.Export.FormInventory.quiet))

attribute [local instance] SveV1Closed.s3V2Top_Facts
attribute [local instance] SveV1Closed.modelFacts_ForArch
attribute [local instance] SveV1Closed.modelFacts_Kit_Memory_Security
attribute [local instance] SveV1Closed.arch_ArchFacts_Translate
attribute [local instance] SveV1Closed.arch_ArchFacts_Translate_PropsWalk
attribute [local instance] SveV1Closed.arch_ArchFacts_Fetch_FetchWord
attribute [local instance] SveV1Closed.step_S3ExecSet
attribute [local instance] SveV1Closed.step_S3ExecChain
attribute [local instance] SveV1Closed.step_S3MemHelpers
attribute [local instance] SveV1Closed.arch_S3Fetch
attribute [local instance] SveV1Closed.modelFacts_Add_PairReads
attribute [local instance] SveV1Closed.arch_ArchFacts_Translate_L2_TopAddr
attribute [local instance] SveV1Closed.arch_ArchFacts_Translate_L2_TopFull
attribute [local instance] SveV1Closed.arch_ArchFacts_Translate_L2_TopFrame
attribute [local instance] SveV1Closed.arch_ArchFacts_Translate_WpDet
attribute [local instance] SveV1Closed.arch_ArchFacts_Translate_L2_Loop
attribute [local instance] SveV1Closed.arch_ArchFacts_Translate_L2_Pre
attribute [local instance] SveV1Closed.arch_ArchFacts_Translate_L2_AFDB
attribute [local instance] SveV1Closed.arch_ArchFacts_Translate_L2_Igp
attribute [local instance] SveV1Closed.arch_ArchFacts_Translate_L2_S1Top
attribute [local instance] SveV1Closed.arch_ArchFacts_Translate_L2_Tail
attribute [local instance] SveV1Closed.arch_ArchFacts_Fetch_FetchTransport
attribute [local instance] SveV1Closed.arch_ArchFacts_Fetch_FetchControl
attribute [local instance] SveV1Closed.s3V2Top_Leaves
attribute [local instance] SveV1Closed.arch_ArchFacts_Exception_RestoreAlg
attribute [local instance] SveV1Closed.arch_ArchFacts_Exception_RestoreCompose
attribute [local instance] SveV1Closed.arch_ArchFacts_Exception_RestoreComposeMono
attribute [local instance] SveV1Closed.modelFacts_Model_EndOfDecode
attribute [local instance] SveV1Closed.arch_ArchFacts_Debug_Off_Pmu
attribute [local instance] SveV1Closed.step_UserEndFrame
attribute [local instance] SveV1Closed.modelFacts_Model_LocFrame_Restore
attribute [local instance] SveV1Closed.step_S3Undef
attribute [local instance] SveV1Closed.arch_S3ProfileOff
attribute [local instance] SveV1Closed.arch_S3Interrupt
attribute [local instance] SveV1Closed.step_S3SyncEnd
attribute [local instance] SveV1Closed.arch_ArchFacts_Open_Translate_IgpCongr
open Forms.LoadStore KitLoad KitLdpPost
open IsaWitness.Forms.Impl.LdstKit (dbytes loadVal)
open IsaWitness.Std.Mem.Store
open CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.Step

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
  have hk := KitBranch.userKeptV1_cycle f.proj f.ps el l.kept f.agree
  have hg : a.regs.gpr = s.regs.gpr := gpr_of_projRegs f.proj
  refine ⟨cyc, logged cyc.1, hk, f.pc, ?_, ?_, ?_⟩
  · rw [gpr_of_endAgree f.agree, l.gpr, hg]
  · exact f.flags
  · obtain ⟨u, hm, fr, cfg⟩ := l.read
    intro q hq
    rw [IsaWitness.Cycle.Proof.User.Translation.el0ReadByte_of_cfg
      (fun q => (f.cfg q).trans (cfg q).symm) (f.mem.trans hm) q]
    exact fr q hq

theorem unscaledRun (dsz regsz : Nat) (sg : Bool) (Rn Rt : BitVec 5) (off : BitVec 64)
    (s : State) (hsp : Rn.toNat = 31 → IsaWitness.Forms.Impl.LdstKit.spBad s.regs = false)
    (hpure : (Undef.model ModelGen.AccessDescriptor).Pure)
    (P : BitVec (IsaWitness.Forms.Impl.LdstKit.dbytes dsz * 8) → State → State → Prop)
    (hcall : ∀ (st : State) (Dc : AccessDescriptor), st.regs = s.regs → st.mem = s.mem →
      ∃ v t, (Call.mem (Mem.Call.read (KitLdpPost.baseVal Rn s.regs +
          off) (IsaWitness.Forms.Impl.LdstKit.dbytes dsz)
          (IsaWitness.Forms.Impl.Mem.accGPR0 .MemOp_LOAD false false (Rn.toNat != 31) Dc
              s.regs))).run st =
          .ok v t ∧ P v st t) :
    ∃ st v t1 t, st.regs = s.regs ∧ st.mem = s.mem ∧ P v st t1 ∧
      (IsaWitness.Forms.Impl.LdstKit.loadProg 4614 4615 dsz regsz sg Rn Rt off false false false (Rn.toNat != 31)).run s = .ok () t ∧
      t.mem = t1.mem ∧
      t.regs = loadRegs Rt (IsaWitness.Forms.Impl.LdstKit.loadVal dsz regsz sg
        (Sail.BitVec.castWidth v)) t1.regs := by
  obtain ⟨s1, h1, r1, m1⟩ := run_bump 4614 s
  obtain ⟨s2, h2, r2, m2⟩ := run_bump 4615 s1
  obtain ⟨D, s3, h3, r3, m3⟩ := run_choose 769 _ hpure s2
  obtain ⟨s4, h4, r4, m4⟩ := run_skip IsaWitness.Forms.Impl.Mem.accSites s3
  have e4 : s4.regs = s.regs := by rw [r4, r3, r2, r1]
  have f4 : s4.mem = s.mem := by rw [m4, m3, m2, m1]
  obtain ⟨s5, h5, r5, m5⟩ := KitLdpPost.run_baseProg Rn s4 (fun h => by rw [e4]; exact hsp h)
  obtain ⟨v, t1, hc, hP⟩ := hcall s5 D (r5.trans e4) (m5.trans f4)
  refine ⟨s5, v, t1, { t1 with regs := loadRegs Rt (IsaWitness.Forms.Impl.LdstKit.loadVal dsz
    regsz sg (Sail.BitVec.castWidth v)) t1.regs }, r5.trans e4, m5.trans f4, hP, ?_, rfl, rfl⟩
  unfold IsaWitness.Forms.Impl.LdstKit.loadProg
  rw [h1, h2]
  unfold IsaWitness.Forms.Impl.Mem.accGPRProg
  rw [h3, h4, run_peek]
  rw [h5]
  rw [run_call _ _ _ v t1 (by rw [e4]; exact hc)]
  simp only [IsaWitness.Forms.Impl.LdstKit.wbTail, Bool.false_eq_true, ↓reduceIte]
  unfold IsaWitness.Forms.Impl.LdstKit.setX IsaWitness.Forms.Impl.LdstKit.speTail
  rw [run_setRegs, run_test]
  split
  · rename_i hs
    rw [run_setRegs]
    simp only [loadRegs] at hs ⊢
    simp only [hs, ↓reduceIte]
    rfl
  · rename_i hs
    simp only [loadRegs] at hs ⊢
    simp only [Bool.not_eq_true] at hs
    simp only [hs, Bool.false_eq_true, ↓reduceIte]
    rfl

theorem ldur {s : State} {pc : BitVec 64} {w : BitVec 32}
    (r : Ready s pc w) (x : Ldur.Fields) (cf : classifyForm w = some Ldur.form)
    (enc : Ldur.encode x = w) (rt : x.Rt.toNat ≠ 31) (bt : s.regs.PSTATE.BTYPE = 0#2)
    (d : BitVec (dbytes (Ldur.dsz x) * 8))
    (g : LoadView s w Ldur.form.seeIndex (Ldur.dsz x) x.Rn (Ldur.offset x) d) :
    ∃ t, SailCycleV42 Rat s t ∧ t.regs.PSTATE.EL = 0#2 ∧
      LoadPost s t x.Rt (loadVal (Ldur.dsz x) (Ldur.regsz x) false (Sail.BitVec.castWidth d)) := by
  obtain ⟨c, acc, F, B⟩ := r.start
  have H := B.H
  have hCL := IsaWitness.Export.C2.cfgAtControlLocal
  have hS4 := IsaWitness.Export.S4.s4_fetchInstr
  let see := Ldur.form.seeIndex
  let sz := Ldur.dsz x
  let rs := Ldur.regsz x
  let off := Ldur.offset x
  let val := loadVal sz rs false (Sail.BitVec.castWidth d)
  have site := siteLoadUB_of_view (inv := fullInventory) (hCL := hCL) (hS4 := hS4)
    w see sz x.Rn off H bt g.sep g.sp g.size (fun i hi => (g.bytes i hi).symm ▸ rfl) g.normal g.low
  have bind := LineCert.loadBindsB_of_view_n fullInventory hCL hS4 H g.sep w see sz rs false
    x.Rn off d g.aligned g.bytes
  let body := IsaWitness.Forms.Impl.LdstKit.loadProg 4614 4615 sz rs false x.Rn x.Rt off
    false false false (x.Rn.toNat != 31)
  have shape : ∀ k ∈ Ldur.data.cases, BtiShape see [4616,4617,4618] body (k.prog Rat x) := by
    intro k hk
    rcases List.mem_cons.mp hk with rfl | h
    · exact ⟨false, rfl⟩
    · rcases List.mem_cons.mp h with rfl | h
      · exact ⟨true, rfl⟩
      · cases h
  have go : ∀ a, AtExec s w a → ∀ p, BtiShape see [4616,4617,4618] body p →
      ∃ b, p.run a = .ok () b ∧ Mid (Loaded s x.Rt val) a b := by
    intro a hr p hp
    obtain ⟨hb, hsp, hc⟩ := site a hr
    obtain ⟨z, hz, ez, mz⟩ := btiShape_run _ _ _ _ hp a (fun t e => by
      unfold btiFault at hb ⊢
      rw [e]; exact hb)
    obtain ⟨st, v, u, b, est, mst, ⟨hv, hu⟩, hok, hmem, hreg⟩ :=
      unscaledRun sz rs false x.Rn x.Rt off z (fun h => by rw [ez]; exact hsp h)
        IsaWitness.Release.Export.DrawsPure.pure_AccessDescriptor
        (fun v st t => PlannedReadPost st (baseVal x.Rn a.regs + off) (dbytes sz) v t ∧
          loadVal sz rs false (Sail.BitVec.castWidth v) = val)
        (fun st D e m => by
          obtain ⟨v, t, hrun, post⟩ := plannedReadU_run (hc st D (e.trans ez) (m.trans mz))
          rw [ez, baseVal_see]
          exact ⟨v, t, hrun, post, bind a hr st t v (e.trans ez) (m.trans mz) post⟩)
    rw [hu, hv.1, est, ez] at hreg
    obtain ⟨ep, eb, es⟩ := loadRegs_frame x.Rt val (Register.SEE.set see a.regs)
    refine ⟨b, hz.trans hok, ?_⟩
    constructor
    · rw [hreg]; exact ep
    · rw [hreg]; exact eb
    · rw [hreg]; exact es
    · constructor
      · rw [hreg]
        exact userKeptV1_trans ⟨userKept_see _ _, extraKept_see _ _⟩
          ⟨userKept_loadRegs _ _ _, extraKept_loadRegs _ _ _⟩
      · rw [hreg, loadRegs_gpr _ _ _ rt]; rfl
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
  obtain ⟨t, cyc, a, b, f, post⟩ := straight r g.nr g.av Ldur.data rfl cf x enc _ shape
    (Loaded s x.Rt val) go
  exact ⟨t, cyc.1, cyc.2.2.2, post.finish f cyc r.el⟩
end CertiFFI.Programs.Signer.Runtime.SealWitness.Path
end
