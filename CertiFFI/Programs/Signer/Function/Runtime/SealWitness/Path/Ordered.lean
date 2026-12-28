/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Step.Branch
import CertiFFI.Card.Bridge.Release.Export.UserSveReached
public import CertiFFI.Programs.Signer.Function.Runtime.SealWitness.Path.Unscaled
public import CertiFFI.Programs.Signer.Function.Runtime.SealWitness.Path.OrderedReady
public import CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.Step.Sites2
public import CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.Step.Store
public import CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.Step.Load
public import CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.Step.PairCycle
public import CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Step.CycleHop
public import CertiFFI.Card.Rules.Release.Export.LineCert.LdpStp
public import CertiFFI.Card.Rules.Release.Export.LineCert.Rebuild

open IsaWitness.Release.Export.KitLdpPost (baseVal_congr baseVal_see)
open IsaWitness.Release.Export.KitLoad (extraKept_loadRegs loadRegs loadRegs_frame loadRegs_gpr userKept_loadRegs)
open IsaWitness.Release.Export.SvebM1b (btiCases_shapeG btiShape_run extraKept_see run_call userKeptV1_trans userKept_see)
open IsaWitness.Release.Export.SvebM1b (BtiShape)
open IsaWitness.Release.Export.Walk (Ready)
open IsaWitness.Release.Export.KitLdpPost (baseVal)
open IsaWitness.Release.Export.KitLoad (plannedReadU_run)
open IsaWitness.Release.Export.SvebM1b (PlannedReadPost reachFetchHyp run_bump run_choose run_peek run_setRegs run_skip run_test site_view)
open IsaWitness.Release.Export.Walk (AtExec)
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
open CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.Step

open Forms.LoadStore.Ordered

theorem idle_write (d : BitVec 5) (v : BitVec 64) (r : Regs) :
    Register.SPESampleInFlight.get (IsaWitness.Forms.Impl.Forms.AddSubShift.writeX64 d v r) =
      Register.SPESampleInFlight.get r := by
  unfold IsaWitness.Forms.Impl.Forms.AddSubShift.writeX64
  split <;> rfl

theorem orderedRun (dsz : Nat) (Rn Rt : BitVec 5)
    (s : State) (hsp : Rn.toNat = 31 → IsaWitness.Forms.Impl.LdstKit.spBad s.regs = false)
    (idle : Register.SPESampleInFlight.get s.regs = false)
    (hpure : (Undef.model ModelGen.AccessDescriptor).Pure)
    (P : BitVec (IsaWitness.Forms.Impl.LdstKit.dbytes dsz * 8) → State → State → Prop)
    (pres : ∀ v st t, P v st t → t.regs = st.regs)
    (hcall : ∀ (st : State) (Dc : AccessDescriptor), st.regs = s.regs → st.mem = s.mem →
      ∃ v t, (Call.mem (Mem.Call.read (IsaWitness.Release.Export.KitLdpPost.baseVal Rn s.regs ) (IsaWitness.Forms.Impl.LdstKit.dbytes dsz)
          (IsaWitness.Forms.Impl.Mem.accAcqRel0 .MemOp_LOAD (Rn.toNat != 31) Dc
              s.regs))).run st =
          .ok v t ∧ P v st t) :
    ∃ st v t1 t, st.regs = s.regs ∧ st.mem = s.mem ∧ P v st t1 ∧
      (IsaWitness.Forms.Impl.LdstKit.orderedLoadProg dsz dsz false Rn Rt).run s = .ok () t ∧
      t.mem = t1.mem ∧
      t.regs = loadRegs Rt (IsaWitness.Forms.Impl.LdstKit.loadVal dsz dsz false
        (Sail.BitVec.castWidth v)) t1.regs := by
  obtain ⟨s1, h1, r1, m1⟩ := run_bump 4430 s
  obtain ⟨s2, h2, r2, m2⟩ := run_bump 4431 s1
  obtain ⟨s6, h6, r6, m6⟩ := run_bump 4432 s2
  obtain ⟨D, s3, h3, r3, m3⟩ := run_choose 769 _ hpure s6
  obtain ⟨s4, h4, r4, m4⟩ := run_skip IsaWitness.Forms.Impl.Mem.accSites s3
  have e4 : s4.regs = s.regs := by rw [r4, r3, r6, r2, r1]
  have f4 : s4.mem = s.mem := by rw [m4, m3, m6, m2, m1]
  obtain ⟨s5, h5, r5, m5⟩ := IsaWitness.Release.Export.KitLdpPost.run_baseProg Rn s4 (fun h => by rw [e4]; exact hsp h)
  obtain ⟨v, t1, hc, hP⟩ := hcall s5 D (r5.trans e4) (m5.trans f4)
  refine ⟨s5, v, t1, { t1 with regs := loadRegs Rt (IsaWitness.Forms.Impl.LdstKit.loadVal dsz
    dsz false (Sail.BitVec.castWidth v)) t1.regs }, r5.trans e4, m5.trans f4, hP, ?_, rfl, rfl⟩
  unfold IsaWitness.Forms.Impl.LdstKit.orderedLoadProg
  rw [h1, h2, h6]
  simp only [Bool.false_eq_true, ↓reduceIte]
  unfold IsaWitness.Forms.Impl.Mem.accAcqRelProg IsaWitness.Forms.Impl.Mem.accDescProg
  rw [h3, h4, run_peek]
  rw [h5]
  rw [run_call _ _ _ v t1 (by rw [e4]; exact hc)]
  have hid : Register.SPESampleInFlight.get t1.regs = false := by
    rw [pres v _ _ hP, r5, e4]; exact idle
  unfold IsaWitness.Forms.Impl.LdstKit.setX IsaWitness.Forms.Impl.LdstKit.speExtendedTail
  rw [run_setRegs, run_test]
  simp only [loadRegs, idle_write, hid, Bool.false_eq_true, ↓reduceIte]
  rfl

theorem ldar {s : State} {pc : BitVec 64} {w : BitVec 32}
    (r : Ready s pc w) (x : LDAR.Fields) (cf : classifyForm w = some LDAR.form)
    (enc : LDAR.encode x = w) (rt : x.Rt.toNat ≠ 31) (bt : s.regs.PSTATE.BTYPE = 0#2)
    (d : BitVec (dbytes (LDAR.dsz x) * 8))
    (g : LoadView s w LDAR.form.seeIndex (LDAR.dsz x) x.Rn (0#64) d) :
    ∃ t, SailCycleV42 Rat s t ∧ t.regs.PSTATE.EL = 0#2 ∧
      LoadPost s t x.Rt (loadVal (LDAR.dsz x) (LDAR.dsz x) false (Sail.BitVec.castWidth d)) := by
  obtain ⟨c, acc, F, B⟩ := r.start
  have H := B.H
  have hCL := IsaWitness.Export.C2.cfgAtControlLocal
  have hS4 := IsaWitness.Export.S4.s4_fetchInstr
  let see := LDAR.form.seeIndex
  let sz := LDAR.dsz x
  let rs := LDAR.dsz x
  let off := 0#64
  let val := loadVal sz rs false (Sail.BitVec.castWidth d)
  have site := siteLoadUB_of_view (inv := fullInventory) (hCL := hCL) (hS4 := hS4)
    w see sz x.Rn off H bt g.sep g.sp g.size (fun i hi => (g.bytes i hi).symm ▸ rfl) g.normal g.low
  have bind := LineCert.loadBindsB_of_view_n fullInventory hCL hS4 H g.sep w see sz rs false
    x.Rn off d g.aligned g.bytes
  let body := IsaWitness.Forms.Impl.LdstKit.orderedLoadProg sz sz false x.Rn x.Rt
  have shape : ∀ k ∈ LDAR.data.cases, BtiShape see [] body (k.prog Rat x) :=
    btiCases_shapeG LDAR.execSpec _ [] x _ rfl Rat
  have go : ∀ a, AtExec s w a → ∀ p, BtiShape see [] body p →
      ∃ b, p.run a = .ok () b ∧ Mid (Loaded s x.Rt val) a b := by
    intro a hr p hp
    obtain ⟨hb, hsp, hc⟩ := site a hr
    obtain ⟨z, hz, ez, mz⟩ := btiShape_run _ _ _ _ hp a (fun t e => by
      unfold btiFault at hb ⊢
      rw [e]; exact hb)
    obtain ⟨sf, draw, reach⟩ := hr
    have idle : Register.SPESampleInFlight.get z.regs = false := by
      rw [ez]
      exact (IsaWitness.Std.SveV1.sveFetchFrame (reachFetchHyp H) reach H.memCfg).1.1.off.speIdle
    obtain ⟨st, v, u, b, est, mst, ⟨hv, hu⟩, hok, hmem, hreg⟩ :=
      orderedRun sz x.Rn x.Rt z (fun h => by rw [ez]; exact hsp h)
        idle IsaWitness.Release.Export.DrawsPure.pure_AccessDescriptor
        (fun v st t => PlannedReadPost st (baseVal x.Rn a.regs + off) (dbytes sz) v t ∧
          loadVal sz rs false (Sail.BitVec.castWidth v) = val)
        (fun _ _ _ h => h.1.1)
        (fun st D e m => by
          have es := e.trans ez
          have ms := m.trans mz
          obtain ⟨_, _, hg⟩ := site_view hCL hS4 H reach g.sep es ms
          have sp : a.regs.SP_EL0 = (seeReset s).regs.SP_EL0 :=
            (IsaWitness.Std.SveV1.prefixView hS4 (reachFetchHyp H) reach).2.2.2.1
          have eq : baseVal x.Rn a.regs = baseVal x.Rn s.regs + off := by
            have hg0 : a.regs.gpr = (seeReset s).regs.gpr := by rw [← hg, es]; rfl
            rw [baseVal_congr _ hg0 sp]
            exact (BitVec.add_zero _).symm
          have rd := orderedReady hCL hS4 H reach g.sep es ms g.size
            (va := baseVal x.Rn s.regs + off)
            (fun i hi => (g.bytes i hi).symm ▸ rfl)
            (fun i hi => IsaWitness.Release.Export.SvebLeafFlags.normalLeaf_site
              hCL hS4 H reach es ms (g.normal i hi)) g.low g.aligned (x.Rn.toNat != 31) D
          obtain ⟨v, t, hrun, post⟩ := plannedReadU_run rd
          rw [ez, baseVal_see, eq]
          have hv : PlannedReadPost st (baseVal x.Rn a.regs + off) (dbytes sz) v t := by
            rw [eq, show (baseVal x.Rn s.regs + off) + off = baseVal x.Rn s.regs + off from BitVec.add_zero _]
            exact post
          exact ⟨v, t, hrun, by rw [show (baseVal x.Rn s.regs + off) + off = baseVal x.Rn s.regs + off from BitVec.add_zero _]; exact post,
            bind a ⟨sf,draw,reach⟩ st t v es ms hv⟩)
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
      · have hsv := site_view hCL hS4 H reach g.sep (est.trans ez) (mst.trans mz)
        obtain ⟨-, cfg, -⟩ := IsaWitness.Std.SveV1.fetchTaken hCL hS4 (reachFetchHyp H) reach
        obtain ⟨-, -, -, -, -, hfr⟩ := hv.2
        refine ⟨u, hmem, fun q hq => (hfr hsv.2.1 q hq).trans (hsv.1 q), fun q => ?_⟩
        exact ((IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchTransport.Facts.cfgAt_regs_only
          st u q hv.1).trans
          ((IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchTransport.Facts.cfgAt_regs_only
            { a with regs := Register.SEE.set see a.regs } st q (est.trans ez)).trans
            (IsaWitness.ModelIface.Step.S3Undef.Facts.see_cfgAt a _ q))).trans (cfg q)
  obtain ⟨t, cyc, a, b, f, post⟩ := straight r g.nr g.av LDAR.data rfl cf x enc _ shape
    (Loaded s x.Rt val) go
  exact ⟨t, cyc.1, cyc.2.2.2, post.finish f cyc r.el⟩
end CertiFFI.Programs.Signer.Runtime.SealWitness.Path
end
