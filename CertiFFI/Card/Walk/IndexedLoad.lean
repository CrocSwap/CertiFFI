/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Walk.Unscaled
public import CertiFFI.Card.Walk.UnscaledStore
import CertiFFI.Card.Bridge.Release.Export.UserSveReached

/-! A register-offset read always uses a tag-checked descriptor, including
when the base is SP. A read to WZR or XZR still reads memory. -/
open IsaWitness.Release.Export.KitLdpPost (baseVal_congr baseVal_see)
open IsaWitness.Release.Export.KitLoad (extraKept_loadRegs loadRegs_frame userKept_loadRegs)
open IsaWitness.Release.Export.SvebM1b (btiShape_run extraKept_see userKeptV1_trans userKept_see)
open IsaWitness.Release.Export.Walk (BranchOk loadRegs_all loadRunWithTag)
open IsaWitness.Release.Export.Walk.Site (ldr_readReadyN)
open IsaWitness.Release.Export.SvebM1b (BtiShape)
open IsaWitness.Release.Export.Walk (Ready)
open IsaWitness.Release.Export.KitLdpPost (baseVal)
open IsaWitness.Release.Export.KitLoad (plannedReadU_run)
open IsaWitness.Release.Export.SvebM1b (PlannedReadPost reachFetchHyp run_peek site_view)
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


private theorem prepareLoadOffset (sz rs : Nat) (sg : Bool) (rn rt rm : BitVec 5)
    (opt : BitVec 3) (shift : Nat) (a : State) (g : Vector (BitVec 64) 31)
    (ha : a.regs.gpr = g) :
    ∃ z : State, (LdstKit.regLoadProg sz rs sg rn rt rm
        (IsaWitness.Forms.Impl.Forms.AddSubExtend.kind opt) shift).run a =
      (IsaWitness.Forms.Impl.LdstKit.loadProg 4546 4547 sz rs sg rn rt (indexOffset rm opt shift g)
        false false false true).run z ∧ z.regs = a.regs ∧ z.mem = a.mem := by
  obtain ⟨z, run, regs, mem⟩ := IsaWitness.Release.Export.KitLoad.bumps_run IsaWitness.Forms.Impl.Forms.AddSubExtend.extendSites a
  refine ⟨z, ?_, regs, mem⟩
  unfold LdstKit.regLoadProg
  rw [run_peek, run, ← ha]
  rfl

/-- Data tying an indexed load's operand fields to its actual decoded program. -/
structure IndexedRead where
  form : Form
  data : FormData form
  hdata : IsaWitness.Forms.Export.Inventory.fullData form = some data
  x : data.Fields
  sz : Nat
  rs : Nat
  sg : Bool
  rn : BitVec 5
  rt : BitVec 5
  rm : BitVec 5
  opt : BitVec 3
  shift : Nat
  ks : List Nat
  decode : Bool → data.Fields → Prog
  cases : data.cases = IsaWitness.Forms.Impl.EodCases.cases decode form.seeIndex []
  body : ∀ b, decode b x = LdstKit.regDecode (opt.getLsbD 1) b ks
    (LdstKit.regLoadProg sz rs sg rn rt rm (IsaWitness.Forms.Impl.Forms.AddSubExtend.kind opt) shift)

def IndexedRead.ldrReg (x : LdrReg.Fields) : IndexedRead :=
  ⟨LdrReg.form, LdrReg.data, rfl, x, LdrReg.dsz x, LdrReg.regsz x, false,
    x.Rn, x.Rt, x.Rm, x.opt, LdrReg.shiftOf x, [4548, 4549, 4550], LdrReg.D, rfl, fun _ => rfl⟩

def IndexedRead.ldrbReg (x : LdrbReg.Fields) : IndexedRead :=
  ⟨LdrbReg.form, LdrbReg.data, rfl, x, LdrbReg.dsz x, LdrbReg.regsz x, false,
    x.Rn, x.Rt, x.Rm, x.opt, LdrbReg.shiftOf x, [4551, 4552, 4553], LdrbReg.D, rfl, fun _ => rfl⟩

def IndexedRead.ldrhReg (x : LdrhReg.Fields) : IndexedRead :=
  ⟨LdrhReg.form, LdrhReg.data, rfl, x, LdrhReg.dsz x, LdrhReg.regsz x, false,
    x.Rn, x.Rt, x.Rm, x.opt, LdrhReg.shiftOf x, [4554, 4555, 4556], LdrhReg.D, rfl, fun _ => rfl⟩

def IndexedRead.ldrsbReg (x : LdrsbReg.Fields) : IndexedRead :=
  ⟨LdrsbReg.form, LdrsbReg.data, rfl, x, LdrsbReg.dsz x, LdrsbReg.regsz x, true,
    x.Rn, x.Rt, x.Rm, x.opt, LdrsbReg.shiftOf x, [4557, 4558, 4559], LdrsbReg.D, rfl, fun _ => rfl⟩

def IndexedRead.ldrshReg (x : LdrshReg.Fields) : IndexedRead :=
  ⟨LdrshReg.form, LdrshReg.data, rfl, x, LdrshReg.dsz x, LdrshReg.regsz x, true,
    x.Rn, x.Rt, x.Rm, x.opt, LdrshReg.shiftOf x, [4560, 4561, 4562], LdrshReg.D, rfl, fun _ => rfl⟩

def IndexedRead.ldrswReg (x : LdrswReg.Fields) : IndexedRead :=
  ⟨LdrswReg.form, LdrswReg.data, rfl, x, LdrswReg.dsz x, LdrswReg.regsz x, true,
    x.Rn, x.Rt, x.Rm, x.opt, LdrswReg.shiftOf x, [4563, 4564, 4565], LdrswReg.D, rfl, fun _ => rfl⟩

theorem IndexedRead.shape (j : IndexedRead) (opt : j.opt.getLsbD 1 = true) :
    ∀ k ∈ j.data.cases, BtiShape j.form.seeIndex j.ks
      (LdstKit.regLoadProg j.sz j.rs j.sg j.rn j.rt j.rm
        (IsaWitness.Forms.Impl.Forms.AddSubExtend.kind j.opt) j.shift) (k.prog Rat j.x) := by
  intro k hk
  rw [j.cases] at hk
  rcases List.mem_cons.mp hk with rfl | h
  · refine ⟨false, ?_⟩
    change IsaWitness.Forms.Impl.BtiStep.decodePrefix j.form.seeIndex [] (j.decode false j.x) = _
    rw [j.body, opt]; rfl
  · rcases List.mem_cons.mp h with rfl | h
    · refine ⟨true, ?_⟩
      change IsaWitness.Forms.Impl.BtiStep.decodePrefix j.form.seeIndex [] (j.decode true j.x) = _
      rw [j.body, opt]; rfl
    · cases h

theorem indexedLoad {s : State} {pc : BitVec 64} {w : BitVec 32}
    (r : Ready s pc w) {f : Form} (D : FormData f)
    (hdata : IsaWitness.Forms.Export.Inventory.fullData f = some D)
    (cf : classifyForm w = some f) (x : D.Fields) (enc : D.encode x = w)
    (sz rs : Nat) (sg : Bool) (rn rt rm : BitVec 5) (opt : BitVec 3) (shift : Nat)
    (ks : List Nat)
    (shape : ∀ k ∈ D.cases, BtiShape f.seeIndex ks
      (LdstKit.regLoadProg sz rs sg rn rt rm (IsaWitness.Forms.Impl.Forms.AddSubExtend.kind opt)
        shift) (k.prog Rat x))
    (d : BitVec (dbytes sz * 8)) (bt : BranchOk s)
    (g : LoadView s w f.seeIndex sz rn (indexOffset rm opt shift s.regs.gpr) d) :
    ∃ t, SailCycleV42 Rat s t ∧ t.regs.PSTATE.EL = 0#2 ∧
      LoadPost s t rt (loadVal sz rs sg (Sail.BitVec.castWidth d)) := by
  obtain ⟨c, acc, _, B⟩ := r.start
  have H := B.H
  have hCL := IsaWitness.Export.C2.cfgAtControlLocal
  have hS4 := IsaWitness.Export.S4.s4_fetchInstr
  let see := f.seeIndex
  let off := indexOffset rm opt shift s.regs.gpr
  let val := loadVal sz rs sg (Sail.BitVec.castWidth d)
  have site := siteLoadUB_of_view (inv := fullInventory) (hCL := hCL) (hS4 := hS4)
    w see sz rn off H bt g.sep g.sp g.size (fun i hi => (g.bytes i hi).symm ▸ rfl) g.normal g.low
  have bind := LineCert.loadBindsB_of_view_n fullInventory hCL hS4 H g.sep w see sz rs sg
    rn off d g.aligned g.bytes
  let body := LdstKit.regLoadProg sz rs sg rn rt rm
    (IsaWitness.Forms.Impl.Forms.AddSubExtend.kind opt) shift
  have go : ∀ a, AtExec s w a → ∀ p, BtiShape see ks body p →
      ∃ b, p.run a = .ok () b ∧ Mid (Loaded s rt val) a b := by
    intro a hr p hp
    obtain ⟨hb, hsp, -⟩ := site a hr
    obtain ⟨y, hy, ey, my⟩ := btiShape_run _ _ _ _ hp a (fun t e => by
      unfold btiFault at hb ⊢
      rw [e]; exact hb)
    obtain ⟨sf, draw, reach⟩ := hr
    obtain ⟨-, -, hg⟩ := site_view hCL hS4 H reach g.sep (st := y) ey my
    obtain ⟨z, hz, rz, zm⟩ := prepareLoadOffset sz rs sg rn rt rm opt shift y s.regs.gpr hg
    have ez := rz.trans ey
    have mz := zm.trans my
    have hbase : baseVal rn a.regs = baseVal rn s.regs := by
      have ha : a.regs.gpr = (seeReset s).regs.gpr := by rw [← hg, ey]; rfl
      exact baseVal_congr rn ha (IsaWitness.Std.SveV1.prefixView hS4 (reachFetchHyp H) reach).2.2.2.1
    obtain ⟨st, v, u, b, est, mst, ⟨hv, hu⟩, hok, hmem, hreg⟩ :=
      loadRunWithTag 4546 4547 true sz rs sg rn rt off z (fun h => by rw [ez]; exact hsp h)
        IsaWitness.Release.Export.DrawsPure.pure_AccessDescriptor
        (fun v st t => PlannedReadPost st (baseVal rn a.regs + off) (dbytes sz) v t ∧
          loadVal sz rs sg (Sail.BitVec.castWidth v) = val)
        (fun st Dc e m => by
          haveI : IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.StorePair.Facts :=
            IsaWitness.ModelIface.Step.StepFacts.Arch_ArchFacts_Memory_Internal_StorePair_Facts
          have ready := ldr_readReadyN hCL hS4 H reach g.sep (e.trans ez) (m.trans mz) g.size
            (fun i hi => (g.bytes i hi).symm ▸ rfl)
            (fun i hi => IsaWitness.Release.Export.SvebLeafFlags.normalLeaf_site hCL hS4 H reach (e.trans ez) (m.trans mz)
              (g.normal i hi)) g.low true Dc
          change IsaWitness.Std.Leak.ReadReady st (baseVal rn s.regs + off) _ _ _ at ready
          rw [← hbase] at ready
          obtain ⟨v, t, hrun, post⟩ := plannedReadU_run ready
          rw [ez, baseVal_see]
          exact ⟨v, t, hrun, post, bind a ⟨sf, draw, reach⟩ st t v (e.trans ez) (m.trans mz) post⟩)
    rw [hu, hv.1, est, ez] at hreg
    obtain ⟨ep, eb, es⟩ := loadRegs_frame rt val (Register.SEE.set see a.regs)
    refine ⟨b, hy.trans (hz.trans hok), ?_⟩
    constructor
    · rw [hreg]; exact ep
    · rw [hreg]; exact eb
    · rw [hreg]; exact es
    · constructor
      · rw [hreg]
        exact userKeptV1_trans ⟨userKept_see _ _, extraKept_see _ _⟩
          ⟨userKept_loadRegs _ _ _, extraKept_loadRegs _ _ _⟩
      · rw [hreg, loadRegs_all]; rfl
      · have hsv := site_view hCL hS4 H reach g.sep (est.trans ez) (mst.trans mz)
        obtain ⟨-, cfg, -⟩ := IsaWitness.Std.SveV1.fetchTaken hCL hS4 (reachFetchHyp H) reach
        obtain ⟨-, -, -, -, -, hfr⟩ := hv.2
        refine ⟨u, hmem, fun q hq => (hfr hsv.2.1 q hq).trans (hsv.1 q), fun q => ?_⟩
        exact ((IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchTransport.Facts.cfgAt_regs_only
          st u q hv.1).trans
          ((IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchTransport.Facts.cfgAt_regs_only
            { a with regs := Register.SEE.set see a.regs } st q (est.trans ez)).trans
            (IsaWitness.ModelIface.Step.S3Undef.Facts.see_cfgAt a _ q))).trans (cfg q)
  obtain ⟨t, cyc, a, b, f, post⟩ := straight r g.nr g.av D hdata cf x enc _ shape
    (Loaded s rt val) go
  exact ⟨t, cyc.1, cyc.2.2.2, post.finish f cyc r.el⟩
end CertiFFI.Card.Walk
end
