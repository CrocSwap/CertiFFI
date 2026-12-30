/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Walk.LoadAnyAddress
public import CertiFFI.Card.Walk.OpStepIndexed

/-! Loads of 2, 4 or 8 bytes with an index register, at an address that need not be a multiple of their size: `LDR`, `LDRH`, `LDRSH` and `LDRSW`.
As in LoadAnyAddress.lean, every byte must lie in ordinary memory; alignment checking is off (part of `At`, the state of the processor). -/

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
open IsaWitness.Release.Export.Walk.Site (ldr_readReadyN)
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


private theorem prepareNormalOffset (sz rs : Nat) (sg : Bool) (rn rt rm : BitVec 5)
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

/-- Every byte has a Normal leaf, including on the far side of a page boundary. -/
private theorem bindNormal {s : State} {pc : BitVec 64} {w : BitVec 32} (r : Ready s pc w)
    {see : Int} {dsz : Nat} (regsz : Nat) (sg : Bool) {Rn : BitVec 5} {off : BitVec 64}
    {d : BitVec (dbytes dsz * 8)} (g : LoadNormalView s w see dsz Rn off d) :
    LineCert.loadBindsB w see dsz regsz sg Rn off
      (loadVal dsz regsz sg (Sail.BitVec.castWidth d)) (seeReset s) := by
  obtain ⟨_, _, _, B⟩ := r.start
  have H := B.H
  have hCL := IsaWitness.Export.C2.cfgAtControlLocal
  have hS4 := IsaWitness.Export.S4.s4_fetchInstr
  have sep := g.sep
  intro s0 ⟨sF, drawn, reach⟩ st t1 v hr hm hp
  obtain ⟨rd, dis, hg⟩ := site_view hCL hS4 H reach sep hr hm
  have hg0 : s0.regs.gpr = (seeReset s).regs.gpr := by rw [← hg, hr]; rfl
  have hsp : s0.regs.SP_EL0 = (seeReset s).regs.SP_EL0 :=
    (IsaWitness.Std.SveV1.prefixView hS4 (reachFetchHyp H) reach).2.2.2.1
  rw [IsaWitness.Release.Export.KitLdpPost.baseVal_congr Rn hg0 hsp] at hp
  have hrd : ∀ i < dbytes dsz, el0ReadByte? st
      (IsaWitness.Release.Export.KitLdpPost.baseVal Rn (seeReset s).regs + off + BitVec.ofNat 64 i) =
        some (d.extractLsb' (8 * i) 8) :=
    fun i hi => by rw [rd]; exact g.bytes i hi
  have pv := IsaWitness.Release.Export.SvebM1b.plannedRead_view hp dis (fun i hi => by rw [hrd i hi]; rfl)
    (fun _ i hi => IsaWitness.Release.Export.ReadReadyView.unalignedReadOk_of_normal (by rw [hrd i hi]; rfl)
      (IsaWitness.Release.Export.SvebLeafFlags.normalLeaf_site
        hCL hS4 H reach hr hm (g.normal i hi)))
  have hv : v = d := IsaWitness.Release.Export.SvebM1b.eq_of_bytes fun i hi =>
    Option.some.inj ((pv i hi).symm.trans (hrd i hi))
  rw [hv]

/-- `indexedLoad` for ANY address: nothing is asked about its alignment. -/
theorem indexedLoadNormal {s : State} {pc : BitVec 64} {w : BitVec 32}
    (r : Ready s pc w) {f : Form} (D : FormData f)
    (hdata : IsaWitness.Forms.Export.Inventory.fullData f = some D)
    (cf : classifyForm w = some f) (x : D.Fields) (enc : D.encode x = w)
    (sz rs : Nat) (sg : Bool) (rn rt rm : BitVec 5) (opt : BitVec 3) (shift : Nat)
    (ks : List Nat)
    (shape : ∀ k ∈ D.cases, BtiShape f.seeIndex ks
      (LdstKit.regLoadProg sz rs sg rn rt rm (IsaWitness.Forms.Impl.Forms.AddSubExtend.kind opt)
        shift) (k.prog Rat x))
    (d : BitVec (dbytes sz * 8)) (bt : BranchOk s)
    (g : LoadNormalView s w f.seeIndex sz rn (indexOffset rm opt shift s.regs.gpr) d) :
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
  have bind := bindNormal r rs sg g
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
    obtain ⟨z, hz, rz, zm⟩ := prepareNormalOffset sz rs sg rn rt rm opt shift y s.regs.gpr hg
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

theorem stepIndexedLoadNormalTimed {E : Env} (good : E.Safe) (det : CodeDet E.code)
    {pc nextPC : BitVec 64} {w nextW : BitVec 32}
    {s₀ : State} {g : Vector (BitVec 64) 31} {sp : BitVec 64}
    {fl : Option (BitVec 4)} {V : Bytes} {b : BitVec 64}
    (j : IndexedRead) (d : BitVec (dbytes j.sz * 8))
    (mem : E.code pc w) (nextMem : E.code nextPC nextW) (hw : Continues w)
    (nr : IsaWitness.Release.Export.CardNoRetry.NonRaiserWord w = true) (hnext : pc + 4#64 = nextPC)
    (cf : classifyForm w = some j.form) (enc : j.data.encode j.x = w)
    (opt : j.opt.getLsbD 1 = true) (hsp : stackOK sp j.rn)
    (addr : baseOf g sp j.rn + indexOffset j.rm j.opt j.shift g = b)
    (sz : Table.Width (dbytes j.sz))
    (read : ReadOK s₀ V b (dbytes j.sz) d) :
    Timed 1 E pc nextPC (atState s₀ g sp fl V)
      (atState s₀ (g.setIfInBounds j.rt.toNat
        (loadVal j.sz j.rs j.sg (Sail.BitVec.castWidth d))) sp fl V) :=
  contractOfLoadTimed good det mem nextMem hw hnext fun s _ cur hSt => by
    refine indexedLoadNormal cur.ready j.data j.hdata cf j.x enc j.sz j.rs j.sg j.rn j.rt j.rm
      j.opt j.shift j.ks (j.shape opt) d cur.bt ?_
    rw [hSt.2.1]
    exact loadNormalView_of_atState cur hw nr hSt addr hsp sz read
end CertiFFI.Card.Walk.OpStep
end
end
