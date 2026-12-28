/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Walk.LoadU
public import CertiFFI.Card.Rules.Release.Export.LineCert.LdstUViewN
public import CertiFFI.Card.Walk.Site.Sites2
public import CertiFFI.Card.Walk.Site.Store
public import CertiFFI.Card.Walk.Site.Load
public import CertiFFI.Card.Walk.Site.PairCycle
public import CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Step.CycleHop
public import CertiFFI.Card.Rules.Release.Export.LineCert.LdpStp
public import CertiFFI.Card.Rules.Release.Export.LineCert.Rebuild

open IsaWitness.Release.Export.SvebM1b (gpr_of_endAgree gpr_of_projRegs hfw_of_fetch kit_hend_of see_gpr)
open IsaWitness.Release.Export.Walk.Site (ldr_readReadyN)
open IsaWitness.Release.Export.Walk (Ready)
open IsaWitness.Release.Export.SvebM1b (canon_eq_full reachFetchHyp reach_regs site_view)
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

open IsaWitness.Cycle.Proof.S3V2.SeeRetryInv
open CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Step
open CertiFFI.Card.Rules.Release.Export.LineCert
open IsaWitness.Forms.Impl.LdstKit (dbytes loadVal)
open IsaWitness.Release.Export

open IsaWitness.Forms.Impl.Forms.LoadStore IsaWitness.Forms.Impl.LdstKit

private theorem loadRegs_gpr_xzr (Rt : BitVec 5) (v : BitVec 64) (r : Regs) (hRt : Rt.toNat = 31) :
    (IsaWitness.Release.Export.KitLoad.loadRegs Rt v r).gpr = r.gpr := by
  have hw : (IsaWitness.Forms.Impl.Forms.AddSubShift.writeX64 Rt v r).gpr = r.gpr := by
    unfold IsaWitness.Forms.Impl.Forms.AddSubShift.writeX64
    simp [hRt]
  have hs : ∀ q : Regs, (IsaWitness.Forms.Impl.LdstKit.speGPR q).gpr = q.gpr := fun _ => rfl
  unfold IsaWitness.Release.Export.KitLoad.loadRegs
  dsimp only
  split <;> simp only [hs, hw]

theorem loadUXzr {s : State} {pc : BitVec 64} {w : BitVec 32}
    (r : IsaWitness.Release.Export.Walk.Ready s pc w) {f : Form} (D : FormData f)
    (hdata : IsaWitness.Forms.Export.Inventory.fullData f = some D)
    (hcf : classifyForm w = some f)
    (E : IsaWitness.Forms.Impl.BtiStep.ExecSpec D.Fields) (see : Int) (ks : List Nat)
    (hc : D.cases = IsaWitness.Forms.Impl.BtiStep.cases E see ks)
    (x : D.Fields) (hx : D.encode x = w)
    (dsz regsz : Nat) (sg : Bool) (Rn Rt : BitVec 5) (off : BitVec 64)
    (hE : E.prog x = IsaWitness.Forms.Impl.LdstKit.loadUProg dsz regsz sg Rn Rt off)
    (hRt : Rt.toNat = 31) (d : BitVec (dbytes dsz * 8)) (g : LoadView s w see dsz Rn off d) :
    ∃ t, SailCycleV42 Rat s t ∧ t.regs.PSTATE.EL = 0#2 ∧
      LoadPost s t Rt (loadVal dsz regsz sg (Sail.BitVec.castWidth d)) := by
  obtain ⟨c, a, F, B⟩ := r.start
  have H := B.H
  rw [← canon_eq_full I₀ rfl] at H
  have hCL := IsaWitness.Export.C2.cfgAtControlLocal
  have hS4 := IsaWitness.Export.S4.s4_fetchInstr
  have sep := g.sep
  have site : siteLoadUB w see dsz Rn off (seeReset s) := by
    have hspA : Rn.toNat = 31 → ((seeReset s).regs.SP_EL0 != Align_bits (seeReset s).regs.SP_EL0 16) = false := g.sp
    have size := g.size
    have hb : ∀ i < dbytes dsz, (el0ReadByte? (seeReset s)
        (IsaWitness.Release.Export.KitLdpPost.baseVal Rn s.regs + off + BitVec.ofNat 64 i)).isSome :=
      fun i hi => by rw [g.bytes i hi]; rfl
    have hn := g.normal
    have hlow := g.low
    rintro s0 ⟨sF, drawn, reach⟩
    have hsp : s0.regs.SP_EL0 = (seeReset s).regs.SP_EL0 :=
      (IsaWitness.Std.SveV1.prefixView hS4 (reachFetchHyp H) reach).2.2.2.1
    obtain ⟨-, -, hg⟩ := site_view hCL hS4 H reach sep
      (st := { s0 with regs := (Register.SEE.set see s0.regs) }) rfl rfl
    have hbase : IsaWitness.Release.Export.KitLdpPost.baseVal Rn s0.regs = IsaWitness.Release.Export.KitLdpPost.baseVal Rn (seeReset s).regs :=
      IsaWitness.Release.Export.KitLdpPost.baseVal_congr Rn hg hsp
    refine ⟨g.bti s0 ⟨sF, drawn, reach⟩, fun h31 => ?_, fun st D hr hm => ?_⟩
    · unfold IsaWitness.Forms.Impl.LdstKit.spBad
      rw [show (Register.SEE.set see s0.regs).SP_EL0 = s0.regs.SP_EL0 from rfl, hsp, hspA h31,
        Bool.and_false]
    · rw [hbase]
      exact ldr_readReadyN hCL hS4 H reach sep hr hm size hb
        (fun i hi => IsaWitness.Release.Export.SvebLeafFlags.normalLeaf_site hCL hS4 H reach hr hm
          (hn i hi)) hlow _ D
  have arm := armLoadUB (real := Rat) I₀ rfl fullInventory hS4 (fun _ _ h => h)
    H w D hdata hcf E see ks hc x hx dsz regsz sg Rn Rt off hE site
  obtain ⟨t, cyc⟩ := IsaWitness.Release.Export.Walk.Ready.progress r g.nr arm
  obtain ⟨_, h1, h2⟩ := Step.cycle_hops B g.av cyc
  have hcfg : ∀ q, cfgAt t q = cfgAt (seeReset s) q := by
    intro q
    rw [← IsaWitness.Std.Leak.AtEL.Irq.cfgAt_seeReset t q]
    exact (h2.2 q).trans (h1.2 q)
  have hend := kit_hend_of (w := w) H B.hcs B.hWR B.hRS cyc.1
  have hf := hfw_of_fetch B.hfetch
  have hu := loadU_userV1B I₀ rfl
    IsaWitness.Export.C2.cfgAtControlLocal IsaWitness.Export.S4.s4_fetchInstr
    ⟨IsaWitness.Export.CallNoSee.primNoSee_call
      IsaWitness.ModelIface.Step.Export.ModelCallsNoSee.modelCallsNoSee⟩
    (IsaWitness.Release.Export.CanonDraws.canon_seeClean _ rfl) (IsaWitness.Release.Export.CanonDraws.canon_drawsSafe _ rfl Rat)
    H cyc r.el _ hf D hdata hcf E see ks hc
    x hx dsz regsz sg Rn Rt off hE IsaWitness.Release.Export.DrawsPure.pure_AccessDescriptor
    (site) hend
  obtain ⟨sExec, st, t1, v, hp, est, mst, ⟨⟨hfr, hc1⟩, ht, hps⟩, hmt, hpc, ha⟩ :=
    IsaWitness.Release.Export.KitLoad.loadU_stepB I₀ rfl
    IsaWitness.Export.C2.cfgAtControlLocal IsaWitness.Export.S4.s4_fetchInstr
    ⟨IsaWitness.Export.CallNoSee.primNoSee_call
      IsaWitness.ModelIface.Step.Export.ModelCallsNoSee.modelCallsNoSee⟩
    (IsaWitness.Release.Export.CanonDraws.canon_seeClean _ rfl) (IsaWitness.Release.Export.CanonDraws.canon_drawsSafe _ rfl Rat)
    H cyc r.el _ hf D hdata hcf E see ks hc x hx
      dsz regsz sg Rn Rt off hE IsaWitness.Release.Export.DrawsPure.pure_AccessDescriptor
      (fun _ st t => ((∀ q : BitVec 64, q.getLsbD 55 = false →
          Translate.el0ReadByte? t q = Translate.el0ReadByte? (seeReset s) q) ∧
          ∀ q, Translate.cfgAt t q = Translate.cfgAt (seeReset s) q) ∧ t.regs = st.regs ∧ st.regs.PSTATE = s.regs.PSTATE)
      (fun s0 hr => by
        obtain ⟨hb, hsp, hc⟩ := site s0 hr
        refine ⟨hb, hsp, fun st Dc e m => ?_⟩
        obtain ⟨v, t, hrun, hpost⟩ := IsaWitness.Release.Export.KitLoad.plannedReadU_run (hc st Dc e m)
        obtain ⟨sF, drawn, reach⟩ := hr
        have hsv := site_view hCL hS4 H reach sep e m
        obtain ⟨-, cfg, -⟩ := IsaWitness.Std.SveV1.fetchTaken hCL hS4 (reachFetchHyp H) reach
        obtain ⟨-, -, -, -, -, hfr⟩ := hpost.2
        have hc1 : ∀ q, Translate.cfgAt t q = Translate.cfgAt (seeReset s) q := fun q =>
          ((IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchTransport.Facts.cfgAt_regs_only
            st t q hpost.1).trans
          ((IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchTransport.Facts.cfgAt_regs_only
            { s0 with regs := (Register.SEE.set see s0.regs) } st q e).trans
            (IsaWitness.ModelIface.Step.S3Undef.Facts.see_cfgAt s0 _ q))).trans (cfg q)
        exact ⟨v, t, hrun, ⟨fun q hq => (hfr hsv.2.1 q hq).trans (hsv.1 q), hc1⟩, hpost.1, by
          rw [e]; exact (reach_regs hS4 H reach).2.2⟩)
      (fun _ st t h => by rw [h.2.1]; exact ⟨rfl, rfl, rfl⟩)
      InstrFrame.endFp hend
  have fl := IsaWitness.Release.Export.KitL1.nzcv_of_endAgree ha
  rw [(IsaWitness.Release.Export.KitLoad.loadRegs_frame _ _ _).2.2, ht, hps] at fl
  have hg : t.regs.gpr = s.regs.gpr.setIfInBounds Rt.toNat
      (loadVal dsz regsz sg (Sail.BitVec.castWidth d)) := by
    have h0 : t.regs.gpr = s.regs.gpr := by
      rw [gpr_of_endAgree ha, loadRegs_gpr_xzr _ _ _ hRt, ht, est,
        see_gpr, gpr_of_projRegs hp]
      rfl
    rw [h0]
    apply Vector.ext
    intro i hi
    rw [hRt, Vector.getElem_setIfInBounds]
    simp only [show ¬ (31 = i) by omega, ↓reduceIte]
  exact ⟨t, cyc.1, cyc.2.2.2, cyc, logged cyc.1, hu, hpc, hg, fl, fun q hq => by
    rw [IsaWitness.Cycle.Proof.User.Translation.el0ReadByte_of_cfg (fun q => (hcfg q).trans (hc1 q).symm)
      hmt q]
    exact hfr q hq⟩

theorem ldrXzr {s : State} {pc : BitVec 64} {w : BitVec 32}
    (r : Ready s pc w) (x : LdrImmU.Fields) (cf : classifyForm w = some LdrImmU.form)
    (enc : LdrImmU.encode x = w) (rt : x.Rt.toNat = 31)
    (d : BitVec (dbytes (LdrImmU.dsz x) * 8))
    (g : LoadView s w LdrImmU.form.seeIndex (LdrImmU.dsz x) x.Rn (LdrImmU.offset x) d) :
    ∃ t, SailCycleV42 Rat s t ∧ t.regs.PSTATE.EL = 0#2 ∧
      LoadPost s t x.Rt (loadVal (LdrImmU.dsz x) (LdrImmU.regsz x) false (Sail.BitVec.castWidth d)) :=
  loadUXzr r LdrImmU.data rfl cf LdrImmU.execSpec _ _ rfl x enc (LdrImmU.dsz x) (LdrImmU.regsz x)
    false x.Rn x.Rt (LdrImmU.offset x) rfl rt d g

end CertiFFI.Card.Walk
end
