/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Walk.LoadU
public import CertiFFI.Card.Walk.Site.Sites2
public import CertiFFI.Card.Walk.Site.LdpOffF
public import CertiFFI.Card.Walk.Site.Load
public import CertiFFI.Card.Walk.Site.PairCycle
public import CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Step.CycleHop
public import CertiFFI.Card.Rules.Release.Export.LineCert.LdpStp
public import CertiFFI.Card.Rules.Release.Export.LineCert.Rebuild

open IsaWitness.Release.Export.Walk (Ready)
open IsaWitness.Release.Export.CycleKeepsUserSplitPL (userPcall)
open IsaWitness.Release.Export.CycleKeepsUserSplitPT (scallPT)
open IsaWitness.Release.Export.KitLdpPost (baseVal)
open IsaWitness.Release.Export.SvebM1b (PlannedReadPost canon_eq_full reachFetchHyp reach_regs site_view)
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

open CertiFFI.Card.Execution.Proof IsaWitness.Cycle.Proof.S3V2.SeeRetryInv
open CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Step
open CertiFFI.Card.Rules.Release.Export.KitLdpPost
open IsaWitness.Std.Mem.Store

theorem pairState (d e : BitVec 5) (v : BitVec (IsaWitness.Forms.Impl.LdstKit.pbytes2 64 * 8))
    (r : Regs) : (pairRegs d e v r).PSTATE = r.PSTATE := by
  unfold pairRegs
  dsimp only
  have pair (x y : BitVec 64) :
      (IsaWitness.Forms.Impl.Forms.AddSubShift.writeX64 e y
        (IsaWitness.Forms.Impl.Forms.AddSubShift.writeX64 d x r)).PSTATE = r.PSTATE :=
    (KitL1.writeX64_kept e y _).1.trans (KitL1.writeX64_kept d x r).1
  have spe (q : Regs) : (IsaWitness.Forms.Impl.LdstKit.speGPR q).PSTATE = q.PSTATE := rfl
  split <;> simp only [spe, pair]

structure PairGuard (s : State) (w : BitVec 32) (x : LdpOffset.Fields) (lo hi : BitVec 64) : Prop where
  cf : classifyForm w = some LdpOffset.form
  enc : LdpOffset.encode x = w
  sf : x.sf = 1#1
  ov : LdpOffset.ovLDP x = false
  rt : x.Rt.toNat ≠ 31
  rt2 : x.Rt2.toNat ≠ 31
  nr : CardNoRetry.NonRaiserWord w = true
  av : FormAvoidsOkPL @scallPT userPcall fullInventory rebuildAvoid w
  bt : BranchOk s
  sp : x.Rn.toNat = 31 → (s.regs.SP_EL0 != Align_bits s.regs.SP_EL0 16) = false
  view : LineCert.LdpView (IsaWitness.Release.Export.KitLdpPost.baseVal x.Rn s.regs + LdpOffset.offset x) lo hi (seeReset s)

structure PairResult (s t : State) (x : LdpOffset.Fields) (lo hi : BitVec 64) : Prop where
  cycle : UserCycle Rat fullInventory s t
  log : Logged s t
  vec : ∀ i : Fin 32, (t.regs._Z[i]).extractLsb' 0 128 = (s.regs._Z[i]).extractLsb' 0 128
  extra : ExtraKept s.regs t.regs
  pc : t.regs._PC = s.regs._PC + 4#64
  gpr : t.regs.gpr = (s.regs.gpr.setIfInBounds x.Rt.toNat lo).setIfInBounds x.Rt2.toNat hi
  sp : t.regs.SP_EL0 = s.regs.SP_EL0
  flags : t.regs.PSTATE.N = s.regs.PSTATE.N ∧ t.regs.PSTATE.Z = s.regs.PSTATE.Z ∧
    t.regs.PSTATE.C = s.regs.PSTATE.C ∧ t.regs.PSTATE.V = s.regs.PSTATE.V
  frame : ∀ q : BitVec 64, q.getLsbD 55 = false →
    el0ReadByte? t q = el0ReadByte? (seeReset s) q

theorem pairOff {s : State} {pc : BitVec 64} {w : BitVec 32} {x : LdpOffset.Fields}
    {lo hi : BitVec 64} (r : Ready s pc w) (g : PairGuard s w x lo hi) :
    ∃ t, SailCycleV42 Rat s t ∧ t.regs.PSTATE.EL = 0#2 ∧ PairResult s t x lo hi := by
  obtain ⟨c, a, f, B⟩ := r.start
  have H := B.H
  rw [← canon_eq_full I₀ rfl] at H
  have hCL := IsaWitness.Export.C2.cfgAtControlLocal
  have hS4 := IsaWitness.Export.S4.s4_fetchInstr
  have sep := g.view.1
  have site := LineCert.siteLdpB_of_view fullInventory hCL hS4 x lo hi w B.H g.bt g.sp g.view
  have arm := LineCert.armLdpB (real := Rat) I₀ rfl fullInventory hS4 (fun _ _ h => h)
    H w g.cf x g.enc g.sf g.ov lo hi site
  obtain ⟨t, cyc⟩ := CertiFFI.Card.Walk.Ready.progress r g.nr arm
  obtain ⟨_, h1, h2⟩ := Step.cycle_hops B g.av cyc
  have hcfg : ∀ q, cfgAt t q = cfgAt (seeReset s) q := by
    intro q
    rw [← IsaWitness.Std.Leak.AtEL.Irq.cfgAt_seeReset t q]
    exact (h2.2 q).trans (h1.2 q)
  have hend := kit_hend_of (w := w) H B.hcs B.hWR B.hRS cyc.1
  have hf := hfw_of_fetch B.hfetch
  have hu := ldp_userV1B I₀ rfl IsaWitness.Export.C2.cfgAtControlLocal IsaWitness.Export.S4.s4_fetchInstr
    ⟨IsaWitness.Export.CallNoSee.primNoSee_call
      IsaWitness.ModelIface.Step.Export.ModelCallsNoSee.modelCallsNoSee⟩
    (CanonDraws.canon_seeClean _ rfl) (CanonDraws.canon_drawsSafe _ rfl Rat)
    H cyc r.el _ hf g.cf x g.enc g.sf g.ov IsaWitness.Release.Export.DrawsPure.pure_AccessDescriptor
    (fun s0 h => by
      obtain ⟨a, b, c, -, -, f⟩ := site s0 h
      exact ⟨a, b, c, f⟩) hend
  obtain ⟨sExec, st, t1, v, hp, est, mst, ⟨⟨hfr, hc1⟩, hPv, hps, hbe, hlo, hhi⟩, hmt, hpc, ha⟩ :=
    KitLdpSp.ldp_stepB I₀ rfl IsaWitness.Export.C2.cfgAtControlLocal IsaWitness.Export.S4.s4_fetchInstr
    ⟨IsaWitness.Export.CallNoSee.primNoSee_call
      IsaWitness.ModelIface.Step.Export.ModelCallsNoSee.modelCallsNoSee⟩
    (CanonDraws.canon_seeClean _ rfl) (CanonDraws.canon_drawsSafe _ rfl Rat)
      H cyc r.el _ hf g.cf x g.enc g.sf g.ov IsaWitness.Release.Export.DrawsPure.pure_AccessDescriptor
      (fun v st t => ((∀ q : BitVec 64, q.getLsbD 55 = false →
          Translate.el0ReadByte? t q = Translate.el0ReadByte? (seeReset s) q) ∧
          ∀ q, Translate.cfgAt t q = Translate.cfgAt (seeReset s) q) ∧
        PlannedReadPost st (baseVal x.Rn st.regs + Forms.LoadStore.LdpOffset.offset x)
          (IsaWitness.Forms.Impl.LdstKit.pbytes2 64) v t ∧
        st.regs.PSTATE = s.regs.PSTATE ∧
        IsaWitness.Forms.Impl.LdstKit.bigEnd st.regs = false ∧
        v.extractLsb' 0 64 = lo ∧ v.extractLsb' 64 64 = hi)
      (fun s0 hr => by
        obtain ⟨hb, hsp, hl, hbe, hbind, hc⟩ := site s0 hr
        refine ⟨hb, hsp, hl, fun st D e m => ?_⟩
        have hva : baseVal x.Rn st.regs + Forms.LoadStore.LdpOffset.offset x =
            baseVal x.Rn s0.regs + Forms.LoadStore.LdpOffset.offset x := by rw [e, baseVal_see]
        obtain ⟨v, t, hrun, hpost⟩ := plannedRead_run (hc st D e m)
        obtain ⟨sF, drawn, reach⟩ := hr
        have hsv := site_view hCL hS4 H reach sep e m
        obtain ⟨-, cfg, -⟩ := IsaWitness.Std.SveV1.fetchTaken hCL hS4 (reachFetchHyp H) reach
        obtain ⟨-, -, -, -, -, hfr⟩ := hpost.2
        have hc1 : ∀ q, Translate.cfgAt t q = Translate.cfgAt (seeReset s) q := fun q =>
          ((IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchTransport.Facts.cfgAt_regs_only
            st t q hpost.1).trans
          ((IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchTransport.Facts.cfgAt_regs_only
            { s0 with regs := (Register.SEE.set Forms.LoadStore.LdpOffset.form.seeIndex s0.regs) }
                st q e).trans
            (IsaWitness.ModelIface.Step.S3Undef.Facts.see_cfgAt s0 _ q))).trans (cfg q)
        exact ⟨v, t, hrun, ⟨fun q hq => (hfr hsv.2.1 q hq).trans (hsv.1 q), hc1⟩, hva ▸ hpost,
          by rw [e]; exact (reach_regs hS4 H reach).2.2, by rw [e]; exact hbe, hbind st t v e m hpost⟩)
      (fun v st t hpost => by rw [hpost.2.1.1]; exact ⟨rfl, rfl, rfl⟩)
      InstrFrame.endFp hend
  have hg : sExec.regs.gpr = (seeReset s).regs.gpr := gpr_of_projRegs hp
  have fl := KitL1.nzcv_of_endAgree ha
  rw [pairState, hPv.1, hps] at fl
  refine ⟨t, cyc.1, cyc.2.2.2, cyc, logged cyc.1, hu.1.2.2.2.2.2.2, hu.2, hpc, ?_, hu.1.1,
    fl, fun q hq => ?_⟩
  · rw [gpr_of_endAgree ha, P.pairRegs_gpr _ _ _ _ (hPv.1 ▸ hbe) g.rt g.rt2, hPv.1, est,
      see_gpr, hg, hlo, hhi]
    rfl
  · rw [IsaWitness.Cycle.Proof.User.Translation.el0ReadByte_of_cfg (fun q => (hcfg q).trans (hc1 q).symm)
      hmt q]
    exact hfr q hq
end CertiFFI.Card.Walk
end
