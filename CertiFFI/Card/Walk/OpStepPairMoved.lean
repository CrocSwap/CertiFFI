/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.TwoRunPairMoved
public import CertiFFI.Card.Walk.OpStepSys
public import CertiFFI.Card.Walk.Line
public import CertiFFI.Card.Walk.Site.Sites2
public import CertiFFI.Card.Walk.Site.Store
public import CertiFFI.Card.Walk.Site.Load
public import CertiFFI.Card.Walk.Site.PairCycle
public import CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Step.CycleHop
public import CertiFFI.Card.Rules.Release.Export.LineCert.LdpStp
public import CertiFFI.Card.Rules.Release.Export.LineCert.Rebuild

/-! Pairs of registers that move an ordinary pointer: LDP after the load for 32 and 64 bits, LDP before the load for 32 bits, and
STP after the store for 32 bits. The 64-bit forms with SP, and STP after the store for 64 bits, are in OpStepMem and OpStepSys.
The pointer may be SP here, too. The base register is written last. -/
open IsaWitness.Release.Export.S3RebuildCfg (rebuildAvoid)
open IsaWitness.Release.Export.SvebM1b (ExtraKept UserKept UserKeptV1 btiShape_run extraKept_see gpr_of_endAgree gpr_of_projRegs plannedRead_run run_call site_bti userKeptV1_trans userKept_see)
open IsaWitness.Release.Export.Walk (BranchOk)
open IsaWitness.Release.Export.Walk.Pair32 (ldpW_readReady)
open IsaWitness.Release.Export.SvebM1b (BtiShape)
open IsaWitness.Release.Export.Walk (Ready)
open IsaWitness.Release.Export.CycleKeepsUserSplitPL (userPcall)
open IsaWitness.Release.Export.CycleKeepsUserSplitPT (scallPT)
open IsaWitness.Release.Export.ReadReadyView (MachineScope readReady_congr readReady_of_view unalignedReadOk_of_normal)
open IsaWitness.Release.Export.SvebM1b (PlannedReadPost eq_of_bytes plannedRead_view reachFetchHyp run_bump run_choose run_peek run_setRegs run_skip run_test site_mem site_view)
open IsaWitness.Release.Export.Walk (AtExec)
@[expose] public noncomputable section
namespace CertiFFI.Card.Walk.PairMoved
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.UserView
open IsaWitness.ModelIface.Model IsaWitness.Std.Release IsaWitness.Std.Translate
open CertiFFI.Card.Rules.Release.Export
open CertiFFI.Card.Rules.Release.Export.SvebM1b
open CertiFFI.Card.Rules.Release.Export.SvebM1b.P
open CertiFFI.Card.Rules.Release.Export.CycleKeepsUserSplitPT
open CertiFFI.Card.Rules.Release.Export.CycleKeepsUserSplitPL
open CertiFFI.Card.Rules.Release.Export.S3RebuildCfg
open IsaWitness.Release.Export.KitLdpPost
open CertiFFI.Card.Rules.Release.Export.KitLoad
open IsaWitness.Release.Export.ReadReadyView
open CertiFFI.Card.Rules.Release.Export.ReadReadyViewTc
open CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary
open CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Step
open CertiFFI.Card.Walk
open CertiFFI.Card.Walk.Site
open Sail ArmFull ArmFull.Functions
open IsaWitness.Forms.Impl IsaWitness.Forms.Impl.Forms.LoadStore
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

open IsaWitness.Release.Export.TwoRunPairMoved
open IsaWitness.Release.Export.KitStp (stpRegs stpRegs_keep stpRegs_gpr stpRegs_sp stpRegs_frame)
open IsaWitness.Release.Export.SvebM1b (userKept_of_endAgree extraKept_of_endAgree extraKept_trans extraKept_of_prefix)
open CertiFFI.Card.Walk.Pair32 (LdpWView pair8)

structure Registers (g : Vector (BitVec 64) 31) (sp : BitVec 64) (a b : State) : Prop where
  gpr : b.regs.gpr = g
  stack : b.regs.SP_EL0 = sp
  vec : b.regs._Z = a.regs._Z
  extra : ExtraKept a.regs b.regs

structure Completed (g : Vector (BitVec 64) 31) (sp : BitVec 64) (s t : State) : Prop where
  pc : t.regs._PC = s.regs._PC + 4#64
  gpr : t.regs.gpr = g
  stack : t.regs.SP_EL0 = sp
  vec : ∀ i : Fin 32, (t.regs._Z[i]).extractLsb' 0 128 = (s.regs._Z[i]).extractLsb' 0 128
  extra : ExtraKept s.regs t.regs
  flags : t.regs.PSTATE.N = s.regs.PSTATE.N ∧ t.regs.PSTATE.Z = s.regs.PSTATE.Z ∧
    t.regs.PSTATE.C = s.regs.PSTATE.C ∧ t.regs.PSTATE.V = s.regs.PSTATE.V

theorem Registers.finish {g sp} {a b s t : State} {w : BitVec 32}
    (r : Registers g sp a b) (f : Frame s t w a b) : Completed g sp s t := by
  have hu := userKept_of_endAgree (fun l hl => f.agree l hl)
  have hx := extraKept_of_endAgree (fun l hl => f.agree l hl)
  refine ⟨f.pc, (gpr_of_endAgree f.agree).trans r.gpr, hu.1.trans r.stack, ?_, ?_, f.flags⟩
  · intro i
    rw [hu.2.2.2.2.2.2 i, r.vec]
    exact congrFun (congrArg UserRegs.vlow f.proj) i
  · refine extraKept_trans (⟨rfl, rfl, rfl, rfl, rfl⟩ : ExtraKept s.regs (seeReset s).regs) ?_
    exact extraKept_trans (extraKept_of_prefix f.proj f.ps) (extraKept_trans r.extra hx)

def address (post : Bool) (base off : BitVec 64) := if !post then base + off else base

def pairGpr (g : Vector (BitVec 64) 31) (rn d e : BitVec 5) (lo hi : BitVec 32) (back : BitVec 64) :=
  let g' := (g.setIfInBounds d.toNat (Sail.BitVec.zeroExtend lo 64)).setIfInBounds
    e.toNat (Sail.BitVec.zeroExtend hi 64)
  if rn.toNat ≠ 31 then g'.setIfInBounds rn.toNat back else g'

structure ReadEnd (s b : State) : Prop where
  read : ∃ u, b.mem = u.mem ∧
    (∀ q : BitVec 64, q.getLsbD 55 = false → el0ReadByte? u q = el0ReadByte? (seeReset s) q) ∧
    ∀ q, cfgAt u q = cfgAt (seeReset s) q

def pairX (q : Vector (BitVec 64) 31) (x : LdpPost.Fields) (lo hi back : BitVec 64) :=
  let g := (q.setIfInBounds x.Rt.toNat lo).setIfInBounds x.Rt2.toNat hi
  if x.Rn.toNat = 31 then g else g.setIfInBounds x.Rn.toNat back

theorem loadX {s : State} {pc : BitVec 64} {w : BitVec 32} (r : Ready s pc w)
    (nr : IsaWitness.Release.Export.CardNoRetry.NonRaiserWord w = true)
    (av : FormAvoidsOkPL @scallPT userPcall fullInventory rebuildAvoid w)
    (bt : BranchOk s) (x : LdpPost.Fields) (cf : classifyForm w = some LdpPost.form)
    (enc : LdpPost.encode x = w)
    (sf : x.sf = 1#1) (wb : LdpPost.ovWB x = false) (ov : LdpPost.ovLDP x = false)
    (lo hi : BitVec 64)
    (sp : x.Rn.toNat = 31 → (s.regs.SP_EL0 != Align_bits s.regs.SP_EL0 16) = false)
    (view : LineCert.LdpView (baseVal x.Rn s.regs) lo hi (seeReset s)) :
    ∃ t, UserCycle Rat fullInventory s t ∧
      Completed (pairX s.regs.gpr x lo hi (baseVal x.Rn s.regs + LdpPost.offset x))
        (if x.Rn.toNat = 31 then baseVal x.Rn s.regs + LdpPost.offset x else s.regs.SP_EL0) s t ∧
      ∀ q : BitVec 64, q.getLsbD 55 = false → el0ReadByte? t q = el0ReadByte? (seeReset s) q := by
  let effect := fun a b => Registers (pairX s.regs.gpr x lo hi (baseVal x.Rn s.regs + LdpPost.offset x))
    (if x.Rn.toNat = 31 then baseVal x.Rn s.regs + LdpPost.offset x else s.regs.SP_EL0) a b ∧ ReadEnd s b
  obtain ⟨c, acc, F, B⟩ := r.start
  have H := B.H
  have hCL := IsaWitness.Export.C2.cfgAtControlLocal
  have hS4 := IsaWitness.Export.S4.s4_fetchInstr
  let see := LdpPost.form.seeIndex
  have site := LineCert.siteLdpPost_of_view fullInventory hCL hS4 x lo hi w H bt sp view
  have sep := view.1
  have go : ∀ a, AtExec s w a → ∀ p, BtiShape see [] (ldpPostProg x) p →
      ∃ b, p.run a = .ok () b ∧ Mid effect a b := by
    intro a hr p hp
    obtain ⟨hbti, hs, hlse, hbe, bind, ready⟩ := site a hr
    obtain ⟨sF, draw, reach⟩ := hr
    obtain ⟨z, hz, ez, mz⟩ := btiShape_run _ _ _ _ hp a (fun t e => by
      unfold btiFault at hbti ⊢; rw [e]; exact hbti)
    obtain ⟨st, v, u, b, est, mst, hv, hok, hmem, hreg⟩ :=
      postLoad_run x.Rn x.Rt x.Rt2 (LdpPost.offset x) z
        (fun h => by rw [ez]; exact hs h) (by rw [ez]; exact hlse)
        IsaWitness.Release.Export.DrawsPure.pure_AccessDescriptor
        (fun v st t => PlannedReadPost st (baseVal x.Rn a.regs)
          (IsaWitness.Forms.Impl.LdstKit.pbytes2 64) v t)
        (fun st D eq m => by
          rw [ez, baseVal_see]
          exact plannedRead_run (ready st D (eq.trans ez) (m.trans mz)))
    have hr := est.trans ez
    have hm := mst.trans mz
    obtain ⟨e1,e2⟩ := bind st u v hr hm hv
    have hg : (Register.SEE.set see a.regs).gpr = s.regs.gpr := by
      rw [← hr]; exact (site_view hCL hS4 H reach sep hr hm).2.2
    have hsp : (Register.SEE.set see a.regs).SP_EL0 = s.regs.SP_EL0 :=
      (IsaWitness.Std.SveV1.prefixView hS4 (reachFetchHyp H) reach).2.2.2.1
    rw [hv.1, est, ez, baseVal_congr x.Rn hg hsp] at hreg
    refine ⟨b, hz.trans hok, ?_⟩
    constructor
    · rw [hreg, (postRegs_frame _ _ _ _ _ _).1]; rfl
    · rw [hreg, (postRegs_frame _ _ _ _ _ _).2.1]; rfl
    · rw [hreg, postRegs_pstate]; rfl
    · refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩
      · rw [hreg, postRegs_gpr, pair_gpr _ _ _ _ hbe, hg, e1, e2]; rfl
      · rw [hreg, postRegs_sp, hsp]
      · rw [hreg, postRegs_z]; rfl
      · rw [hreg]; exact extraKept_trans (extraKept_see _ _) (extraKept_postRegs _ _ _ _ _ _)
      · have hsv := site_view hCL hS4 H reach sep (est.trans ez) (mst.trans mz)
        obtain ⟨-, cfg, -⟩ := IsaWitness.Std.SveV1.fetchTaken hCL hS4 (reachFetchHyp H) reach
        obtain ⟨-, -, -, -, -, hfr⟩ := hv.2
        constructor
        refine ⟨u, hmem, fun q hq => (hfr hsv.2.1 q hq).trans (hsv.1 q), fun q => ?_⟩
        exact ((IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchTransport.Facts.cfgAt_regs_only
          st u q hv.1).trans
          ((IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchTransport.Facts.cfgAt_regs_only
            { a with regs := Register.SEE.set see a.regs } st q (est.trans ez)).trans
            (IsaWitness.ModelIface.Step.S3Undef.Facts.see_cfgAt a _ q))).trans (cfg q)
  obtain ⟨t, cyc, a, b, f, regs, rd⟩ := straight r nr av LdpPost.data rfl cf x enc
    (BtiShape see [] (ldpPostProg x)) (ldpPost_shape x sf wb ov Rat) effect go
  refine ⟨t, cyc, regs.finish f, ?_⟩
  obtain ⟨u, hm, fr, cfg⟩ := rd.read
  intro q hq
  rw [IsaWitness.Cycle.Proof.User.Translation.el0ReadByte_of_cfg
    (fun q => (f.cfg q).trans (cfg q).symm) (f.mem.trans hm) q]
  exact fr q hq

theorem loadW {s : State} {pc : BitVec 64} {w : BitVec 32} (r : Ready s pc w)
    (nr : IsaWitness.Release.Export.CardNoRetry.NonRaiserWord w = true)
    (av : FormAvoidsOkPL @scallPT userPcall fullInventory rebuildAvoid w)
    (bt : BranchOk s) {form : Form} (D : FormData form)
    (data : IsaWitness.Forms.Export.Inventory.fullData form = some D)
    (cf : classifyForm w = some form) (x : D.Fields) (enc : D.encode x = w)
    (rn d e : BitVec 5) (off : BitVec 64) (post tc : Bool)
    (shape : ∀ k ∈ D.cases, BtiShape form.seeIndex []
      (IsaWitness.Forms.Impl.LdstKit.pairLoadProg 32 false rn d e off post true false false tc) (k.prog Rat x))
    (lo hi : BitVec 32)
    (sp : rn.toNat = 31 → (s.regs.SP_EL0 != Align_bits s.regs.SP_EL0 16) = false)
    (view : LdpWView (address post (baseVal rn s.regs) off) lo hi (seeReset s)) :
    ∃ t, UserCycle Rat fullInventory s t ∧
      Completed (pairGpr s.regs.gpr rn d e lo hi (baseVal rn s.regs + off))
        (if rn.toNat = 31 then baseVal rn s.regs + off else s.regs.SP_EL0) s t ∧
      ∀ q : BitVec 64, q.getLsbD 55 = false → el0ReadByte? t q = el0ReadByte? (seeReset s) q := by
  let effect := fun a b => Registers (pairGpr s.regs.gpr rn d e lo hi (baseVal rn s.regs + off))
    (if rn.toNat = 31 then baseVal rn s.regs + off else s.regs.SP_EL0) a b ∧ ReadEnd s b
  obtain ⟨c, acc, F, B⟩ := r.start
  have H := B.H
  have hCL := IsaWitness.Export.C2.cfgAtControlLocal
  have hS4 := IsaWitness.Export.S4.s4_fetchInstr
  let see := form.seeIndex
  let body := IsaWitness.Forms.Impl.LdstKit.pairLoadProg 32 false rn d e off post true false false tc
  obtain ⟨sep, hb, hn, hlow⟩ := view
  have go : ∀ a, AtExec s w a → ∀ p, BtiShape see [] body p →
      ∃ b, p.run a = .ok () b ∧ Mid effect a b := by
    intro a hr p hp
    obtain ⟨sf, draw, reach⟩ := hr
    have hbti := site_bti hS4 see H reach bt
    obtain ⟨-, -, -, hbe, hlse⟩ := site_mem see H reach
    have hspA : rn.toNat = 31 → IsaWitness.Forms.Impl.LdstKit.spBad
        (Register.SEE.set see a.regs) = false := fun h31 => by
      have hsp := (IsaWitness.Std.SveV1.prefixView hS4 (reachFetchHyp H) reach).2.2.2.1
      unfold IsaWitness.Forms.Impl.LdstKit.spBad
      rw [show (Register.SEE.set see a.regs).SP_EL0 = a.regs.SP_EL0 from rfl, hsp,
        show (seeReset s).regs.SP_EL0 = s.regs.SP_EL0 from rfl, sp h31, Bool.and_false]
    obtain ⟨z, hz, ez, mz⟩ := btiShape_run _ _ _ _ hp a (fun t e => by
      unfold btiFault at hbti ⊢; rw [e]; exact hbti)
    have hbase : baseVal rn a.regs = baseVal rn (seeReset s).regs := by
      have hg : a.regs.gpr = (seeReset s).regs.gpr :=
        (site_view hCL hS4 H reach sep (st := { a with regs := Register.SEE.set see a.regs }) rfl rfl).2.2
      have hsp := (IsaWitness.Std.SveV1.prefixView hS4 (reachFetchHyp H) reach).2.2.2.1
      exact baseVal_congr rn hg hsp
    have hbase_s : address post (baseVal rn a.regs) off =
        address post (baseVal rn s.regs) off := by
      rw [hbase]; unfold seeReset; rw [baseVal_see]
    obtain ⟨st, v, u, b, est, mst, ⟨hv, hveq⟩, hok, hmem, hreg⟩ :=
      pairLoadW_run rn d e off post tc z
        (fun h => by rw [ez]; exact hspA h) (by rw [ez]; exact hlse)
        IsaWitness.Release.Export.DrawsPure.pure_AccessDescriptor
        (fun v st t => PlannedReadPost st (address post (baseVal rn s.regs) off)
          (IsaWitness.Forms.Impl.LdstKit.pbytes2 32) v t ∧ v = (pair8 lo hi).cast (by decide))
        (fun st D e m => by
          have hst_e : st.regs = Register.SEE.set see a.regs := e.trans ez
          have hst_m : st.mem = a.mem := m.trans mz
          have hrr := ldpW_readReady hCL hS4 H reach sep hst_e hst_m
            (fun i hi => by rw [hb i hi]; rfl)
            (fun i hi => IsaWitness.Release.Export.SvebLeafFlags.normalLeaf_site
              hCL hS4 H reach hst_e hst_m (hn i hi))
            hlow tc D
          have hva_z : address post (baseVal rn z.regs) off =
              address post (baseVal rn s.regs) off := by
            rw [ez, baseVal_see, hbase_s]
          unfold address at hva_z
          rw [hva_z]
          have hrr' : IsaWitness.Std.Leak.ReadReady st
              (address post (baseVal rn s.regs) off)
              (IsaWitness.Forms.Impl.Mem.accGPR0 .MemOp_LOAD false false tc D z.regs)
              (IsaWitness.Forms.Impl.LdstKit.pbytes2 32) true := by
            rw [ez]; exact hrr
          obtain ⟨v, t, hrun, postRead⟩ := plannedRead_run hrr'
          obtain ⟨rd, dis, -⟩ := site_view hCL hS4 H reach sep hst_e hst_m
          have hr' : ∀ i < 8, (el0ReadByte? st (address post (baseVal rn s.regs) off +
              BitVec.ofNat 64 i)).isSome := fun i hi => by rw [rd, hb i hi]; rfl
          have pv := plannedRead_view (n := 8) (v := v) postRead dis hr' (fun _ i hi =>
            unalignedReadOk_of_normal (hr' i hi)
              (IsaWitness.Release.Export.SvebLeafFlags.normalLeaf_site
                hCL hS4 H reach hst_e hst_m (hn i hi)))
          have hve : (v : BitVec (8 * 8)) = pair8 lo hi := eq_of_bytes fun i hi' =>
            Option.some.inj ((pv i hi').symm.trans ((rd _).trans (hb i hi')))
          exact ⟨v, t, hrun, postRead, hve⟩)
    rw [hv.1, est, ez, baseVal_see, hbase] at hreg
    unfold seeReset at hreg
    rw [baseVal_see] at hreg

    let R := Register.SEE.set see a.regs
    let addr := baseVal rn s.regs + off
    obtain ⟨ep, eb, es, esp, ev, ex⟩ := loaded_frame d e v R
    obtain ⟨wp, wb, _⟩ := stpRegs_frame rn true addr (loaded d e v R)
    obtain ⟨ws, wv, wx⟩ := IsaWitness.Release.Export.KitStp.stpRegs_keep rn true addr (loaded d e v R)
    have hg : R.gpr = s.regs.gpr :=
      (site_view hCL hS4 H reach sep (st := { a with regs := R }) rfl rfl).2.2
    have hs : R.SP_EL0 = s.regs.SP_EL0 := (IsaWitness.Std.SveV1.prefixView hS4 (reachFetchHyp H) reach).2.2.2.1
    refine ⟨b, hz.trans hok, ?_⟩
    constructor
    · rw [hreg]; exact wp.trans ep
    · rw [hreg]; exact wb.trans eb
    · rw [hreg]; exact ws.trans es
    · refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩
      · rw [hreg, stpRegs_gpr, loaded_gpr d e lo hi v R hbe hveq, hg]
        simp only [pairGpr, true_and]
      · rw [hreg, stpRegs_sp, esp, hs]
        simp only [true_and]
      · rw [hreg]; exact wv.trans ev
      · rw [hreg]; exact extraKept_trans (extraKept_see _ _) (extraKept_trans ex wx)
      · have hsv := site_view hCL hS4 H reach sep (est.trans ez) (mst.trans mz)
        obtain ⟨-, cfg, -⟩ := IsaWitness.Std.SveV1.fetchTaken hCL hS4 (reachFetchHyp H) reach
        obtain ⟨-, -, -, -, -, hfr⟩ := hv.2
        constructor
        refine ⟨u, hmem, fun q hq => (hfr hsv.2.1 q hq).trans (hsv.1 q), fun q => ?_⟩
        exact ((IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchTransport.Facts.cfgAt_regs_only
          st u q hv.1).trans
          ((IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchTransport.Facts.cfgAt_regs_only
            { a with regs := Register.SEE.set see a.regs } st q (est.trans ez)).trans
            (IsaWitness.ModelIface.Step.S3Undef.Facts.see_cfgAt a _ q))).trans (cfg q)
  obtain ⟨t, cyc, a, b, f, regs, rd⟩ := straight r nr av D data cf x enc _ shape effect go
  refine ⟨t, cyc, regs.finish f, ?_⟩
  obtain ⟨u, hm, fr, cfg⟩ := rd.read
  intro q hq
  rw [IsaWitness.Cycle.Proof.User.Translation.el0ReadByte_of_cfg
    (fun q => (f.cfg q).trans (cfg q).symm) (f.mem.trans hm) q]
  exact fr q hq

open IsaWitness.Release.Export.KitStp (stpLEW stpDataW stpDataW_le)
open IsaWitness.Release.Export.KitMem (InFoot PlannedWritePost)
open IsaWitness.Forms.Impl.LdstKit (storeData)
open IsaWitness.Release.Export.KitStore (storeData_congr)
open CertiFFI.Card.Rules.Release.Export.WriteReadyViewAF
attribute [local instance] IsaWitness.ModelIface.Step.StepFacts.Arch_ArchFacts_Memory_Internal_StorePair_Facts

def Stored (s t : State) (va : BitVec 64) (v : BitVec (8 * 8)) : Prop :=
  (∀ q : BitVec 64, q.getLsbD 55 = false → ¬ InFoot va 8 q →
      el0ReadByte? t q = el0ReadByte? (seeReset s) q) ∧
  ∀ j < 8, el0ReadByte? t (va + BitVec.ofNat 64 j) = some (v.extractLsb' (8 * j) 8)

theorem storeW {s : State} {pc : BitVec 64} {w : BitVec 32} (r : Ready s pc w)
    {form : Form} (D : FormData form)
    (data : IsaWitness.Forms.Export.Inventory.fullData form = some D)
    (cf : classifyForm w = some form) (x : D.Fields) (enc : D.encode x = w)
    (rn d e : BitVec 5) (off : BitVec 64) (post tc : Bool)
    (shape : ∀ k ∈ D.cases, BtiShape form.seeIndex []
      (IsaWitness.Forms.Impl.LdstKit.pairStoreProg 32 rn d e off post true false false tc) (k.prog Rat x))
    (va : BitVec 64) (ea : address post (baseVal rn s.regs) off = va)
    (g : WriteHalfGuard s w rn va 8) :
    ∃ t, UserCycle Rat fullInventory s t ∧
      Completed (if rn.toNat ≠ 31 then s.regs.gpr.setIfInBounds rn.toNat (baseVal rn s.regs + off) else s.regs.gpr)
        (if rn.toNat = 31 then baseVal rn s.regs + off else s.regs.SP_EL0) s t ∧
      Stored s t va (stpLEW (storeData 32 d s.regs) (storeData 32 e s.regs)) := by
  let effect := fun a b => Registers
    (if rn.toNat ≠ 31 then s.regs.gpr.setIfInBounds rn.toNat (baseVal rn s.regs + off) else s.regs.gpr)
    (if rn.toNat = 31 then baseVal rn s.regs + off else s.regs.SP_EL0) a b ∧
    ∀ t, Frame s t w a b → Stored s t va (stpLEW (storeData 32 d s.regs) (storeData 32 e s.regs))
  have sep := g.sep
  have bt := g.bt
  have sp := g.sp
  obtain ⟨c, acc, F, B⟩ := r.start
  have H := B.H
  have hCL := IsaWitness.Export.C2.cfgAtControlLocal
  have hS4 := IsaWitness.Export.S4.s4_fetchInstr
  let see := form.seeIndex
  let body := IsaWitness.Forms.Impl.LdstKit.pairStoreProg 32 rn d e off post true false false tc
  have go : ∀ a, AtExec s w a → ∀ p, BtiShape see [] body p →
      ∃ b, p.run a = .ok () b ∧ Mid effect a b := by
    intro a hr p hp
    obtain ⟨sf, draw, reach⟩ := hr
    have hbti := site_bti hS4 see H reach bt
    obtain ⟨-, -, -, hbe, hlse⟩ := site_mem see H reach
    have hspA : rn.toNat = 31 → IsaWitness.Forms.Impl.LdstKit.spBad
        (Register.SEE.set see a.regs) = false := fun h31 => by
      have hsp := (IsaWitness.Std.SveV1.prefixView hS4 (reachFetchHyp H) reach).2.2.2.1
      unfold IsaWitness.Forms.Impl.LdstKit.spBad
      rw [show (Register.SEE.set see a.regs).SP_EL0 = a.regs.SP_EL0 from rfl, hsp,
        show (seeReset s).regs.SP_EL0 = s.regs.SP_EL0 from rfl, sp h31, Bool.and_false]
    obtain ⟨z, hz, ez, mz⟩ := btiShape_run _ _ _ _ hp a (fun t e => by
      unfold btiFault at hbti ⊢; rw [e]; exact hbti)
    have hbase : baseVal rn a.regs = baseVal rn (seeReset s).regs := by
      have hg : a.regs.gpr = (seeReset s).regs.gpr :=
        (site_view hCL hS4 H reach sep (st := { a with regs := Register.SEE.set see a.regs }) rfl rfl).2.2
      have hsp := (IsaWitness.Std.SveV1.prefixView hS4 (reachFetchHyp H) reach).2.2.2.1
      exact baseVal_congr rn hg hsp
    have bz : baseVal rn z.regs = baseVal rn s.regs := by
      rw [ez, baseVal_see, hbase]; unfold seeReset; rw [baseVal_see]
    obtain ⟨st, u, b, est, mst, hv, hok, hmem, hreg⟩ :=
      storeW_run rn d e off post tc z
        (fun h => by rw [ez]; exact hspA h) (by rw [ez]; exact hlse)
        IsaWitness.Release.Export.DrawsPure.pure_AccessDescriptor
        (fun st t => PlannedWritePost st va 8 (stpDataW d e st.regs) t)
        (fun st D eq m => by
          have hst_e : st.regs = Register.SEE.set see a.regs := eq.trans ez
          have hst_m : st.mem = a.mem := m.trans mz
          have ready := store_writeReady_normal_af hCL hS4 H reach hst_e hst_m
            g.wr (fun i hi => IsaWitness.Release.Export.SvebLeafFlags.normalLeaf_site
              hCL hS4 H reach hst_e hst_m (g.normal i hi))
            (by decide) (pair := true) (fun _ => Or.inl rfl) g.low tc D
          obtain ⟨u, hrun, hpost⟩ := IsaWitness.Release.Export.KitStore.writePCallHalf_post ready rfl rfl g.al
            (stpDataW d e st.regs)
          refine ⟨u, ?_, hpost⟩
          unfold address at ea
          rw [bz, ea, ← eq]
          exact hrun)
    have hr : st.regs = Register.SEE.set see a.regs := est.trans ez
    have hm : st.mem = a.mem := mst.trans mz
    have hg : st.regs.gpr = s.regs.gpr := (site_view hCL hS4 H reach sep hr hm).2.2
    have hs : st.regs.SP_EL0 = s.regs.SP_EL0 := by
      rw [hr]; exact (IsaWitness.Std.SveV1.prefixView hS4 (reachFetchHyp H) reach).2.2.2.1
    rw [bz, hv.1] at hreg
    let addr := baseVal rn s.regs + off
    obtain ⟨wp, wb, _⟩ := stpRegs_frame rn true addr st.regs
    obtain ⟨ws, wv, wx⟩ := IsaWitness.Release.Export.KitStp.stpRegs_keep rn true addr st.regs
    refine ⟨b, hz.trans hok, ?_⟩
    constructor
    · rw [hreg, wp, hr]; rfl
    · rw [hreg, wb, hr]; rfl
    · rw [hreg, ws, hr]; rfl
    · refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩
      · rw [hreg, stpRegs_gpr, hg]; simp only [true_and]
      · rw [hreg, stpRegs_sp, hs]; simp only [true_and]
      · rw [hreg, wv, hr]; rfl
      · rw [hreg]
        exact extraKept_trans (by rw [hr]; exact extraKept_see _ _) wx
      · intro t f
        have be : IsaWitness.Forms.Impl.LdstKit.bigEnd st.regs = false := by rw [hr]; exact hbe
        rw [stpDataW_le _ _ _ be, storeData_congr 32 d hg, storeData_congr 32 e hg] at hv
        exact bytes_of_store hCL hS4 H reach sep hr hm hv g.na (f.mem.trans hmem) f.cfg
  obtain ⟨t, cyc, a, b, f, regs, done⟩ := straight r g.nr g.av D data cf x enc _ shape effect go
  exact ⟨t, cyc, regs.finish f, done t f⟩

end CertiFFI.Card.Walk.PairMoved
end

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

open IsaWitness.Release.Export.SvebM1b (formAvoidsOkPL_append_left pair16)
open IsaWitness.Release.Export.SvebM1b (BtiShape)
open CertiFFI.Card.Walk.PairMoved (pairGpr)
set_option maxRecDepth 20000
set_option maxHeartbeats 2000000
theorem stepLdpPostXTimed {E : Env} (good : E.Safe) (det : CodeDet E.code)
    {pc nextPC : BitVec 64} {w nextW : BitVec 32}
    {s₀ : State} {g : Vector (BitVec 64) 31} {sp : BitVec 64}
    {fl : Option (BitVec 4)} {V : Bytes} {lo hi b : BitVec 64}
    (x : LdpPost.Fields)
    (mem : E.code pc w) (nextMem : E.code nextPC nextW) (hw : Continues w)
    (nr : IsaWitness.Release.Export.CardNoRetry.NonRaiserWord w = true)
    (hnext : pc + 4#64 = nextPC)
    (cf : classifyForm w = some LdpPost.form)
    (enc : LdpPost.encode x = w)
    (sf : x.sf = 1#1) (wb : LdpPost.ovWB x = false) (ov : LdpPost.ovLDP x = false)
    (addr : baseOf g sp x.Rn = b) (hsp : stackOK sp x.Rn)
    (read : ReadOK s₀ V b 16 (pair16 lo hi)) :
    Timed 1 E pc nextPC (atState s₀ g sp fl V)
      (atState s₀ (if x.Rn.toNat = 31 then (g.setIfInBounds x.Rt.toNat lo).setIfInBounds x.Rt2.toNat hi
        else ((g.setIfInBounds x.Rt.toNat lo).setIfInBounds x.Rt2.toNat hi).setIfInBounds
          x.Rn.toNat (b + LdpPost.offset x))
        (if x.Rn.toNat = 31 then b + LdpPost.offset x else sp) fl V) := by
  intro s hAt hSt
  obtain ⟨atPC, w', mem', cur'⟩ := hAt
  have heq : w' = w := det pc w' w mem' mem
  subst heq
  have base : IsaWitness.Release.Export.KitLdpPost.baseVal x.Rn s.regs = b := by
    rw [baseVal_of_atState hSt, addr]
  obtain ⟨t, cyc, r, fr⟩ := PairMoved.loadX cur'.ready nr (formAvoidsOkPL_append_left hw.av)
    cur'.bt x cf enc sf wb ov lo hi (by rw [hSt.2.2.1]; exact hsp)
    (by rw [base]; exact ldpView_of_atState cur' hSt read)
  have hp : t.regs._PC = nextPC := by rw [r.pc, atPC, hnext]
  obtain ⟨run, hAt'⟩ := stepNoWrite good mem nextMem atPC cur' hw cyc hp
    r.extra r.vec (fun q hq => fr q hq)
  refine ⟨t, .succ cyc (.zero _), run, hAt', hSt.1.trans run.walk, ?_, ?_,
    flagsMatch_of_eq hSt.2.2.2.1 r.flags.1 r.flags.2.1 r.flags.2.2.1 r.flags.2.2.2, ?_⟩
  · rw [r.gpr, hSt.2.1, base]; rfl
  · rw [r.stack, hSt.2.2.1, base]
  · intro q hq
    rw [IsaWitness.Release.Export.Walk.Site.el0ReadByte_seeReset, fr q hq.low]
    exact hSt.2.2.2.2 q hq

theorem stepLdpPostWTimed {E : Env} (good : E.Safe) (det : CodeDet E.code)
    {pc nextPC : BitVec 64} {w nextW : BitVec 32}
    {s₀ : State} {g : Vector (BitVec 64) 31} {sp : BitVec 64}
    {fl : Option (BitVec 4)} {V : Bytes} {lo hi : BitVec 32} {b : BitVec 64}
    (x : LdpPost.Fields)
    (mem : E.code pc w) (nextMem : E.code nextPC nextW) (hw : Continues w)
    (nr : IsaWitness.Release.Export.CardNoRetry.NonRaiserWord w = true)
    (hnext : pc + 4#64 = nextPC)
    (cf : classifyForm w = some LdpPost.form)
    (enc : LdpPost.encode x = w)
    (sf : x.sf = 0#1) (wb : LdpPost.ovWB x = false) (ov : LdpPost.ovLDP x = false)
    (addr : baseOf g sp x.Rn = b) (hsp : stackOK sp x.Rn)
    (read : ReadOK s₀ V b 8 (Pair32.pair8 lo hi)) :
    Timed 1 E pc nextPC (atState s₀ g sp fl V)
      (atState s₀ (pairGpr g x.Rn x.Rt x.Rt2 lo hi (b + LdpPost.offset x))
        (if x.Rn.toNat = 31 then b + LdpPost.offset x else sp) fl V) := by
  intro s hAt hSt
  obtain ⟨atPC, w', mem', cur'⟩ := hAt
  have heq : w' = w := det pc w' w mem' mem
  subst heq
  have base : IsaWitness.Release.Export.KitLdpPost.baseVal x.Rn s.regs = b := by
    rw [baseVal_of_atState hSt, addr]
  let see := LdpPost.form.seeIndex
  let body := IsaWitness.Forms.Impl.LdstKit.pairLoadProg 32 false x.Rn x.Rt x.Rt2
    (LdpPost.offset x) true true false false (LdpPost.tc x)
  have hdsz : LdpPost.dsz x = 32 := by simp [LdpPost.dsz, sf]
  have shape : ∀ k ∈ LdpPost.data.cases, BtiShape see [] body (k.prog Rat x) := by
    intro k hk
    rcases List.mem_cons.mp hk with rfl | h
    · exact ⟨false, by simp [IsaWitness.Forms.Impl.EodCases.caseB, LdpPost.D,
        wb, ov, hdsz, IsaWitness.Forms.Impl.LdstKit.pairOverlapLD,
        IsaWitness.Forms.Impl.LdstKit.ldpOverlap, IsaWitness.Forms.Impl.EodCases.eodW, body]; rfl⟩
    · rcases List.mem_cons.mp h with rfl | h
      · exact ⟨true, by simp [IsaWitness.Forms.Impl.EodCases.caseB, LdpPost.D,
          wb, ov, hdsz, IsaWitness.Forms.Impl.LdstKit.pairOverlapLD,
          IsaWitness.Forms.Impl.LdstKit.ldpOverlap, IsaWitness.Forms.Impl.EodCases.eodW,
          IsaWitness.Forms.Impl.EodCases.bteCall, body]; rfl⟩
      · cases h
  obtain ⟨t, cyc, r, fr⟩ := PairMoved.loadW cur'.ready nr (formAvoidsOkPL_append_left hw.av)
    cur'.bt LdpPost.data rfl cf x enc x.Rn x.Rt x.Rt2 (LdpPost.offset x) true (LdpPost.tc x)
    shape lo hi (by rw [hSt.2.2.1]; exact hsp)
    (by rw [base]; exact ldpWView_of_atState cur' hSt read)
  have hp : t.regs._PC = nextPC := by rw [r.pc, atPC, hnext]
  obtain ⟨run, hAt'⟩ := stepNoWrite good mem nextMem atPC cur' hw cyc hp
    r.extra r.vec (fun q hq => fr q hq)
  refine ⟨t, .succ cyc (.zero _), run, hAt', hSt.1.trans run.walk, ?_, ?_,
    flagsMatch_of_eq hSt.2.2.2.1 r.flags.1 r.flags.2.1 r.flags.2.2.1 r.flags.2.2.2, ?_⟩
  · rw [r.gpr, hSt.2.1, base]
  · rw [r.stack, hSt.2.2.1, base]
  · intro q hq
    rw [IsaWitness.Release.Export.Walk.Site.el0ReadByte_seeReset, fr q hq.low]
    exact hSt.2.2.2.2 q hq

theorem stepLdpPreWTimed {E : Env} (good : E.Safe) (det : CodeDet E.code)
    {pc nextPC : BitVec 64} {w nextW : BitVec 32}
    {s₀ : State} {g : Vector (BitVec 64) 31} {sp : BitVec 64}
    {fl : Option (BitVec 4)} {V : Bytes} {lo hi : BitVec 32} {b : BitVec 64}
    (x : LdpPre.Fields)
    (mem : E.code pc w) (nextMem : E.code nextPC nextW) (hw : Continues w)
    (nr : IsaWitness.Release.Export.CardNoRetry.NonRaiserWord w = true)
    (hnext : pc + 4#64 = nextPC)
    (cf : classifyForm w = some LdpPre.form)
    (enc : LdpPre.encode x = w)
    (sf : x.sf = 0#1) (wb : LdpPre.ovWB x = false) (ov : LdpPre.ovLDP x = false)
    (addr : baseOf g sp x.Rn + LdpPre.offset x = b) (hsp : stackOK sp x.Rn)
    (read : ReadOK s₀ V b 8 (Pair32.pair8 lo hi)) :
    Timed 1 E pc nextPC (atState s₀ g sp fl V)
      (atState s₀ (pairGpr g x.Rn x.Rt x.Rt2 lo hi (b))
        (if x.Rn.toNat = 31 then b else sp) fl V) := by
  intro s hAt hSt
  obtain ⟨atPC, w', mem', cur'⟩ := hAt
  have heq : w' = w := det pc w' w mem' mem
  subst heq
  have base : IsaWitness.Release.Export.KitLdpPost.baseVal x.Rn s.regs + LdpPre.offset x = b := by
    rw [baseVal_of_atState hSt, addr]
  let see := LdpPre.form.seeIndex
  let body := IsaWitness.Forms.Impl.LdstKit.pairLoadProg 32 false x.Rn x.Rt x.Rt2
    (LdpPre.offset x) false true false false (LdpPre.tc x)
  have hdsz : LdpPre.dsz x = 32 := by simp [LdpPre.dsz, sf]
  have shape : ∀ k ∈ LdpPre.data.cases, BtiShape see [] body (k.prog Rat x) := by
    intro k hk
    rcases List.mem_cons.mp hk with rfl | h
    · exact ⟨false, by simp [IsaWitness.Forms.Impl.EodCases.caseB, LdpPre.D,
        wb, ov, hdsz, IsaWitness.Forms.Impl.LdstKit.pairOverlapLD,
        IsaWitness.Forms.Impl.LdstKit.ldpOverlap, IsaWitness.Forms.Impl.EodCases.eodW, body]; rfl⟩
    · rcases List.mem_cons.mp h with rfl | h
      · exact ⟨true, by simp [IsaWitness.Forms.Impl.EodCases.caseB, LdpPre.D,
          wb, ov, hdsz, IsaWitness.Forms.Impl.LdstKit.pairOverlapLD,
          IsaWitness.Forms.Impl.LdstKit.ldpOverlap, IsaWitness.Forms.Impl.EodCases.eodW,
          IsaWitness.Forms.Impl.EodCases.bteCall, body]; rfl⟩
      · cases h
  obtain ⟨t, cyc, r, fr⟩ := PairMoved.loadW cur'.ready nr (formAvoidsOkPL_append_left hw.av)
    cur'.bt LdpPre.data rfl cf x enc x.Rn x.Rt x.Rt2 (LdpPre.offset x) false (LdpPre.tc x)
    shape lo hi (by rw [hSt.2.2.1]; exact hsp)
    (by simp only [PairMoved.address, Bool.not_false, ↓reduceIte, base]; exact ldpWView_of_atState cur' hSt read)
  have hp : t.regs._PC = nextPC := by rw [r.pc, atPC, hnext]
  obtain ⟨run, hAt'⟩ := stepNoWrite good mem nextMem atPC cur' hw cyc hp
    r.extra r.vec (fun q hq => fr q hq)
  refine ⟨t, .succ cyc (.zero _), run, hAt', hSt.1.trans run.walk, ?_, ?_,
    flagsMatch_of_eq hSt.2.2.2.1 r.flags.1 r.flags.2.1 r.flags.2.2.1 r.flags.2.2.2, ?_⟩
  · rw [r.gpr, hSt.2.1, base]
  · rw [r.stack, hSt.2.2.1, base]
  · intro q hq
    rw [IsaWitness.Release.Export.Walk.Site.el0ReadByte_seeReset, fr q hq.low]
    exact hSt.2.2.2.2 q hq

theorem stepStpPostWTimed {E : Env} (good : E.Safe) (det : CodeDet E.code)
    {pc nextPC : BitVec 64} {w nextW : BitVec 32}
    {s₀ : State} {g : Vector (BitVec 64) 31} {sp : BitVec 64}
    {fl : Option (BitVec 4)} {V : Bytes} {b : BitVec 64}
    (x : StpPost.Fields)
    (mem : E.code pc w) (nextMem : E.code nextPC nextW) (hw : Continues w)
    (nr : IsaWitness.Release.Export.CardNoRetry.NonRaiserWord w = true)
    (hnext : pc + 4#64 = nextPC)
    (cf : classifyForm w = some StpPost.form)
    (enc : StpPost.encode x = w)
    (sf : x.sf = 0#1) (ov : StpPost.ovST x = false)
    (addr : baseOf g sp x.Rn = b)
    (hsp : stackOK sp x.Rn)
    (wr : WriteNormalOK E s₀ b 8)
    (al : Mem.Store.isAligned b 4 = true) :
    Timed 1 E pc nextPC (atState s₀ g sp fl V)
      (atState s₀ (if x.Rn.toNat ≠ 31 then g.setIfInBounds x.Rn.toNat (b + StpPost.offset x) else g)
        (if x.Rn.toNat = 31 then b + StpPost.offset x else sp) fl (patch V b 8 (fun j =>
        (IsaWitness.Release.Export.KitStp.stpLEW (storeData 32 x.Rt (IsaWitness.Release.Export.KitL1.onGpr g))
          (storeData 32 x.Rt2 (IsaWitness.Release.Export.KitL1.onGpr g))).extractLsb' (8 * j) 8))) := by
  intro s hAt hSt
  obtain ⟨atPC, w', mem', cur'⟩ := hAt
  have heq : w' = w := det pc w' w mem' mem
  subst heq
  have hva : IsaWitness.Release.Export.KitLdpPost.baseVal x.Rn s.regs = b := by rw [baseVal_of_atState hSt, addr]
  have acc := wr.access.carry hSt.1
  have hg : WriteHalfGuard s w' x.Rn b 8 :=
    { nr := nr, av := formAvoidsOkPL_append_left hw.av, bt := cur'.bt,
      oa := cur'.small, sep := cur'.sep,
      na := acc.alias,
      sp := by rw [hSt.2.2.1]; exact hsp,
      wr := acc.wr,
      normal := fun j hj => hSt.1.normal (wr.normal j hj),
      al := al,
      low := acc.low }
  let see := StpPost.form.seeIndex
  let body := IsaWitness.Forms.Impl.LdstKit.pairStoreProg 32 x.Rn x.Rt x.Rt2
    (StpPost.offset x) true true false false (StpPost.tc x)
  have hdsz : StpPost.dsz x = 32 := by simp [StpPost.dsz, sf]
  have shape : ∀ k ∈ StpPost.data.cases, BtiShape see [] body (k.prog Rat x) := by
    intro k hk
    rcases List.mem_cons.mp hk with rfl | h
    · exact ⟨false, by simp [IsaWitness.Forms.Impl.EodCases.caseB, StpPost.D,
        ov, hdsz, IsaWitness.Forms.Impl.LdstKit.wbOverlapST,
         IsaWitness.Forms.Impl.EodCases.eodW, body]; rfl⟩
    · rcases List.mem_cons.mp h with rfl | h
      · exact ⟨true, by simp [IsaWitness.Forms.Impl.EodCases.caseB, StpPost.D,
          ov, hdsz, IsaWitness.Forms.Impl.LdstKit.wbOverlapST,
           IsaWitness.Forms.Impl.EodCases.eodW,
          IsaWitness.Forms.Impl.EodCases.bteCall, body]; rfl⟩
      · cases h
  obtain ⟨t, cyc, r, fr, bys⟩ := PairMoved.storeW cur'.ready StpPost.data rfl cf x enc
    x.Rn x.Rt x.Rt2 (StpPost.offset x) true (StpPost.tc x) shape b hva hg
  rw [storeData_of_atState hSt, storeData_of_atState hSt] at bys
  have hp : t.regs._PC = nextPC := by rw [r.pc, atPC, hnext]
  obtain ⟨run, hAt'⟩ := stepWrite good mem nextMem atPC cur' hw cyc hp
    r.extra r.vec fr wr.inW
  refine ⟨t, .succ cyc (.zero _), run, hAt', hSt.1.trans run.walk, ?_, ?_,
    flagsMatch_of_eq hSt.2.2.2.1 r.flags.1 r.flags.2.1 r.flags.2.2.1 r.flags.2.2.2, ?_⟩
  · rw [r.gpr, hSt.2.1, hva]
  · rw [r.stack, hSt.2.2.1, hva]
  · exact patch_bytes_of_store wr.access.low hSt.2.2.2.2 bys fr

end CertiFFI.Card.Walk.OpStep
end
