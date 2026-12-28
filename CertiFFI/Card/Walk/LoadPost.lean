/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.TwoRunWalkLoadPost
public import CertiFFI.Card.Walk.LoadU
public import IsaWitness.Release.Export.CardMemArmWb
public import CertiFFI.Card.Rules.Release.Export.LineCert.LdstUViewN
public import CertiFFI.Card.Walk.Site.Sites2
public import CertiFFI.Card.Walk.Site.Store
public import CertiFFI.Card.Walk.Site.Load
public import CertiFFI.Card.Walk.Site.PairCycle
public import CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Step.CycleHop
public import CertiFFI.Card.Rules.Release.Export.LineCert.LdpStp
public import CertiFFI.Card.Rules.Release.Export.LineCert.Rebuild

open IsaWitness.Release.Export.KitLoadPost (accessAt loadWbProg wbRegs)
open IsaWitness.Release.Export.S3RebuildCfg (rebuildAvoid)
open IsaWitness.Release.Export.SvebM1b (ExtraKept extraKept_of_endAgree extraKept_of_prefix extraKept_see extraKept_trans extraKept_writeX64 hfw_of_fetch kit_hend_of userKept_of_endAgree)
open IsaWitness.Release.Export.Walk (wbRegs_pstate)
open IsaWitness.Release.Export.Walk.Site (ldr_readReadyN)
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

open IsaWitness.Cycle.Proof.S3V2.SeeRetryInv
open CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Step
open CertiFFI.Card.Rules.Release.Export.LineCert
open IsaWitness.Forms.Impl.LdstKit (dbytes loadVal)
open IsaWitness.Release.Export

open IsaWitness.Release.Export.KitLdpPost (baseVal)
open IsaWitness.Release.Export.KitLoadPost (accessAt loadWbProg wbRegs)

/-- `wbRegs` keeps the vector registers and `ExtraKept`. -/
theorem wbRegs_keep (Rt Rn : BitVec 5) (val a : BitVec 64) (r : Regs) :
    (wbRegs Rt Rn val a r)._Z = r._Z ∧ ExtraKept r (wbRegs Rt Rn val a r) := by
  have key : (if Rn.toNat = 31 then
        { IsaWitness.Forms.Impl.Forms.AddSubShift.writeX64 Rt val r with SP_EL0 := a }
      else IsaWitness.Forms.Impl.Forms.AddSubShift.writeX64 Rn a
        (IsaWitness.Forms.Impl.Forms.AddSubShift.writeX64 Rt val r))._Z = r._Z ∧
      ExtraKept r (if Rn.toNat = 31 then
        { IsaWitness.Forms.Impl.Forms.AddSubShift.writeX64 Rt val r with SP_EL0 := a }
      else IsaWitness.Forms.Impl.Forms.AddSubShift.writeX64 Rn a
        (IsaWitness.Forms.Impl.Forms.AddSubShift.writeX64 Rt val r)) := by
    by_cases hR : Rn.toNat = 31
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hR)]
      exact ⟨Step.wx_Z _ _ _, extraKept_trans (extraKept_writeX64 _ _ _) ⟨rfl, rfl, rfl, rfl, rfl⟩⟩
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hR)]
      exact ⟨(Step.wx_Z _ _ _).trans (Step.wx_Z _ _ _),
        extraKept_trans (extraKept_writeX64 _ _ _) (extraKept_writeX64 _ _ _)⟩
  exact Step.spe_keep r _ key

/-- What a single load with base writeback needs at its line: the word is a
non-raiser that avoids the kernel-only forms, no BTI fault at any reachable
executing state, the SP alignment check for an `SP` base, and the EL0 view of
the `dbytes dsz` bytes at the access address `va` (readable with value `d`,
Normal leaves, below bit 55, naturally aligned). -/
structure LoadWbView (s : State) (w : BitVec 32) (see : Int) (dsz : Nat)
    (Rn : BitVec 5) (va : BitVec 64) (d : BitVec (dbytes dsz * 8)) : Prop where
  nr : IsaWitness.Release.Export.CardNoRetry.NonRaiserWord w = true
  av : FormAvoidsOkPL @scallPT userPcall fullInventory rebuildAvoid w
  bti : ∀ m : State, (∃ f y, ReachExec (seeReset s) f m y w) →
    btiFault { m with regs := Register.SEE.set see m.regs } = false
  sep : IsaWitness.Cycle.Proof.User.Translation.ReadDescDisjoint (seeReset s)
  sp : Rn.toNat = 31 → (s.regs.SP_EL0 != Align_bits s.regs.SP_EL0 16) = false
  size : dbytes dsz = 1 ∨ dbytes dsz = 2 ∨ dbytes dsz = 4 ∨ dbytes dsz = 8 ∨ dbytes dsz = 16
  bytes : ∀ i < dbytes dsz, el0ReadByte? (seeReset s) (va + BitVec.ofNat 64 i) =
    some (d.extractLsb' (8 * i) 8)
  normal : ∀ i < dbytes dsz, ReadReadyView.NormalLeaf (seeReset s) (va + BitVec.ofNat 64 i)
  low : va.toNat + dbytes dsz ≤ 2 ^ 55
  aligned : IsaWitness.Std.Mem.Store.isAligned va (dbytes dsz) = true

/-- Normal readable leaves suffice for a load with writeback even when the
address is not naturally aligned. The SP check is still mandatory. -/
structure LoadWbNormal (s : State) (w : BitVec 32) (see : Int) (dsz : Nat)
    (Rn : BitVec 5) (va : BitVec 64) (d : BitVec (dbytes dsz * 8)) : Prop where
  nr : IsaWitness.Release.Export.CardNoRetry.NonRaiserWord w = true
  av : FormAvoidsOkPL @scallPT userPcall fullInventory rebuildAvoid w
  bti : ∀ m : State, (∃ f y, ReachExec (seeReset s) f m y w) →
    btiFault { m with regs := Register.SEE.set see m.regs } = false
  sep : IsaWitness.Cycle.Proof.User.Translation.ReadDescDisjoint (seeReset s)
  sp : Rn.toNat = 31 → (s.regs.SP_EL0 != Align_bits s.regs.SP_EL0 16) = false
  size : dbytes dsz = 1 ∨ dbytes dsz = 2 ∨ dbytes dsz = 4 ∨ dbytes dsz = 8 ∨ dbytes dsz = 16
  bytes : ∀ i < dbytes dsz, el0ReadByte? (seeReset s) (va + BitVec.ofNat 64 i) =
    some (d.extractLsb' (8 * i) 8)
  normal : ∀ i < dbytes dsz, ReadReadyView.NormalLeaf (seeReset s) (va + BitVec.ofNat 64 i)
  low : va.toNat + dbytes dsz ≤ 2 ^ 55

/-- One cycle of a single load with base writeback: `X[Rt] := v` (nothing for
`Rt = 31`), then the base (`SP_EL0` for `Rn = 31`, else `X[Rn]`) becomes `a`;
PC + 4; flags, vector registers, the extra registers and EL0 memory kept. -/
structure LoadWbPost (s t : State) (Rt Rn : BitVec 5) (v a : BitVec 64) : Prop where
  cycle : UserCycle Rat fullInventory s t
  log : Logged s t
  vec : ∀ i : Fin 32, (t.regs._Z[i]).extractLsb' 0 128 = (s.regs._Z[i]).extractLsb' 0 128
  extra : ExtraKept s.regs t.regs
  pc : t.regs._PC = s.regs._PC + 4#64
  gpr : t.regs.gpr = if Rn.toNat = 31 then s.regs.gpr.setIfInBounds Rt.toNat v
    else (s.regs.gpr.setIfInBounds Rt.toNat v).setIfInBounds Rn.toNat a
  sp : t.regs.SP_EL0 = if Rn.toNat = 31 then a else s.regs.SP_EL0
  flags : t.regs.PSTATE.N = s.regs.PSTATE.N ∧ t.regs.PSTATE.Z = s.regs.PSTATE.Z ∧
    t.regs.PSTATE.C = s.regs.PSTATE.C ∧ t.regs.PSTATE.V = s.regs.PSTATE.V
  frame : ∀ q : BitVec 64, q.getLsbD 55 = false →
    el0ReadByte? t q = el0ReadByte? (seeReset s) q

/-- **A single load with base writeback, one line.** Every form whose cases
are `loadWbProg` (post-index or pre-index, no writeback overlap). -/
theorem loadWbNormal {s : State} {pc : BitVec 64} {w : BitVec 32}
    (r : IsaWitness.Release.Export.Walk.Ready s pc w) {f : Form} (D : FormData f)
    (hdata : IsaWitness.Forms.Export.Inventory.fullData f = some D)
    (hcf : classifyForm w = some f) (x : D.Fields) (hx : D.encode x = w)
    (see : Int) (ks : List Nat) (l1 l2 dsz regsz : Nat) (sg : Bool) (Rn Rt : BitVec 5)
    (off : BitVec 64) (post tc : Bool)
    (hshape : ∀ c ∈ D.cases, ∃ b : Bool, c.prog Rat x =
      IsaWitness.Forms.Impl.BtiStep.decodePrefix see ks
        (IsaWitness.Forms.Impl.EodCases.eodW b (loadWbProg l1 l2 dsz regsz sg Rn Rt off post tc)))
    (d : BitVec (dbytes dsz * 8))
    (g : LoadWbNormal s w see dsz Rn (accessAt post (baseVal Rn s.regs) off) d) :
    ∃ t, SailCycleV42 Rat s t ∧ t.regs.PSTATE.EL = 0#2 ∧
      LoadWbPost s t Rt Rn (loadVal dsz regsz sg (Sail.BitVec.castWidth d))
        (baseVal Rn s.regs + off) := by
  obtain ⟨c, a, F, B⟩ := r.start
  have H := B.H
  rw [← canon_eq_full I₀ rfl] at H
  have hCL := IsaWitness.Export.C2.cfgAtControlLocal
  have hS4 := IsaWitness.Export.S4.s4_fetchInstr
  have sep := g.sep
  have hbaseR : ∀ (s0 sF : State) drawn, ReachExec (seeReset s) sF s0 drawn w →
      baseVal Rn s0.regs = baseVal Rn (seeReset s).regs := by
    intro s0 sF drawn reach
    have hsp : s0.regs.SP_EL0 = (seeReset s).regs.SP_EL0 :=
      (IsaWitness.Std.SveV1.prefixView hS4 (reachFetchHyp H) reach).2.2.2.1
    obtain ⟨-, -, hg⟩ := site_view hCL hS4 H reach sep
      (st := { s0 with regs := (Register.SEE.set see s0.regs) }) rfl rfl
    exact IsaWitness.Release.Export.KitLdpPost.baseVal_congr Rn hg hsp
  have site : ∀ s0 : State, (∃ sF drawn, ReachExec (seeReset s) sF s0 drawn w) →
      btiFault { s0 with regs := Register.SEE.set see s0.regs } = false ∧
      (Rn.toNat = 31 → IsaWitness.Forms.Impl.LdstKit.spBad (Register.SEE.set see s0.regs) =
        false) ∧
      ∀ (st : State) (Dc : AccessDescriptor),
        st.regs = Register.SEE.set see s0.regs → st.mem = s0.mem →
        IsaWitness.Std.Leak.ReadReady st (accessAt post (baseVal Rn s0.regs) off)
          (IsaWitness.Forms.Impl.Mem.accGPR0 .MemOp_LOAD false false tc Dc
            (Register.SEE.set see s0.regs)) (dbytes dsz) false := by
    have hspA : Rn.toNat = 31 →
      ((seeReset s).regs.SP_EL0 != Align_bits (seeReset s).regs.SP_EL0 16) = false := g.sp
    have hb : ∀ i < dbytes dsz, (el0ReadByte? (seeReset s)
        (accessAt post (baseVal Rn s.regs) off + BitVec.ofNat 64 i)).isSome :=
      fun i hi => by rw [g.bytes i hi]; rfl
    rintro s0 ⟨sF, drawn, reach⟩
    have hsp : s0.regs.SP_EL0 = (seeReset s).regs.SP_EL0 :=
      (IsaWitness.Std.SveV1.prefixView hS4 (reachFetchHyp H) reach).2.2.2.1
    refine ⟨g.bti s0 ⟨sF, drawn, reach⟩, fun h31 => ?_, fun st Dc hr hm => ?_⟩
    · unfold IsaWitness.Forms.Impl.LdstKit.spBad
      rw [show (Register.SEE.set see s0.regs).SP_EL0 = s0.regs.SP_EL0 from rfl, hsp, hspA h31,
        Bool.and_false]
    · rw [hbaseR s0 sF drawn reach]
      exact ldr_readReadyN hCL hS4 H reach sep hr hm g.size hb
        (fun i hi => IsaWitness.Release.Export.SvebLeafFlags.normalLeaf_site hCL hS4 H
          reach hr hm (g.normal i hi)) g.low tc Dc
  have bind : ∀ s0 : State, (∃ sF drawn, ReachExec (seeReset s) sF s0 drawn w) →
      ∀ (st t1 : State) (v : BitVec (dbytes dsz * 8)),
        st.regs = Register.SEE.set see s0.regs → st.mem = s0.mem →
        PlannedReadPost st (accessAt post (baseVal Rn s0.regs) off) (dbytes dsz) v t1 →
        loadVal dsz regsz sg (Sail.BitVec.castWidth v) =
          loadVal dsz regsz sg (Sail.BitVec.castWidth d) := by
    rintro s0 ⟨sF, drawn, reach⟩ st t1 v hr hm hp
    obtain ⟨rd, dis, -⟩ := IsaWitness.Release.Export.SvebM1b.site_view hCL hS4 H reach sep hr hm
    rw [hbaseR s0 sF drawn reach] at hp
    change PlannedReadPost st (accessAt post (baseVal Rn s.regs) off) (dbytes dsz) v t1 at hp
    have hrd : ∀ i < dbytes dsz, el0ReadByte? st
        (accessAt post (baseVal Rn s.regs) off + BitVec.ofNat 64 i) =
          some (d.extractLsb' (8 * i) 8) :=
      fun i hi => by rw [rd]; exact g.bytes i hi
    have pv := IsaWitness.Release.Export.SvebM1b.plannedRead_view hp dis (fun i hi => by rw [hrd i hi]; rfl)
      (fun _ i hi => IsaWitness.Release.Export.ReadReadyView.unalignedReadOk_of_normal (by rw [hrd i hi]; rfl)
        (IsaWitness.Release.Export.SvebLeafFlags.normalLeaf_site
          hCL hS4 H reach hr hm (g.normal i hi)))
    have hv : v = d := IsaWitness.Release.Export.SvebM1b.eq_of_bytes fun i hi =>
      Option.some.inj ((pv i hi).symm.trans (hrd i hi))
    rw [hv]
  have arm := IsaWitness.Release.Export.CardMemArm.loadWbArm (real := Rat) I₀ rfl (fun _ _ h => h) hS4 H w D hdata hcf x hx
    see ks l1 l2 dsz regsz sg Rn Rt off post tc hshape
    IsaWitness.Release.Export.DrawsPure.pure_AccessDescriptor site
  obtain ⟨t, cyc⟩ := IsaWitness.Release.Export.Walk.Ready.progress r g.nr arm
  obtain ⟨_, h1, h2⟩ := Step.cycle_hops B g.av cyc
  have hcfg : ∀ q, cfgAt t q = cfgAt (seeReset s) q := by
    intro q
    rw [← IsaWitness.Std.Leak.AtEL.Irq.cfgAt_seeReset t q]
    exact (h2.2 q).trans (h1.2 q)
  have hend := kit_hend_of (w := w) H B.hcs B.hWR B.hRS cyc.1
  have hf := hfw_of_fetch B.hfetch
  obtain ⟨_, _, _, _, _, hpc, hg, hsp⟩ :=
    IsaWitness.Release.Export.KitLoadPost.loadWb_gpr I₀ rfl
    IsaWitness.Export.C2.cfgAtControlLocal IsaWitness.Export.S4.s4_fetchInstr
    ⟨IsaWitness.Export.CallNoSee.primNoSee_call
      IsaWitness.ModelIface.Step.Export.ModelCallsNoSee.modelCallsNoSee⟩
    (IsaWitness.Release.Export.CanonDraws.canon_seeClean _ rfl) (IsaWitness.Release.Export.CanonDraws.canon_drawsSafe _ rfl Rat)
    H cyc r.el _ hf D hdata hcf x hx see ks l1 l2 dsz regsz sg Rn Rt off post tc hshape
      IsaWitness.Release.Export.DrawsPure.pure_AccessDescriptor
      (loadVal dsz regsz sg (Sail.BitVec.castWidth d))
      (fun s0 h => ⟨(site s0 h).1, (site s0 h).2.1, bind s0 h, (site s0 h).2.2⟩) hend
  obtain ⟨sExec, st, t1, v, hp, est, mst, ⟨⟨hfr, hc1⟩, ht, hps⟩, hmt, -, ha⟩ :=
    IsaWitness.Release.Export.KitLoadPost.loadWb_step I₀ rfl
    IsaWitness.Export.C2.cfgAtControlLocal IsaWitness.Export.S4.s4_fetchInstr
    ⟨IsaWitness.Export.CallNoSee.primNoSee_call
      IsaWitness.ModelIface.Step.Export.ModelCallsNoSee.modelCallsNoSee⟩
    (IsaWitness.Release.Export.CanonDraws.canon_seeClean _ rfl) (IsaWitness.Release.Export.CanonDraws.canon_drawsSafe _ rfl Rat)
    H cyc r.el _ hf D hdata hcf x hx see ks l1 l2 dsz regsz sg Rn Rt off post tc hshape
      IsaWitness.Release.Export.DrawsPure.pure_AccessDescriptor
      (fun _ st t => ((∀ q : BitVec 64, q.getLsbD 55 = false →
          Translate.el0ReadByte? t q = Translate.el0ReadByte? (seeReset s) q) ∧
          ∀ q, Translate.cfgAt t q = Translate.cfgAt (seeReset s) q) ∧ t.regs = st.regs ∧
          st.regs.PSTATE = s.regs.PSTATE)
      (fun s0 hr => by
        obtain ⟨hb, hsp, hc⟩ := site s0 hr
        refine ⟨hb, hsp, fun st Dc e m => ?_⟩
        rw [IsaWitness.Release.Export.KitLdpPost.baseVal_see]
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
  rw [wbRegs_pstate, ht, hps] at fl
  have hU := userKept_of_endAgree (fun l hl => ha l hl)
  have hX := extraKept_of_endAgree (fun l hl => ha l hl)
  have hk := wbRegs_keep Rt Rn (loadVal dsz regsz sg (Sail.BitVec.castWidth v))
    (baseVal Rn (Register.SEE.set see sExec.regs) + off) t1.regs
  have hPx : sExec.regs.PSTATE = (seeReset s).regs.PSTATE := by rw [est] at hps; exact hps
  refine ⟨t, cyc.1, cyc.2.2.2, cyc, logged cyc.1, fun i => ?_, ?_, hpc, hg, hsp, fl,
    fun q hq => ?_⟩
  · rw [hU.2.2.2.2.2.2 i, hk.1, ht, est]
    exact congrFun (congrArg UserRegs.vlow hp) i
  · refine extraKept_trans (⟨rfl, rfl, rfl, rfl, rfl⟩ : ExtraKept s.regs (seeReset s).regs) ?_
    refine extraKept_trans (extraKept_of_prefix hp hPx) ?_
    refine extraKept_trans (extraKept_see see _) ?_
    rw [← est, ← ht]
    exact extraKept_trans hk.2 hX
  · rw [IsaWitness.Cycle.Proof.User.Translation.el0ReadByte_of_cfg
      (fun q => (hcfg q).trans (hc1 q).symm) hmt q]
    exact hfr q hq

/-- Naturally aligned specialization for existing table consumers. -/
theorem loadWb {s : State} {pc : BitVec 64} {w : BitVec 32}
    (r : IsaWitness.Release.Export.Walk.Ready s pc w) {f : Form} (D : FormData f)
    (hdata : IsaWitness.Forms.Export.Inventory.fullData f = some D)
    (hcf : classifyForm w = some f) (x : D.Fields) (hx : D.encode x = w)
    (see : Int) (ks : List Nat) (l1 l2 dsz regsz : Nat) (sg : Bool) (Rn Rt : BitVec 5)
    (off : BitVec 64) (post tc : Bool)
    (hshape : ∀ c ∈ D.cases, ∃ b : Bool, c.prog Rat x =
      IsaWitness.Forms.Impl.BtiStep.decodePrefix see ks
        (IsaWitness.Forms.Impl.EodCases.eodW b (loadWbProg l1 l2 dsz regsz sg Rn Rt off post tc)))
    (d : BitVec (dbytes dsz * 8))
    (g : LoadWbView s w see dsz Rn (accessAt post (baseVal Rn s.regs) off) d) :
    ∃ t, SailCycleV42 Rat s t ∧ t.regs.PSTATE.EL = 0#2 ∧
      LoadWbPost s t Rt Rn (loadVal dsz regsz sg (Sail.BitVec.castWidth d))
        (baseVal Rn s.regs + off) := by
  exact loadWbNormal r D hdata hcf x hx see ks l1 l2 dsz regsz sg Rn Rt off post tc hshape d
    ⟨g.nr, g.av, g.bti, g.sep, g.sp, g.size, g.bytes, g.normal, g.low⟩

/-- **`ldrb Wt, [Xn|SP], #imm`** (post-index, no writeback overlap), one line:
the byte at the base is zero-extended into `X[Rt]`, then the base advances by
the offset. -/
theorem ldrbPost {s : State} {pc : BitVec 64} {w : BitVec 32}
    (r : IsaWitness.Release.Export.Walk.Ready s pc w) (x : LdrbImmPost.Fields)
    (cf : classifyForm w = some LdrbImmPost.form) (enc : LdrbImmPost.encode x = w)
    (hov : LdrbImmPost.overlap x = false) (d : BitVec (dbytes 8 * 8))
    (g : LoadWbView s w LdrbImmPost.form.seeIndex 8 x.Rn (baseVal x.Rn s.regs) d) :
    ∃ t, SailCycleV42 Rat s t ∧ t.regs.PSTATE.EL = 0#2 ∧
      LoadWbPost s t x.Rt x.Rn (loadVal 8 32 false (Sail.BitVec.castWidth d))
        (baseVal x.Rn s.regs + LdrbImmPost.offset x) :=
  loadWb r LdrbImmPost.data rfl cf x enc LdrbImmPost.form.seeIndex [4474, 4475, 4476] 4463 4464
    8 32 false x.Rn x.Rt (LdrbImmPost.offset x) true true
    (IsaWitness.Release.Export.KitLoadPost.ldrbPost_shape x hov Rat) d g

/-- **`ldrh Wt, [Xn|SP], #imm`** (post-index, no writeback overlap), one line:
the halfword at the base is zero-extended into `X[Rt]`, then the base advances by
the offset. -/
theorem ldrhPost {s : State} {pc : BitVec 64} {w : BitVec 32}
    (r : IsaWitness.Release.Export.Walk.Ready s pc w) (x : LdrhImmPost.Fields)
    (cf : classifyForm w = some LdrhImmPost.form) (enc : LdrhImmPost.encode x = w)
    (hov : LdrhImmPost.overlap x = false) (d : BitVec (dbytes 16 * 8))
    (g : LoadWbView s w LdrhImmPost.form.seeIndex 16 x.Rn (baseVal x.Rn s.regs) d) :
    ∃ t, SailCycleV42 Rat s t ∧ t.regs.PSTATE.EL = 0#2 ∧
      LoadWbPost s t x.Rt x.Rn (loadVal 16 32 false (Sail.BitVec.castWidth d))
        (baseVal x.Rn s.regs + LdrhImmPost.offset x) :=
  loadWb r LdrhImmPost.data rfl cf x enc LdrhImmPost.form.seeIndex [4483, 4484, 4485] 4463 4464
    16 32 false x.Rn x.Rt (LdrhImmPost.offset x) true true
    (IsaWitness.Release.Export.KitLoadPost.ldrhPost_shape x hov Rat) d g

/-- **`ldrsb Xt|Wt, [Xn|SP], #imm`** (post-index, no writeback overlap), one line:
the byte at the base is sign-extended into `regsz` bits of `X[Rt]`, then the base
advances by the offset. -/
theorem ldrsbPost {s : State} {pc : BitVec 64} {w : BitVec 32}
    (r : IsaWitness.Release.Export.Walk.Ready s pc w) (x : LdrsbImmPost.Fields)
    (cf : classifyForm w = some LdrsbImmPost.form) (enc : LdrsbImmPost.encode x = w)
    (hov : LdrsbImmPost.overlap x = false) (d : BitVec (dbytes 8 * 8))
    (g : LoadWbView s w LdrsbImmPost.form.seeIndex 8 x.Rn (baseVal x.Rn s.regs) d) :
    ∃ t, SailCycleV42 Rat s t ∧ t.regs.PSTATE.EL = 0#2 ∧
      LoadWbPost s t x.Rt x.Rn (loadVal 8 (LdrsbImmPost.regsz x) true (Sail.BitVec.castWidth d))
        (baseVal x.Rn s.regs + LdrsbImmPost.offset x) :=
  loadWb r LdrsbImmPost.data rfl cf x enc LdrsbImmPost.form.seeIndex [4492, 4493, 4494] 4463 4464
    8 (LdrsbImmPost.regsz x) true x.Rn x.Rt (LdrsbImmPost.offset x) true true
    (IsaWitness.Release.Export.KitLoadPost.ldrsbPost_shape x hov Rat) d g

/-- **`ldrsh Xt|Wt, [Xn|SP], #imm`** (post-index, no writeback overlap), one line:
the halfword at the base is sign-extended into `regsz` bits of `X[Rt]`, then the base
advances by the offset. -/
theorem ldrshPost {s : State} {pc : BitVec 64} {w : BitVec 32}
    (r : IsaWitness.Release.Export.Walk.Ready s pc w) (x : LdrshImmPost.Fields)
    (cf : classifyForm w = some LdrshImmPost.form) (enc : LdrshImmPost.encode x = w)
    (hov : LdrshImmPost.overlap x = false) (d : BitVec (dbytes 16 * 8))
    (g : LoadWbView s w LdrshImmPost.form.seeIndex 16 x.Rn (baseVal x.Rn s.regs) d) :
    ∃ t, SailCycleV42 Rat s t ∧ t.regs.PSTATE.EL = 0#2 ∧
      LoadWbPost s t x.Rt x.Rn (loadVal 16 (LdrshImmPost.regsz x) true (Sail.BitVec.castWidth d))
        (baseVal x.Rn s.regs + LdrshImmPost.offset x) :=
  loadWb r LdrshImmPost.data rfl cf x enc LdrshImmPost.form.seeIndex [4501, 4502, 4503] 4463 4464
    16 (LdrshImmPost.regsz x) true x.Rn x.Rt (LdrshImmPost.offset x) true true
    (IsaWitness.Release.Export.KitLoadPost.ldrshPost_shape x hov Rat) d g

/-- **`ldrsw Xt|Wt, [Xn|SP], #imm`** (post-index, no writeback overlap), one line:
the word at the base is sign-extended into `regsz` bits of `X[Rt]`, then the base
advances by the offset. -/
theorem ldrswPost {s : State} {pc : BitVec 64} {w : BitVec 32}
    (r : IsaWitness.Release.Export.Walk.Ready s pc w) (x : LdrswImmPost.Fields)
    (cf : classifyForm w = some LdrswImmPost.form) (enc : LdrswImmPost.encode x = w)
    (hov : LdrswImmPost.overlap x = false) (d : BitVec (dbytes 32 * 8))
    (g : LoadWbView s w LdrswImmPost.form.seeIndex 32 x.Rn (baseVal x.Rn s.regs) d) :
    ∃ t, SailCycleV42 Rat s t ∧ t.regs.PSTATE.EL = 0#2 ∧
      LoadWbPost s t x.Rt x.Rn (loadVal 32 (LdrswImmPost.regsz x) true (Sail.BitVec.castWidth d))
        (baseVal x.Rn s.regs + LdrswImmPost.offset x) :=
  loadWb r LdrswImmPost.data rfl cf x enc LdrswImmPost.form.seeIndex [4510, 4511, 4512] 4463 4464
    32 (LdrswImmPost.regsz x) true x.Rn x.Rt (LdrswImmPost.offset x) true true
    (IsaWitness.Release.Export.KitLoadPost.ldrswPost_shape x hov Rat) d g

end CertiFFI.Card.Walk
end
