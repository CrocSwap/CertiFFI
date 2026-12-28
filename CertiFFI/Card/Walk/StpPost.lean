/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Walk.StpPre
public import CertiFFI.Card.Walk.Site.SiteStpHalf
public import CertiFFI.Card.Rules.Release.Export.WriteReadyNormalAF
public import IsaWitness.Release.Export.KitStpPost
public import CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Step.CycleHop
public import CertiFFI.Card.Rules.Release.Export.LineCert.Rebuild
import CertiFFI.Card.Bridge.Release.Export.UserSveReached

/-!
# `CertiFFI.Card.Walk.StpPost`: 64-bit `stp (post-index)` (`stp Xt, Xt2, [Xn|SP], #imm`)

Generic post-index 64-bit pair store step with 8-byte alignment, supporting both GPR (`Rn ≠ 31`)
and stack (`Rn = 31`) base writeback, preserving NZCV flags and `ExtraKept`.
-/

open IsaWitness.Release.Export.KitStore (storeData_congr)
open IsaWitness.Release.Export.KitStpPost (stpPostArm stpPost_gpr stpPost_mem)
open IsaWitness.Release.Export.S3RebuildCfg (rebuildAvoid)
open IsaWitness.Release.Export.SvebM1b (ExtraKept extraKept_of_endAgree extraKept_of_prefix extraKept_see extraKept_trans gpr_of_projRegs hfw_of_fetch kit_hend_of see_gpr site_bti userKept_of_endAgree)
open IsaWitness.Release.Export.Walk (BranchOk)
open IsaWitness.Release.Export.Walk.Site (baseVal_proj)
open IsaWitness.Release.Export.Walk (Ready)
open IsaWitness.Release.Export.CycleKeepsUserSplitPL (userPcall)
open IsaWitness.Release.Export.CycleKeepsUserSplitPT (scallPT)
open IsaWitness.Release.Export.SvebM1b (canon_eq_full reachFetchHyp reach_regs site_mem site_view)
@[expose] public noncomputable section
namespace CertiFFI.Card.Walk
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.UserView
open IsaWitness.ModelIface.Model IsaWitness.Std.Release IsaWitness.Std.Translate
open IsaWitness.Cycle.Proof.S3V2.SeeRetryInv
open CertiFFI.Card.Rules.Release.Export
open CertiFFI.Card.Rules.Release.Export.SvebM1b
open CertiFFI.Card.Rules.Release.Export.CycleKeepsUser
open CertiFFI.Card.Rules.Release.Export.CycleKeepsUserSplitPT
open CertiFFI.Card.Rules.Release.Export.CycleKeepsUserSplitPL
open CertiFFI.Card.Rules.Release.Export.S3RebuildCfg
open CertiFFI.Card.Rules.Release.Export.KitMem
open IsaWitness.Release.Export.KitStore
open IsaWitness.Release.Export.KitStpPost
open CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary
open CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Step
open CertiFFI.Card.Walk.Site
open CertiFFI.Card.Rules.Release.Export.WriteReadyViewAF
open CertiFFI.Card.Rules.Release.Export.LineCert
open IsaWitness.Std.Leak
open Sail ArmFull ArmFull.Functions
open IsaWitness.Forms.Impl
open IsaWitness.Forms.Impl.Forms.LoadStore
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
private local instance instStoreLocalStpPost : IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.StoreLocal.Facts :=
  IsaWitness.ModelIface.Step.StepFacts.Arch_ArchFacts_Memory_Internal_StoreLocal_Facts
private local instance instStorePairStpPost : IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.StorePair.Facts :=
  IsaWitness.ModelIface.Step.StepFacts.Arch_ArchFacts_Memory_Internal_StorePair_Facts

def siteStpPost (w : BitVec 32) (x : StpPost.Fields) (u : State) : Prop :=
  ∀ s0 : State, (∃ sF drawn, ReachExec u sF s0 drawn w) →
    btiFault { s0 with regs := (Register.SEE.set StpPost.form.seeIndex s0.regs) } = false ∧
    (x.Rn.toNat = 31 → IsaWitness.Forms.Impl.LdstKit.spBad (Register.SEE.set
        StpPost.form.seeIndex s0.regs) = false) ∧
    featureAt s0.regs .FEAT_LSE2 = true ∧
    IsaWitness.Forms.Impl.LdstKit.bigEnd (Register.SEE.set StpPost.form.seeIndex s0.regs) = false ∧
    ∀ (st : State) (D : AccessDescriptor), st.regs = Register.SEE.set
        StpPost.form.seeIndex s0.regs → st.mem = s0.mem →
      IsaWitness.Std.Leak.WriteReady st (IsaWitness.Release.Export.KitLdpPost.baseVal x.Rn st.regs)
        (IsaWitness.Forms.Impl.Mem.accGPR0 .MemOp_STORE false false (StpPost.tc x) D st.regs)
        (IsaWitness.Forms.Impl.LdstKit.pbytes2 64) true false ∧
      Mem.Store.isAligned (IsaWitness.Release.Export.KitLdpPost.baseVal x.Rn st.regs)
        (IsaWitness.Forms.Impl.LdstKit.pbytes2 64 / 2) = true

private theorem siteStpPost_of_view {canon : InventoryWitnesses} {u : State} {c : Translate.Cfg}
    {acc : AccessDescriptor} (w : BitVec 32) (x : StpPost.Fields)
    (H : S3HypFullG canon fullInventory u c acc) (hbt : BranchOk u)
    (sep : IsaWitness.Cycle.Proof.User.Translation.ReadDescDisjoint u)
    (hspA : x.Rn.toNat = 31 → (u.regs.SP_EL0 != Align_bits u.regs.SP_EL0 16) = false)
    (hw : ∀ i < 16, (el0Write? u (IsaWitness.Release.Export.KitLdpPost.baseVal x.Rn u.regs + BitVec.ofNat 64 i)).isSome)
    (hn : ∀ i < 16, IsaWitness.Release.Export.ReadReadyView.NormalLeaf u (IsaWitness.Release.Export.KitLdpPost.baseVal x.Rn u.regs + BitVec.ofNat 64 i))
    (hal : Mem.Store.isAligned (IsaWitness.Release.Export.KitLdpPost.baseVal x.Rn u.regs) 8 = true)
    (hlow : (IsaWitness.Release.Export.KitLdpPost.baseVal x.Rn u.regs).toNat + 16 ≤ 2 ^ 55) :
    siteStpPost w x u := by
  rintro s0 ⟨sF, drawn, reach⟩
  have hsp : s0.regs.SP_EL0 = u.regs.SP_EL0 :=
    (IsaWitness.Std.SveV1.prefixView IsaWitness.Export.S4.s4_fetchInstr (reachFetchHyp H) reach).2.2.2.1
  obtain ⟨-, -, -, hbe, hlse⟩ := site_mem StpPost.form.seeIndex H reach
  refine ⟨site_bti IsaWitness.Export.S4.s4_fetchInstr _ H reach hbt, fun h31 => ?_, hlse, hbe,
    fun st D hr hm => ?_⟩
  · unfold IsaWitness.Forms.Impl.LdstKit.spBad
    rw [show (Register.SEE.set StpPost.form.seeIndex s0.regs).SP_EL0 = s0.regs.SP_EL0 from rfl,
      hsp, hspA h31, Bool.and_false]
  · obtain ⟨-, -, hg⟩ := site_view IsaWitness.Export.C2.cfgAtControlLocal
      IsaWitness.Export.S4.s4_fetchInstr H reach sep hr hm
    have hspt : st.regs.SP_EL0 = u.regs.SP_EL0 := by rw [hr]; exact hsp
    have hbase : IsaWitness.Release.Export.KitLdpPost.baseVal x.Rn st.regs = IsaWitness.Release.Export.KitLdpPost.baseVal x.Rn u.regs :=
      IsaWitness.Release.Export.KitLdpPost.baseVal_congr x.Rn hg hspt
    have h16 : IsaWitness.Forms.Impl.LdstKit.pbytes2 64 = 16 := by decide
    rw [hbase, h16]
    exact ⟨store_writeReady_normal_af IsaWitness.Export.C2.cfgAtControlLocal
      IsaWitness.Export.S4.s4_fetchInstr H reach hr hm hw
      (fun i hi => IsaWitness.Release.Export.SvebLeafFlags.normalLeaf_site IsaWitness.Export.C2.cfgAtControlLocal
        IsaWitness.Export.S4.s4_fetchInstr H reach hr hm (hn i hi))
      (by decide) (pair := true) (fun _ => Or.inr rfl) hlow _ D, hal⟩

structure StpPostGuard (s : State) (w : BitVec 32) (x : StpPost.Fields) : Prop where
  cf : classifyForm w = some StpPost.form
  enc : StpPost.encode x = w
  sf : x.sf = 1#1
  ov : StpPost.ovST x = false
  nr : IsaWitness.Release.Export.CardNoRetry.NonRaiserWord w = true
  av : FormAvoidsOkPL @scallPT userPcall fullInventory rebuildAvoid w
  bt : BranchOk s
  oa : ∀ c, cfgAt (seeReset s) s.regs._PC = some c → c.oaBits < 56
  sep : IsaWitness.Cycle.Proof.User.Translation.ReadDescDisjoint (seeReset s)
  noAlias : IsaWitness.Release.Export.KitMem.WriteNoAlias (seeReset s) (IsaWitness.Release.Export.KitLdpPost.baseVal x.Rn s.regs)
    (IsaWitness.Forms.Impl.LdstKit.pbytes2 64)
  sp : x.Rn.toNat = 31 → (s.regs.SP_EL0 != Align_bits s.regs.SP_EL0 16) = false
  wr : ∀ i < 16, (el0Write? (seeReset s) (IsaWitness.Release.Export.KitLdpPost.baseVal x.Rn s.regs + BitVec.ofNat 64 i)).isSome
  nl : ∀ i < 16, IsaWitness.Release.Export.ReadReadyView.NormalLeaf (seeReset s) (IsaWitness.Release.Export.KitLdpPost.baseVal x.Rn s.regs + BitVec.ofNat 64 i)
  al : Mem.Store.isAligned (IsaWitness.Release.Export.KitLdpPost.baseVal x.Rn s.regs) 8 = true
  low : (IsaWitness.Release.Export.KitLdpPost.baseVal x.Rn s.regs).toNat + 16 ≤ 2 ^ 55

structure StpPostPost (s t : State) (x : StpPost.Fields) : Prop where
  cycle : UserCycle Rat fullInventory s t
  log : Logged s t
  vec : ∀ i : Fin 32, (t.regs._Z[i]).extractLsb' 0 128 = (s.regs._Z[i]).extractLsb' 0 128
  extra : ExtraKept s.regs t.regs
  flags : t.regs.PSTATE.N = s.regs.PSTATE.N ∧ t.regs.PSTATE.Z = s.regs.PSTATE.Z ∧
    t.regs.PSTATE.C = s.regs.PSTATE.C ∧ t.regs.PSTATE.V = s.regs.PSTATE.V
  pc : t.regs._PC = s.regs._PC + 4#64
  gpr : t.regs.gpr = (if x.Rn.toNat ≠ 31 then
    s.regs.gpr.setIfInBounds x.Rn.toNat (IsaWitness.Release.Export.KitLdpPost.baseVal x.Rn s.regs + StpPost.offset x)
    else s.regs.gpr)
  sp : t.regs.SP_EL0 = (if x.Rn.toNat = 31 then
    IsaWitness.Release.Export.KitLdpPost.baseVal x.Rn s.regs + StpPost.offset x else s.regs.SP_EL0)
  frame : ∀ q : BitVec 64, q.getLsbD 55 = false →
    ¬ IsaWitness.Release.Export.KitMem.InFoot (IsaWitness.Release.Export.KitLdpPost.baseVal x.Rn s.regs) (IsaWitness.Forms.Impl.LdstKit.pbytes2 64) q →
    el0ReadByte? t q = el0ReadByte? (seeReset s) q
  bytes : ∀ j < IsaWitness.Forms.Impl.LdstKit.pbytes2 64,
    el0ReadByte? t (IsaWitness.Release.Export.KitLdpPost.baseVal x.Rn s.regs + BitVec.ofNat 64 j) =
      some ((IsaWitness.Release.Export.KitStp.stpLE (IsaWitness.Forms.Impl.LdstKit.storeData 64 x.Rt s.regs)
        (IsaWitness.Forms.Impl.LdstKit.storeData 64 x.Rt2 s.regs)).extractLsb' (8 * j) 8)

theorem stpPost {s : State} {pc : BitVec 64} {w : BitVec 32} {x : StpPost.Fields}
    (r : Ready s pc w) (g : StpPostGuard s w x) :
    ∃ t, SailCycleV42 Rat s t ∧ t.regs.PSTATE.EL = 0#2 ∧ StpPostPost s t x := by
  obtain ⟨c, a, f, B⟩ := r.start
  have H := B.H
  rw [← canon_eq_full I₀ rfl] at H
  have site := siteStpPost_of_view w x B.H g.bt g.sep g.sp g.wr g.nl g.al g.low
  have arm := stpPostArm (real := Rat) I₀ rfl (fun _ _ h => h)
    IsaWitness.Export.S4.s4_fetchInstr H w g.cf x g.enc g.sf g.ov
    IsaWitness.Release.Export.DrawsPure.pure_AccessDescriptor
    (fun s0 h => ⟨(site s0 h).1, (site s0 h).2.1, (site s0 h).2.2.1, (site s0 h).2.2.2.2⟩)
  obtain ⟨t, cyc⟩ := IsaWitness.Release.Export.Walk.Ready.progress r g.nr arm
  obtain ⟨_, h1, h2⟩ := Step.cycle_hops B g.av cyc
  have cfg : ∀ q, cfgAt t q = cfgAt (seeReset s) q := by
    intro q
    rw [← IsaWitness.Std.Leak.AtEL.Irq.cfgAt_seeReset t q]
    exact (h2.2 q).trans (h1.2 q)
  have hfw := hfw_of_fetch B.hfetch
  have hend := kit_hend_of (w := w) H B.hcs B.hWR B.hRS cyc.1
  obtain ⟨_, _, _, _, hpc, hg, hsp⟩ :=
    stpPost_gpr I₀ rfl IsaWitness.Export.C2.cfgAtControlLocal IsaWitness.Export.S4.s4_fetchInstr
      ⟨IsaWitness.Export.CallNoSee.primNoSee_call
        IsaWitness.ModelIface.Step.Export.ModelCallsNoSee.modelCallsNoSee⟩
      (IsaWitness.Release.Export.CanonDraws.canon_seeClean _ rfl) (IsaWitness.Release.Export.CanonDraws.canon_drawsSafe _ rfl Rat)
      H cyc r.el w hfw g.cf x g.enc g.sf g.ov
      IsaWitness.Release.Export.DrawsPure.pure_AccessDescriptor site hend
  obtain ⟨sExec, st, t1, sMid, ⟨sF, drawn, reach⟩, hp, est, mst, hPW, hmm, hsm, he, ha⟩ :=
    stpPost_mem I₀ rfl IsaWitness.Export.C2.cfgAtControlLocal IsaWitness.Export.S4.s4_fetchInstr
      ⟨IsaWitness.Export.CallNoSee.primNoSee_call
        IsaWitness.ModelIface.Step.Export.ModelCallsNoSee.modelCallsNoSee⟩
      (IsaWitness.Release.Export.CanonDraws.canon_seeClean _ rfl) (IsaWitness.Release.Export.CanonDraws.canon_drawsSafe _ rfl Rat)
      H cyc w hfw g.cf x g.enc g.sf g.ov
      IsaWitness.Release.Export.DrawsPure.pure_AccessDescriptor
      (fun s0 h => ⟨(site s0 h).1, (site s0 h).2.1, (site s0 h).2.2.1, (site s0 h).2.2.2.2⟩)
      InstrFrame.endFp hend
  have hbe : IsaWitness.Forms.Impl.LdstKit.bigEnd st.regs = false := by
    rw [est]; exact (site sExec ⟨sF, drawn, reach⟩).2.2.2.1
  have hgg : st.regs.gpr = s.regs.gpr := by
    rw [est, see_gpr, gpr_of_projRegs hp]; rfl
  have hva : IsaWitness.Release.Export.KitLdpPost.baseVal x.Rn st.regs = IsaWitness.Release.Export.KitLdpPost.baseVal x.Rn s.regs := by
    rw [est, IsaWitness.Release.Export.KitLdpPost.baseVal_see, baseVal_proj hp]; rfl
  have hPW' := hPW
  rw [hva, IsaWitness.Release.Export.KitStp.stpData_le _ _ _ hbe, storeData_congr 64 x.Rt hgg,
    storeData_congr 64 x.Rt2 hgg] at hPW'
  obtain ⟨fr, rb⟩ := bytes_of_store IsaWitness.Export.C2.cfgAtControlLocal
    IsaWitness.Export.S4.s4_fetchInstr H reach g.sep est mst hPW' g.noAlias
    (he.memPreserved.trans hmm) cfg
  have hPx : sExec.regs.PSTATE = (seeReset s).regs.PSTATE :=
    (reach_regs IsaWitness.Export.S4.s4_fetchInstr H reach).2.2
  have hU := userKept_of_endAgree (fun l hl => ha l hl)
  have hX := extraKept_of_endAgree (fun l hl => ha l hl)
  rw [hsm] at hU hX
  have hk := stpRegs_keep x.Rn true (IsaWitness.Release.Export.KitLdpPost.baseVal x.Rn
    (Register.SEE.set StpPost.form.seeIndex sExec.regs) + StpPost.offset x) t1.regs
  have hv : ∀ i : Fin 32, (t.regs._Z[i]).extractLsb' 0 128 = (s.regs._Z[i]).extractLsb' 0 128 := by
    intro i
    rw [hU.2.2.2.2.2.2 i, hk.1, hPW.1, est]
    exact congrFun (congrArg UserRegs.vlow hp) i
  have hex : ExtraKept s.regs t.regs := by
    refine extraKept_trans (⟨rfl, rfl, rfl, rfl, rfl⟩ : ExtraKept s.regs (seeReset s).regs) ?_
    refine extraKept_trans (extraKept_of_prefix hp hPx) ?_
    refine extraKept_trans (extraKept_see StpPost.form.seeIndex _) ?_
    rw [← est, ← hPW.1]
    exact extraKept_trans hk.2 hX
  have hfl : t.regs.PSTATE.N = s.regs.PSTATE.N ∧ t.regs.PSTATE.Z = s.regs.PSTATE.Z ∧
      t.regs.PSTATE.C = s.regs.PSTATE.C ∧ t.regs.PSTATE.V = s.regs.PSTATE.V := by
    have hps : (IsaWitness.Release.Export.KitStp.stpRegs x.Rn true (IsaWitness.Release.Export.KitLdpPost.baseVal x.Rn
        (Register.SEE.set StpPost.form.seeIndex sExec.regs) + StpPost.offset x) t1.regs).PSTATE =
        s.regs.PSTATE := by
      have hsr : ∀ (a : BitVec 64) (r : Regs), (IsaWitness.Release.Export.KitStp.stpRegs x.Rn true a r).PSTATE = r.PSTATE :=
        fun a r => by
          unfold IsaWitness.Release.Export.KitStp.stpRegs IsaWitness.Forms.Impl.LdstKit.speGPR
          simp only [↓reduceIte]
          by_cases h31 : x.Rn.toNat = 31
          · simp only [h31, ↓reduceIte]; split <;> rfl
          · simp only [h31, ↓reduceIte, IsaWitness.Forms.Impl.Forms.AddSubShift.writeX64]
            split <;> (try split) <;> rfl
      rw [hsr, hPW.1, est]; exact hPx
    exact ⟨hU.2.2.1.trans (congrArg _ hps), hU.2.2.2.1.trans (congrArg _ hps),
      hU.2.2.2.2.1.trans (congrArg _ hps), hU.2.2.2.2.2.1.trans (congrArg _ hps)⟩
  exact ⟨t, cyc.1, cyc.2.2.2, cyc, logged cyc.1, hv, hex, hfl, hpc, hg, hsp, fr, rb⟩

end CertiFFI.Card.Walk
end
