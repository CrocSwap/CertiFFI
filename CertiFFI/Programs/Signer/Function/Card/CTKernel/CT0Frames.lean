/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Walk.WritePair
public import CertiFFI.Card.Walk.LoadU
public import CertiFFI.Card.Walk.Site.Sites2
public import CertiFFI.Card.Walk.Site.LdpOffF
public import CertiFFI.Card.Walk.Site.Load
public import CertiFFI.Card.Walk.Site.PairCycle
public import CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Step.CycleHop
public import CertiFFI.Card.Rules.Release.Export.LineCert.LdpStp
public import CertiFFI.Card.Rules.Release.Export.LineCert.Rebuild

public import CertiFFI.Card.Walk.PairOff
public import CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Step.MrsFrame
public import CertiFFI.Programs.Signer.Function.Card.LessThanBit.CT0Step
open IsaWitness.Release.Export.S3RebuildCfg (avoidLocs_sub rebuildAvoid)
open IsaWitness.Release.Export.SvebM1b (agree_pairRegs hfw_of_fetch kit_hend_of plannedRead_run)
open IsaWitness.Release.Export.Walk (Ready)
open IsaWitness.Release.Export.CycleKeepsUserSplitPL (userPcall)
open IsaWitness.Release.Export.CycleKeepsUserSplitPT (scallPT)
open IsaWitness.Release.Export.SvebM1b (canon_eq_full reachFetchHyp)
@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Function.Card.CTKernel.CT0Frames
open CertiFFI.Card.Walk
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
open IsaWitness.Release.Export.KitLdpPost
open IsaWitness.Std.Mem.Store
open CertiFFI.Programs.Signer.Function.Card.LessThanBit.CT0CenLocs


open IsaWitness.ModelIface.ModelFacts.Model.LocFrame.Restore.Facts
open IsaWitness.Cycle.Proof.User
open IsaWitness.Forms.Impl.LdstKit (pbytes2)
local instance : IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.StoreLocal.Facts :=
  IsaWitness.ModelIface.Step.StepFacts.Arch_ArchFacts_Memory_Internal_StoreLocal_Facts

theorem storeAgree {s t : State} {pc : BitVec 64} {w : BitVec 32} {x : StpOffset.Fields}
    (r : Ready s pc w) (cf : classifyForm w = some StpOffset.form) (enc : StpOffset.encode x = w)
    (sf : x.sf = 1#1) (ov : StpOffset.ovST x = false)
    (site : siteStpOffHalf w x (seeReset s)) (cyc : UserCycle Rat fullInventory s t) :
    Agree g4Locs (seeReset s).regs t.regs := by
  obtain ⟨c, a, f, B⟩ := r.start
  have H := B.H
  rw [← canon_eq_full I₀ rfl] at H
  have hend := kit_hend_of (w := w) H B.hcs B.hWR B.hRS cyc.1
  have hf := hfw_of_fetch B.hfetch
  obtain ⟨sExec, st, t1, sMid, ⟨sF, drawn, hre⟩, _, est, _, post, _, hm, _, ha⟩ :=
    IsaWitness.Release.Export.KitStp.stpOff_instr I₀ rfl IsaWitness.Export.C2.cfgAtControlLocal IsaWitness.Export.S4.s4_fetchInstr
      ⟨IsaWitness.Export.CallNoSee.primNoSee_call
        IsaWitness.ModelIface.Step.Export.ModelCallsNoSee.modelCallsNoSee⟩
      (IsaWitness.Release.Export.CanonDraws.canon_seeClean _ rfl) (IsaWitness.Release.Export.CanonDraws.canon_drawsSafe _ rfl Rat)
      H cyc _ hf cf x enc sf ov IsaWitness.Release.Export.DrawsPure.pure_AccessDescriptor
      (fun a b => b.regs = a.regs) (fun s0 hr => by
        obtain ⟨bt, sp, lse, _, ready⟩ := site s0 hr
        refine ⟨bt, sp, lse, fun u D e m => ?_⟩
        obtain ⟨hw, al⟩ := ready u D e m
        rw [← e]
        obtain ⟨v, run, mem⟩ := IsaWitness.Release.Export.KitStore.writePCallHalf_post hw rfl rfl al
          (IsaWitness.Release.Export.KitStp.stpData x.Rt x.Rt2 u.regs)
        exact ⟨v, run, mem.1⟩) InstrFrame.endFp hend
  have first : Agree g4Locs (seeReset s).regs sExec.regs :=
    InstrFrame.reachExec_agree g4Locs_reach IsaWitness.Export.S4.s4_fetchInstr (reachFetchHyp H) hre
  intro l hl
  have ini : Agree [l] (seeReset s).regs sExec.regs := by
    intro z hz
    rw [List.mem_singleton.mp hz]
    exact first l hl
  have se : Agree [l] sExec.regs st.regs := by
    rw [est]
    exact agree_of_restore (IsaWitness.Forms.Impl.BtiStep.see_frames _ _) (by
      have ok : ∀ z ∈ g4Locs, ∀ y ∈ IsaWitness.Forms.Impl.BtiStep.seeFootprint, y.overlaps z = false :=
        by decide +kernel
      exact ok l hl)
  have mid : Agree [l] st.regs sMid.regs := by
    rw [hm, post]
    unfold IsaWitness.Release.Export.KitStp.stpRegs
    simp only [Bool.false_eq_true, ↓reduceIte]
    split
    · exact agree_of_restore (IsaWitness.Forms.Impl.LdstKit.spe_frames _) (by
        have ok : ∀ z ∈ g4Locs, ∀ y ∈ IsaWitness.Forms.Impl.LdstKit.speFp, y.overlaps z = false :=
          by decide +kernel
        exact ok l hl)
    · exact agree_refl
  exact agree_trans ini (agree_trans se (agree_trans mid
    (ha l (g4Locs_end l hl)))) l (List.mem_singleton_self l)

theorem pairAgreeBase {s t : State} {pc : BitVec 64} {w : BitVec 32} {x : LdpOffset.Fields}
    {lo hi : BitVec 64} (r : Ready s pc w) (g : PairGuard s w x lo hi)
    (cyc : UserCycle Rat fullInventory s t) :
    Agree g4Locs (seeReset s).regs t.regs := by
  obtain ⟨c, a, f, B⟩ := r.start
  have H := B.H
  rw [← canon_eq_full I₀ rfl] at H
  have site := LineCert.siteLdpB_of_view fullInventory IsaWitness.Export.C2.cfgAtControlLocal
    IsaWitness.Export.S4.s4_fetchInstr x lo hi w B.H g.bt g.sp g.view
  have hend := kit_hend_of (w := w) H B.hcs B.hWR B.hRS cyc.1
  have hf := hfw_of_fetch B.hfetch
  obtain ⟨sExec,st,t1,sMid,v,⟨sF,drawn,hre⟩,_,est,_,post,_,hm,_,ha⟩ :=
    IsaWitness.Release.Export.KitLdpSp.ldp_instrB I₀ rfl IsaWitness.Export.C2.cfgAtControlLocal IsaWitness.Export.S4.s4_fetchInstr
      ⟨IsaWitness.Export.CallNoSee.primNoSee_call
        IsaWitness.ModelIface.Step.Export.ModelCallsNoSee.modelCallsNoSee⟩
      (IsaWitness.Release.Export.CanonDraws.canon_seeClean _ rfl) (IsaWitness.Release.Export.CanonDraws.canon_drawsSafe _ rfl Rat)
      H cyc _ hf g.cf x g.enc g.sf g.ov IsaWitness.Release.Export.DrawsPure.pure_AccessDescriptor
      (fun _ a b => b.regs = a.regs) (fun s0 hr => by
        obtain ⟨bt,sp,lse,_,_,read⟩ := site s0 hr
        refine ⟨bt,sp,lse,fun u D e m => ?_⟩
        obtain ⟨v,t,run,hp⟩ := plannedRead_run (read u D e m)
        exact ⟨v,t,run,hp.1⟩) InstrFrame.endFp hend
  have first : Agree g4Locs (seeReset s).regs sExec.regs :=
    InstrFrame.reachExec_agree g4Locs_reach IsaWitness.Export.S4.s4_fetchInstr (reachFetchHyp H) hre
  intro l hl
  have ini : Agree [l] (seeReset s).regs sExec.regs := by
    intro z hz
    rw [List.mem_singleton.mp hz]
    exact first l hl
  have se : Agree [l] sExec.regs st.regs := by
    rw [est]
    exact agree_of_restore (IsaWitness.Forms.Impl.BtiStep.see_frames _ _) (by
      have ok : ∀ z ∈ g4Locs, ∀ y ∈ IsaWitness.Forms.Impl.BtiStep.seeFootprint, y.overlaps z = false :=
        by decide +kernel
      exact ok l hl)
  have mid : Agree [l] st.regs sMid.regs := by
    rw [hm,post]
    apply agree_pairRegs
    · have ok : ∀ z ∈ g4Locs, ∀ i, (Loc.gpr i).overlaps z = false := by decide +kernel
      exact ok l hl
    have ok : ∀ z ∈ g4Locs, ∀ y ∈ IsaWitness.Forms.Impl.LdstKit.speFp, y.overlaps z = false :=
      by decide +kernel
    exact ok l hl
  exact agree_trans ini (agree_trans se (agree_trans mid
    (ha l (g4Locs_end l hl)))) l (List.mem_singleton_self l)

theorem pairAgree {s t : State} {pc : BitVec 64} {w : BitVec 32} {x : LdpOffset.Fields}
    {lo hi : BitVec 64} (r : Ready s pc w) (g : PairGuard s w x lo hi)
    (_rn : x.Rn.toNat ≠ 31) (_tc : LdpOffset.tc x = true) (cyc : UserCycle Rat fullInventory s t) :
    Agree g4Locs (seeReset s).regs t.regs :=
  pairAgreeBase r g cyc

open CertiFFI.Programs.Signer.Function.Card.LessThanBit
open CertiFFI.Card.Rules.Release.Export.S3Rebuild
open CertiFFI.Card.Rules.Release.Export.CycleKeepsUser

theorem walkStep {s t : State} {pc : BitVec 64} {w : BitVec 32} {r0 : Regs}
    {ls : List Loc} (r : Ready s pc w)
    (av : FormAvoidsOkPL @scallPT userPcall fullInventory (rebuildAvoid ++ ls) w)
    (inc : ∀ l ∈ walkLocs, l ∈ ls)
    (ag : Agree g4Locs (seeReset s).regs t.regs)
    (cyc : UserCycle Rat fullInventory s t)
    (wb : WalkBaseM r0 (seeReset s)) : WalkBaseM r0 (seeReset t) := by
  obtain ⟨c, a, f, B⟩ := r.start
  have aw := CT0Scope.walk_agree B
    (fun l hl => List.mem_append_left ls (avoidLocs_sub l hl))
    (fun l hl => List.mem_append_right rebuildAvoid (inc l hl)) av cyc
  obtain ⟨a1, a2, a3, a4⟩ := CT0Step.g4Kept_of_agree (s := seeReset s) (t := t) ag
  have pend := CT0Scope.pending_keep (s := seeReset s) (t := t) r.quiet
    (IsaWitness.Release.Export.GicPendingMono.instrCycle_gicPendingMono cyc)
  exact CT0Scope.walkBaseM_keep (t := t) wb aw a1 a2 a3 a4 pend

theorem walkRegStep {s t : State} {pc : BitVec 64} {w : BitVec 32} {r0 : Regs}
    (r : Ready s pc w)
    (av : FormAvoidsOkPL @scallPT userPcall fullInventory (rebuildAvoid ++ (walkLocs ++ g4Locs)) w)
    (cyc : UserCycle Rat fullInventory s t)
    (wb : WalkBaseM r0 (seeReset s)) : WalkBaseM r0 (seeReset t) := by
  obtain ⟨c, a, f, B⟩ := r.start
  have ag := IsaWitness.Release.Export.TwoRunCycleKeep.cycle_keeps_outside
    (als := rebuildAvoid ++ (walkLocs ++ g4Locs)) g4Locs_reach g4Locs_end B
    (fun l hl => List.mem_append_left _ (avoidLocs_sub l hl))
    (fun l hl => List.mem_append_right _ (List.mem_append_right _ hl)) av cyc
  exact walkStep r av (fun _ hl => List.mem_append_left _ hl) ag cyc wb

end CertiFFI.Programs.Signer.Function.Card.CTKernel.CT0Frames
end
