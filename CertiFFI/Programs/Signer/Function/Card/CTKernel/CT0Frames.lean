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

public import CertiFFI.Card.Walk.PairOff
public import CertiFFI.Card.Rules.Release.Export.SvebLdpAgree
public import CertiFFI.Programs.Signer.Function.Card.LessThanBit.CT0Step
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
open Forms.LoadStore
open CertiFFI.Card.Walk.Site

open CertiFFI.Card.Execution.Proof IsaWitness.Cycle.Proof.S3V2.SeeRetryInv
open CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Step
open CertiFFI.Card.Rules.Release.Export.KitLdpPost
open IsaWitness.Std.Mem.Store
open CertiFFI.Programs.Signer.Function.Card.LessThanBit.CT0CenLocs

theorem pairAgree {s t : State} {pc : BitVec 64} {w : BitVec 32} {x : LdpOffset.Fields}
    {lo hi : BitVec 64} (r : Ready s pc w) (g : PairGuard s w x lo hi)
    (rn : x.Rn.toNat ≠ 31) (tc : LdpOffset.tc x = true) (cyc : UserCycle Rat fullInventory s t) :
    Agree g4Locs (seeReset s).regs t.regs := by
  obtain ⟨c, a, f, B⟩ := r.start
  have H := B.H
  rw [← canon_eq_full I₀ rfl] at H
  have site := LineCert.siteLdpB_of_view fullInventory IsaWitness.Export.C2.cfgAtControlLocal
    IsaWitness.Export.S4.s4_fetchInstr x lo hi w B.H g.bt g.sp g.view
  have hend := kit_hend_of (w := w) H B.hcs B.hWR B.hRS cyc.1
  have hf := hfw_of_fetch B.hfetch
  have ha := ldp_agreeR I₀ rfl IsaWitness.Export.C2.cfgAtControlLocal IsaWitness.Export.S4.s4_fetchInstr
    ⟨IsaWitness.Export.CallNoSee.primNoSee_call
      IsaWitness.ModelIface.Step.Export.ModelCallsNoSee.modelCallsNoSee⟩
    (CanonDraws.canon_seeClean _ rfl) (CanonDraws.canon_drawsSafe _ rfl Rat)
    H cyc r.el _ hf g.cf x g.enc g.sf g.ov rn IsaWitness.Release.Export.DrawsPure.pure_AccessDescriptor
    g.rt g.rt2 lo hi (fun s0 hr => by
      obtain ⟨bt, _, lse, be, bind, read⟩ := site s0 hr
      refine ⟨bt, lse, be, ?_, ?_⟩
      · simpa [KitLdpPost.baseVal, rn] using bind
      · simpa [KitLdpPost.baseVal, rn, tc] using read) hend
  exact fun l hl => ha l (by revert l; decide +kernel) (by revert l; decide +kernel)
    (by revert l; decide +kernel) l (List.mem_singleton_self l)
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
    (GicPendingMono.instrCycle_gicPendingMono cyc)
  exact CT0Scope.walkBaseM_keep (t := t) wb aw a1 a2 a3 a4 pend

theorem walkRegStep {s t : State} {pc : BitVec 64} {w : BitVec 32} {r0 : Regs}
    (r : Ready s pc w)
    (av : FormAvoidsOkPL @scallPT userPcall fullInventory (rebuildAvoid ++ (walkLocs ++ g4Locs)) w)
    (cyc : UserCycle Rat fullInventory s t)
    (wb : WalkBaseM r0 (seeReset s)) : WalkBaseM r0 (seeReset t) := by
  obtain ⟨c, a, f, B⟩ := r.start
  have ag := TwoRunCycleKeep.cycle_keeps_outside
    (als := rebuildAvoid ++ (walkLocs ++ g4Locs)) g4Locs_reach g4Locs_end B
    (fun l hl => List.mem_append_left _ (avoidLocs_sub l hl))
    (fun l hl => List.mem_append_right _ (List.mem_append_right _ hl)) av cyc
  exact walkStep r av (fun _ hl => List.mem_append_left _ hl) ag cyc wb

end CertiFFI.Programs.Signer.Function.Card.CTKernel.CT0Frames
end
