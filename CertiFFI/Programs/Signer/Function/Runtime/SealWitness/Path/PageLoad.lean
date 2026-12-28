/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Runtime.SealWitness.Path.JoinMem
public import CertiFFI.Programs.Signer.Function.Runtime.SealWitness.Path.LaunchView
public import CertiFFI.Programs.Signer.Function.Runtime.SealWitness.Path.PageGuard
public import CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.Step.Sites2
public import CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.Step.Store
public import CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.Step.Load
public import CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.Step.PairCycle
public import CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Step.CycleHop
public import CertiFFI.Card.Rules.Release.Export.LineCert.LdpStp
public import CertiFFI.Card.Rules.Release.Export.LineCert.Rebuild

open IsaWitness.Release.Export.SvebM1b (extraKept_trans formAvoidsOkPL_append_left next_btype_s3)
open IsaWitness.Release.Export.KitLdpPost (baseVal)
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
open CertiFFI.Programs.Signer.Runtime.Seal
open ProgramWitness ArchWitness

theorem codeClear {v : BitVec 64} (hv : ArchWitness.untag v < 2^31)
    (pc : pageClass (vpn v * 4096) = some (false,true))
    (gp : (pte v).toNat.testBit 50 = false) :
    ClearPage (seeReset state) v := by
  rw [resetState]
  obtain ⟨c,h,hc,tb⟩ := lowConfig hv
  intro d hd a ha pa attr ng b e
  rw [h] at hd
  cases hd
  rw [(translations hc tb hv pc fetchAccess).2.2] at ha
  change a ∈ [good c v fetchAccess] at ha
  obtain rfl := List.mem_singleton.mp ha
  unfold good at e
  cases e
  exact gp

open Forms.LoadStore IsaWitness.Release.Export.KitLdpPost IsaWitness.Forms.Impl.LdstKit
variable {L : Layout} {o s t : State} {p q : Point} {m : Bytes}

theorem Visit.clearView (h : Visit L o p m s) (cp : ClearPage (seeReset o) p.pc)
    (cont : Continues p.word) (nr : IsaWitness.Release.Export.CardNoRetry.NonRaiserWord p.word = true)
    {see : Int} {dsz : Nat} {rn : BitVec 5} {off a : BitVec 64}
    {d : BitVec (dbytes dsz * 8)}
    (addr : baseVal rn s.regs + off = a)
    (sp : rn.toNat = 31 → (p.sp != Align_bits p.sp 16) = false)
    (sz : dbytes dsz = 1 ∨ dbytes dsz = 2 ∨ dbytes dsz = 4 ∨ dbytes dsz = 8 ∨ dbytes dsz = 16)
    (read : Reads L m a (dbytes dsz) d)
    (low : a.toNat + dbytes dsz ≤ 2 ^ 55)
    (al : Mem.Store.isAligned a (dbytes dsz) = true) :
    LoadView s p.word see dsz rn off d := by
  refine ⟨nr,formAvoidsOkPL_append_left cont.av,?_,h.track.sep,
    by rw [h.sp]; exact sp,sz,by rw [addr]; exact h.content.view read,
    by rw [addr]; exact h.normal read,by rw [addr]; exact low,by rw [addr]; exact al⟩
  rintro u ⟨f,draw,reach⟩
  exact (cp.walk h.track.walks).bti h.track.ready reach see

theorem Visit.afterLoad (h : Visit L o p m s) (e : Edge L p q) (cont : Continues p.word)
    (fpSafe : KeepsFP p.word)
    {rt : BitVec 5} {v : BitVec 64} (r : LoadPost s t rt v)
    (pc : p.pc + 4#64 = q.pc) (g : p.gpr.setIfInBounds rt.toNat v = q.gpr)
    (sp : p.sp = q.sp) (fl : q.flags = none)
    (v0 : q.q0 = p.q0) (v1 : q.q1 = p.q1) : Visit L o q m t := by
  obtain ⟨_,_,_,B⟩ := h.track.ready.start
  have ag := h.track.agree (formAvoidsOkPL_append_left cont.av) r.cycle
  exact ⟨h.track.advance r.cycle ag (by rw [r.pc,h.track.ready.atPC,pc])
      e.half e.next (.same r.frame),
    by rw [r.gpr,h.gpr,g],r.kept.1.1.trans (h.sp.trans sp),by simp [fl],
    h.vector v0 v1 r.kept.1.2.2.2.2.2.2,
    fun _ => (next_btype_s3 B cont.av cont.ne r.cycle).trans h.track.ready.next,
    extraKept_trans h.extra r.kept.2,h.content.same r.frame,h.fpNext fpSafe r.cycle⟩
end CertiFFI.Programs.Signer.Runtime.SealWitness.Path
end
