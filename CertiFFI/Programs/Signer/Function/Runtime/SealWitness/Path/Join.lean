/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Runtime.SealWitness.Path.MoveCall
import CertiFFI.Card.Bridge.Release.Export.UserSveReached
public import CertiFFI.Programs.Signer.Function.Runtime.SealWitness.Path.Point
public import CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.Step.Sites2
public import CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.Step.Store
public import CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.Step.Load
public import CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.Step.PairCycle
public import CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Step.CycleHop
public import CertiFFI.Card.Rules.Release.Export.LineCert.LdpStp
public import CertiFFI.Card.Rules.Release.Export.LineCert.Rebuild

open IsaWitness.Release.Export.KitL1 (addSubImmU awc_sub64 op64U rd64G userNZCV)
open IsaWitness.Release.Export.SvebM1b (formAvoidsOkPL_append_left)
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
open KitL1
variable {L : Layout} {o s t : State} {p q : Point} {m : Bytes}

def Preserves (p q : Point) : Prop :=
  q.flags = p.flags ∨ q.flags = none

theorem Visit.keep (h : Visit L o p m s) (eq : Preserves p q)
    (hf : t.regs.PSTATE.N = s.regs.PSTATE.N ∧ t.regs.PSTATE.Z = s.regs.PSTATE.Z ∧
      t.regs.PSTATE.C = s.regs.PSTATE.C ∧ t.regs.PSTATE.V = s.regs.PSTATE.V) :
    ∀ f, q.flags = some f → FlagsAt t.regs f := by
  rcases eq with eq | eq
  · exact h.preserveFlags eq hf
  · simp [eq]

theorem Visit.reg (h : Visit L o p m s) (e : Ordinary L p q)
    {d : Nat} {v : BitVec 64} (r : RegPost s t p.word d v (userNZCV (projRegs s)))
    (pc : p.pc + 4#64 = q.pc)
    (g : p.gpr.setIfInBounds d v = q.gpr)
    (sp : p.sp = q.sp) (fl : Preserves p q) (v0 : q.q0 = p.q0) (v1 : q.q1 = p.q1) :
    Visit L o q m t :=
  h.advance e r.cycle (by rw [r.out.1,h.track.ready.atPC,pc])
    (by rw [r.out.2.1,h.gpr,g]) (r.out.2.2.2.1.trans (h.sp.trans sp))
    (h.keep fl (r.out.flags_keep h.track.ready.el)) (h.vector v0 v1 r.vec)
    r.extra (.same (fun a _ => r.frame a)) (h.content.same (fun a _ => r.frame a))

open Forms.LogicalShift

theorem Segment.copy (e : Ordinary L p q) (dst src : BitVec 5)
    (cf : classifyForm p.word = some Orr.form) (enc : Orr.data.encode (copyX dst src) = p.word)
    (pc : p.pc + 4#64 = q.pc)
    (g : p.gpr.setIfInBounds dst.toNat (rd64G src p.gpr) = q.gpr)
    (sp : p.sp = q.sp) (fl : Preserves p q) (v0 : q.q0 = p.q0) (v1 : q.q1 = p.q1) :
    Segment L o p q m m 1 := by
  apply Segment.one e.toEdge
  intro s h
  obtain ⟨t,_,_,r⟩ := orr h.track.ready (h.guard e) (copyX dst src) cf enc rfl
  refine ⟨t,r.cycle,h.reg e r pc ?_ sp fl v0 v1⟩
  rw [copyX_value,h.gpr]
  exact g

theorem Visit.call (e : Ordinary L p q) (x : BitVec 26)
    (cf : classifyForm p.word = some Forms.Branch.BL.form)
    (enc : Forms.Branch.BL.encode x = p.word)
    (pc : p.pc + sign_extend (x +++ 0#2) 64 = q.pc) (low : q.pc.toNat < 2 ^ 55)
    (g : p.gpr.set 30 (p.pc + 4#64) (by decide) = q.gpr)
    (sp : p.sp = q.sp) (fl : q.flags = none) (v0 : q.q0 = p.q0) (v1 : q.q1 = p.q1) :
    ∀ s, Visit L o p m s → ∃ t, UserCycle Rat fullInventory s t ∧ Visit L o q m t := by
  intro s h
  have target : Forms.Branch.BL.target x s.regs = q.pc := by
    unfold Forms.Branch.BL.target
    rw [h.track.ready.atPC, pc]
  have guard : BlGuard s p.word x := ⟨cf,enc,e.nr,formAvoidsOkPL_append_left e.cont.av,
    h.bt e.clear,h.track.sep,by rw [target]; exact low⟩
  obtain ⟨t,_,_,r⟩ := bl h.track.ready guard
  exact ⟨t,r.cycle,h.advance e r.cycle (r.pc.trans target)
    (by rw [r.gpr,h.gpr,h.track.ready.atPC,g]) (r.sp.trans (h.sp.trans sp))
    (by simp [fl]) (h.vector v0 v1 r.vec) r.extra (.same (fun a _ => r.frame a))
    (h.content.same (fun a _ => r.frame a))⟩

theorem Segment.call (e : Ordinary L p q) (x : BitVec 26)
    (cf : classifyForm p.word = some Forms.Branch.BL.form)
    (enc : Forms.Branch.BL.encode x = p.word)
    (pc : p.pc + sign_extend (x +++ 0#2) 64 = q.pc) (low : q.pc.toNat < 2 ^ 55)
    (g : p.gpr.set 30 (p.pc + 4#64) (by decide) = q.gpr)
    (sp : p.sp = q.sp) (fl : q.flags = none) (v0 : q.q0 = p.q0) (v1 : q.q1 = p.q1) :
    Segment L o p q m m 1 :=
  Segment.one e.toEdge (Visit.call e x cf enc pc low g sp fl v0 v1)

theorem Segment.stack (e : Ordinary L p q) (n : BitVec 12)
    (cf : classifyForm p.word = some IsaWitness.Forms.Impl.Forms.AddSubImm.Sub.form)
    (enc : IsaWitness.Forms.Impl.Forms.AddSubImm.Sub.data.encode ⟨1,31,31,n,0⟩ = p.word)
    (pc : p.pc + 4#64 = q.pc) (g : p.gpr = q.gpr)
    (sp : p.sp - n.zeroExtend 64 = q.sp) (fl : Preserves p q)
    (v0 : q.q0 = p.q0) (v1 : q.q1 = p.q1) : Segment L o p q m m 1 := by
  apply Segment.one e.toEdge
  intro s h
  obtain ⟨t,_,_,r⟩ := subSp h.track.ready (h.guard e) ⟨1,31,31,n,0⟩ (show ¬ (31:Nat) < 31 by decide) cf enc
  refine ⟨t,r.cycle,h.advance e r.cycle (by rw [r.pc,h.track.ready.atPC,pc])
    (r.gpr.trans (h.gpr.trans g)) ?_ (h.keep fl r.flags) (h.vector v0 v1 r.vec)
    r.extra (.same (fun a _ => r.frame a)) (h.content.same (fun a _ => r.frame a))⟩
  rw [r.sp,← sp,← h.sp]
  simp [addSubImmU, op64U, awc_sub64, IsaWitness.Forms.Impl.Forms.AddSubImm.immOf,
    IsaWitness.ModelIface.SailEq.zeroExtend_eq]
  rfl
end CertiFFI.Programs.Signer.Runtime.SealWitness.Path
end
