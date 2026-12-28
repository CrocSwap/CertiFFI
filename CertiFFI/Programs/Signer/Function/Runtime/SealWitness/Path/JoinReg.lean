/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Runtime.SealWitness.Path.Csel
import CertiFFI.Card.Bridge.Release.Export.UserSveReached
public import CertiFFI.Programs.Signer.Function.Runtime.SealWitness.Path.Join
public import CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.Step.Sites2
public import CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.Step.Store
public import CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.Step.Load
public import CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.Step.PairCycle
public import CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Step.CycleHop
public import CertiFFI.Card.Rules.Release.Export.LineCert.LdpStp
public import CertiFFI.Card.Rules.Release.Export.LineCert.Rebuild

open IsaWitness.Release.Export.KitL1 (holdsU op64U)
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

theorem Visit.regFlags (h : Visit L o p m s) (e : Ordinary L p q)
    {d : Nat} {v : BitVec 64} {f : BitVec 4} (r : RegPost s t p.word d v f)
    (pc : p.pc + 4#64 = q.pc) (g : p.gpr.setIfInBounds d v = q.gpr)
    (sp : p.sp = q.sp) (fl : q.flags = some f ∨ q.flags = none)
    (v0 : q.q0 = p.q0) (v1 : q.q1 = p.q1) : Visit L o q m t := by
  refine h.advance e r.cycle (by rw [r.out.1,h.track.ready.atPC,pc])
    (by rw [r.out.2.1,h.gpr,g]) (r.out.2.2.2.1.trans (h.sp.trans sp))
    ?_ (h.vector v0 v1 r.vec) r.extra (.same (fun a _ => r.frame a))
    (h.content.same (fun a _ => r.frame a))
  intro x hx
  rcases fl with fl | fl <;> rw [fl] at hx
  · cases hx
    exact r.out.2.2.1
  · cases hx

theorem Visit.stack (h : Visit L o p m s) (e : Ordinary L p q)
    {v : BitVec 64} (r : SpPost s t v)
    (pc : p.pc + 4#64 = q.pc) (g : p.gpr = q.gpr) (sp : v = q.sp)
    (fl : Preserves p q) (v0 : q.q0 = p.q0) (v1 : q.q1 = p.q1) : Visit L o q m t :=
  h.advance e r.cycle (by rw [r.pc,h.track.ready.atPC,pc])
    (r.gpr.trans (h.gpr.trans g)) (r.sp.trans sp) (h.keep fl r.flags)
    (h.vector v0 v1 r.vec) r.extra (.same (fun a _ => r.frame a))
    (h.content.same (fun a _ => r.frame a))

theorem Visit.op64 (h : Visit L o p m s) (n : BitVec 5) :
    op64U n (projRegs s) = if h : n.toNat < 31 then p.gpr[n.toNat] else p.sp := by
  unfold op64U
  split
  · change s.regs.gpr[_] = _
    rw [h.gpr]
    rfl
  · exact h.sp

theorem Visit.userPC (h : Visit L o p m s) : (projRegs s).pc = p.pc := by
  simp [projRegs,h.track.ready.el,h.track.ready.atPC]

theorem Visit.holds (h : Visit L o p m s) {f : BitVec 4} (hf : p.flags = some f)
    (c : BitVec 4) :
    holdsU c (projRegs s) = Forms.Conditional.holds c
      { (default : ProcState) with
        N := Sail.BitVec.extractLsb f 3 3,
        Z := Sail.BitVec.extractLsb f 2 2, C := Sail.BitVec.extractLsb f 1 1,
        V := Sail.BitVec.extractLsb f 0 0 } := by
  obtain ⟨n,z,k,v⟩ := h.flags f hf
  simp [holdsU,projRegs,h.track.ready.el,n,z,k,v]
end CertiFFI.Programs.Signer.Runtime.SealWitness.Path
end
