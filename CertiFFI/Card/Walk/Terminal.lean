/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Walk.Return
public import CertiFFI.Card.Walk.Ret
public import CertiFFI.Card.Walk.CallFrames
open IsaWitness.Release.Export.S3RebuildCfg (rebuildAvoid)
open IsaWitness.Release.Export.Walk.Site (el0ReadByte_seeReset)
open IsaWitness.Release.Export.CycleKeepsUserSplitPL (userPcall)
open IsaWitness.Release.Export.CycleKeepsUserSplitPT (scallPT)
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

open Forms.Branch KitMem Site
namespace Table
variable {a : Table} {s₀ s t : State} {i : Nat}

theorem Block.start (block : a.Block s₀ 0 i) (h : a.At s₀ 0 s₀) :
    ∃ t, a.Run i s₀ t ∧ a.At s₀ i t := by
  simpa only [Nat.zero_add] using block s₀ h

/-- A terminal RET X30 is checked as an indirect branch. Its branch-type
postcondition follows from RET itself, with no generic BTYPE avoidance. -/
theorem returnLR (good : a.Valid) (last : i+1 = a.len) (site : a.ReturnSite s₀)
    (front : a.Block s₀ 0 i) (entry : a.At s₀ 0 s₀)
    (cf : classifyForm (a.word i) = some RET.form) (enc : RET.encode ⟨30⟩ = a.word i)
    (nr : IsaWitness.Release.Export.CardNoRetry.NonRaiserWord (a.word i) = true)
    (ne : (a.word i).extractLsb' 12 20 ≠ 0b11010110100111110000#20)
    (av : FormAvoidsOkPL @scallPT userPcall fullInventory rebuildAvoid (a.word i))
    (lr : (a.gpr i)[30] = a.ret) (pc : a.ret = a.pc a.len)
    (gp : a.gpr i = a.gpr a.len) (sp : a.sp i = a.sp a.len)
    (view : a.view i = a.view a.len) (test : ∀ t, a.test a.len t) :
    ∃ t, a.Returned s₀ t ∧ a.Row a.len t := by
  obtain ⟨s,prev,h⟩ := front.start entry
  have lo := site.low
  have guard : RetGuard s (a.word i) ⟨30⟩ :=
    ⟨cf,enc,nr,av,h.cur.bt,h.cur.sep,rfl,by rw [h.gpr,lr]; omega⟩
  obtain ⟨t,_,_,r⟩ := CertiFFI.Card.Walk.ret h.cur.ready guard
  have hp : t.regs._PC = a.ret := by rw [r.pc,h.gpr,lr]
  refine ⟨t,h.finish good last prev site av (retClear h.cur.ready guard ne r.cycle)
    ⟨r.cycle,r.extra,r.vec,?_⟩ hp,hp.trans pc,r.gpr.trans (h.gpr.trans gp),
    r.sp.trans (h.sp.trans sp),?_,test t⟩
  · intro q _ _
    exact (r.frame q).trans (el0ReadByte_seeReset s q)
  · intro q hq
    rw [el0ReadByte_seeReset,r.frame,h.view q hq,view]

end Table
end CertiFFI.Card.Walk
end
