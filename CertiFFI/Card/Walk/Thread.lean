/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Walk.DirectReady
public import CertiFFI.Card.Walk.System
open IsaWitness.Release.Export.S3RebuildCfg (rebuildLocs)
open IsaWitness.Release.Export.SvebM1b (eretTop extraKept_trans)
open IsaWitness.Release.Export.Walk (BranchOk)
open IsaWitness.Release.Export.Walk.Site (el0ReadByte_seeReset)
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

open KitMem
open IsaWitness.Forms.System.Missing11
open IsaWitness.Release.Export.Walk.Site (el0ReadByte_seeReset)

namespace Table
variable {a : Table} {s₀ s t : State} {i : Nat}

theorem At.direct (cur : a.At s₀ i s) (good : a.Valid) (hi : i+1 < a.len)
    (e : a.Effect s t) (row : a.Row (i+1) t)
    (ag : Agree rebuildLocs (seeReset s).regs t.regs) (bt : BranchOk t) :
    a.Run 1 s t ∧ a.At s₀ (i+1) t := by
  have h : i < a.len := by omega
  have fr : ∀ p w, a.code p w → ∀ j < 4,
      el0ReadByte? t (p + BitVec.ofNat 64 j) =
        el0ReadByte? (seeReset s) (p + BitVec.ofNat 64 j) := by
    intro p w hc j hj
    obtain ⟨lo,out⟩ := good.safe p w hc j hj
    rw [el0ReadByte_seeReset]
    exact e.frame _ lo out
  obtain ⟨r,sm,sep,image,walk,agree⟩ := CertiFFI.Card.Walk.Ready.direct cur.cur.ready (code := a.code)
    cur.cur.small cur.cur.sep cur.cur.image e.cycle ag row.pc
    ((good.half hi).trans (good.half h).symm) (site hi) fr
  exact ⟨cur.ofFrame good h e walk agree,row,⟨r,sm,bt,sep,image⟩,cur.walk.trans walk,
    IsaWitness.Release.Export.CycleKeepsUser.agree_comp cur.agree agree,extraKept_trans cur.extra e.extra⟩

theorem thread (good : a.Valid) (hi : i+1 < a.len) (rt : BitVec 5)
    (cf : classifyForm (a.word i) = some Mrs.form)
    (enc : Mrs.encode (Step.tpidrFields rt) = a.word i) (dst : rt.toNat < 31)
    (nr : IsaWitness.Release.Export.CardNoRetry.NonRaiserWord (a.word i) = true)
    (ne : (a.word i).extractLsb' 12 20 ≠ eretTop)
    (fg : Step.FgtTpidrOff (seeReset s₀).regs)
    (pc : a.pc i + 4#64 = a.pc (i+1))
    (gpr : (a.gpr i).setIfInBounds rt.toNat (Register.TPIDR_EL0.get s₀.regs) = a.gpr (i+1))
    (sp : a.sp i = a.sp (i+1)) (view : a.view i = a.view (i+1))
    (test : ∀ t, a.test (i+1) t) : a.Block s₀ i 1 := by
  intro s h
  obtain ⟨t,_,_,r,ag,bt,_⟩ := mrs h.cur.ready rt cf enc dst nr ne h.cur.bt (h.fgt fg) h.cur.sep
  refine ⟨t,h.direct good hi ⟨r.cycle,r.kept.2,r.kept.1.2.2.2.2.2.2,?_⟩
    ⟨by rw [r.pc,h.pc,pc],by rw [r.gpr,h.gpr,h.tls,gpr],r.kept.1.1.trans (h.sp.trans sp),
      ?_,test t⟩ ag bt⟩
  · intro q lo _
    exact (r.frame q lo).trans (el0ReadByte_seeReset s q)
  · intro q hq
    rw [el0ReadByte_seeReset,r.frame q hq.low,h.view q hq,view]

end Table
end CertiFFI.Card.Walk
end
