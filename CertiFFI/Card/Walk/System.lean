/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Walk.Step
public import CertiFFI.Card.Walk.Mrs
public import CertiFFI.Card.Rules.Release.Export.CalleeSummary.Defs
open IsaWitness.Release.Export.S3RebuildCfg (rLocs rLocs_sub rebuildLocs tc_sub)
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

open S3Rebuild
open CertiFFI.Card.Rules.Release.Export.CalleeSummary (SysFrame sysLocs)
open IsaWitness.Std.Cycle.InstrFrame
namespace Table
variable {a : Table} {s t : State} {i : Nat}

theorem At.tls (h : a.At s i t) :
    Register.TPIDR_EL0.get t.regs = Register.TPIDR_EL0.get s.regs := h.extra.2.2.2.1

theorem At.fgt (cur : a.At s i t) (fg : Step.FgtTpidrOff (seeReset s).regs) :
    Step.FgtTpidrOff (seeReset t).regs := by
  have h := cur.agree
  have hF : (Loc.field .FeatureImpl) ∈ rebuildLocs :=
    rLocs_sub _ (by simp [rLocs, IsaWitness.Std.Cycle.InstrFrame.cfgLocs])
  refine Step.fgt_congr ?_ ?_ ?_ fg
  · have := congrArg (fun q : Regs => q.FeatureImpl) (h _ hF)
    simpa [Loc.copy] using this
  · exact agree_b64' h .SCR_EL3 (tc_sub _ (by simp [ArchFacts.translationControlLocs]))
  · exact agree_b64' h .HCR_EL2 (tc_sub _ (by simp [ArchFacts.translationControlLocs]))

private theorem bank {A B : Regs} (k : Bank_BitVec_64)
    (h : B.bank_BitVec_64 k = A.bank_BitVec_64 k) : Agree [.bBitVec_64 k] A B := by
  intro l hl
  cases List.mem_singleton.mp hl
  show { B with bank_BitVec_64 := RegMap.set B.bank_BitVec_64 k (A.bank_BitVec_64 k) } = B
  rw [← h]
  have eq : RegMap.set B.bank_BitVec_64 k (B.bank_BitVec_64 k) = B.bank_BitVec_64 := by
    funext j
    show (if j = k then _ else _) = _
    split <;> simp_all
  rw [eq]

theorem Run.sys (h : a.Run i s t) : SysFrame s t := by
  intro l hl
  rcases List.mem_append.mp hl with hl | hl
  · exact h.agree l hl
  · rcases List.mem_cons.mp hl with rfl | hl
    · exact bank (A := (seeReset s).regs) (B := (seeReset t).regs) .TPIDR_EL0
        h.extra.2.2.2.1 _ (List.mem_singleton.mpr rfl)
    · exact bank (A := (seeReset s).regs) (B := (seeReset t).regs) .TPIDRRO_EL0
        h.extra.2.2.2.2 _ hl
end Table
end CertiFFI.Card.Walk
end
