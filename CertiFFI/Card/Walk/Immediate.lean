/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Walk.Reg
public import CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Step.Reg
public import CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Step.Bytes
public import CertiFFI.Card.Rules.Release.Export.KitL1Frame
public import IsaWitness.Release.Export.KitL1Adrp

open IsaWitness.Release.Export.KitL1 (addrRelU addrRelW addrRel_hK addrRel_hW addrRel_hWf_keep addrRel_hWg addrRel_hWx addrRel_prog gprVec hWf_keep hWg_of_gpr moveWideG moveWide_hW moveWide_hWg moveWide_hWx moveWide_kept moveWide_prog userNZCV)
open IsaWitness.Release.Export.SvebM1b (btiCases_shape)
open IsaWitness.Release.Export.Walk (Ready)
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
open Forms.MoveWide Forms.AddressRelative KitL1

theorem movz {s : State} {pc : BitVec 64} {w : BitVec 32}
    (r : Ready s pc w) (g : RegGuard s w) (x : Forms.MoveWide.Fields)
    (cf : classifyForm w = some Movz.form) (enc : Movz.data.encode x = w)
    (good : Forms.MoveWide.bad x = false) :
    ∃ t, SailCycleV42 Rat s t ∧ t.regs.PSTATE.EL = 0#2 ∧
      RegPost s t w x.Rd.toNat (moveWideG .MoveWideOp_Z x (gprVec (projRegs s)))
        (userNZCV (projRegs s)) :=
  regForm r g _ Movz.data rfl cf _ _ _
    (Forms.MoveWide.writeResult .MoveWideOp_Z x) (Forms.MoveWide.footprint x) x enc
    (btiCases_shape _ _ _ x _ _ _ (moveWide_prog .MoveWideOp_Z x good) Rat)
    (moveWide_hW _ _) x.Rd.toNat (fun u => moveWideG .MoveWideOp_Z x (gprVec u))
    (hWg_of_gpr _ _ _ (moveWide_hWg .MoveWideOp_Z x))
    userNZCV (hWf_keep _ (fun r => (moveWide_kept _ _ r).1))
    (fun r => (moveWide_kept _ _ r).2) (moveWide_hWx _ _)

theorem adrp {s : State} {pc : BitVec 64} {w : BitVec 32}
    (r : Ready s pc w) (g : RegGuard s w) (x : Adrp.Fields)
    (cf : classifyForm w = some Adrp.form) (enc : Adrp.data.encode x = w) :
    ∃ t, SailCycleV42 Rat s t ∧ t.regs.PSTATE.EL = 0#2 ∧
      RegPost s t w (Adrp.operands x).Rd.toNat (addrRelU true (Adrp.operands x) (projRegs s))
        (userNZCV (projRegs s)) :=
  regForm r g _ Adrp.data rfl cf _ _ _
    (addrRelW true (Adrp.operands x))
    (IsaWitness.Forms.Impl.GprResult.footprint (Adrp.operands x).Rd) x enc
    (btiCases_shape _ _ _ x _ _ _ (addrRel_prog true Adrp.operands x) Rat)
    (addrRel_hW true (Adrp.operands x)) (Adrp.operands x).Rd.toNat (addrRelU true (Adrp.operands x))
    (addrRel_hWg true (Adrp.operands x)) userNZCV
    (addrRel_hWf_keep true (Adrp.operands x)) (addrRel_hK true (Adrp.operands x))
    (addrRel_hWx true (Adrp.operands x))
end CertiFFI.Card.Walk
end
