/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Walk.Cursor
public import CertiFFI.Card.Rules.Release.Export.KitL1Bits
public import CertiFFI.Card.Walk.AddSub
public import CertiFFI.Card.Walk.Readback
public import CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Step.Reg
public import CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Step.Bytes
public import CertiFFI.Card.Rules.Release.Export.KitL1Frame
public import IsaWitness.Release.Export.KitL1Sp
public import IsaWitness.Release.Export.KitBranchFrame
public import CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Step.Branch

open IsaWitness.Release.Export.KitL1 (addSubImmU awc_sub64 gprVec_projRegs onGpr op64U rd64G rd64_G)
open IsaWitness.Release.Export.SvebM1b (formAvoidsOkPL_append_left)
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
open Forms.LogicalShift KitL1

def copyX (dst src : BitVec 5) : Orr.Fields := ⟨1, 0, src, 0, 31, dst⟩

private theorem shl0 {w : Nat} (x : BitVec w) : x <<< (0 : Int) = x := by
  show BitVec.shiftLeft x 0 = x
  exact BitVec.shiftLeft_zero x

private theorem lsl0 : IsaWitness.Forms.Impl.Forms.AddSubShift.decShift 0#2 = .ShiftType_LSL := rfl

theorem copyX_value (s : State) (dst src : BitVec 5) :
    orrValue s (copyX dst src) = rd64G src s.regs.gpr := by
  unfold orrValue
  rw [gprVec_projRegs]
  simp [result, copyX, Orr.operands, rd64_G, onGpr,
    value, IsaWitness.Forms.Impl.Forms.VariableShift.shift,
    IsaWitness.Forms.Impl.Forms.LogicalImm.applyOp, IsaWitness.Forms.Impl.Forms.AddSubImm.opnd2,
    lsl0, shl0]
  rw [show rd64G 31#5 s.regs.gpr = 0#64 from rfl, BitVec.zero_or]

theorem Cursor.mov {code : Text} {s : State} {pc p : BitVec 64} {w v : BitVec 32}
    (cur : Cursor code s pc w) (hw : Continues w) (nr : IsaWitness.Release.Export.CardNoRetry.NonRaiserWord w = true)
    (dst src : BitVec 5) (cf : classifyForm w = some Orr.form) (enc : Orr.data.encode (copyX dst src) = w)
    (hp : pc + 4#64 = p) (half : p.getLsbD 55 = pc.getLsbD 55) (next : code p v) :
    ∃ t, UserCycle Rat fullInventory s t ∧ Cursor code t p v ∧ ReadFrame s t ∧
      t.regs.gpr = s.regs.gpr.setIfInBounds dst.toNat (rd64G src s.regs.gpr) ∧
      t.regs.SP_EL0 = s.regs.SP_EL0 := by
  obtain ⟨t, _, _, h⟩ := orr cur.ready (cur.guard hw nr) (copyX dst src) cf enc rfl
  have pc' : t.regs._PC = p := by rw [h.out.1, cur.ready.atPC, hp]
  obtain ⟨r, k⟩ := cur.advance hw h.cycle pc' half next (fun _ _ _ _ _ => h.frame _)
  have hg := h.out.2.1
  rw [copyX_value] at hg
  exact ⟨t, h.cycle, r, ⟨k, h.frame, h.vec, h.extra⟩, hg, h.out.2.2.2.1⟩

theorem Cursor.call {code : Text} {s : State} {pc p : BitVec 64} {w v : BitVec 32}
    (cur : Cursor code s pc w) (hw : Continues w) (nr : IsaWitness.Release.Export.CardNoRetry.NonRaiserWord w = true)
    (x : BitVec 26) (cf : classifyForm w = some Forms.Branch.BL.form) (enc : Forms.Branch.BL.encode x = w)
    (hp : pc + sign_extend (x +++ 0#2) 64 = p) (low : p.toNat < 2 ^ 55)
    (half : p.getLsbD 55 = pc.getLsbD 55) (next : code p v) :
    ∃ t, UserCycle Rat fullInventory s t ∧ Cursor code t p v ∧ ReadFrame s t ∧
      t.regs.gpr = s.regs.gpr.set 30 (pc + 4#64) (by decide) ∧
      t.regs.SP_EL0 = s.regs.SP_EL0 := by
  have target : Forms.Branch.BL.target x s.regs = p := by
    unfold Forms.Branch.BL.target
    rw [cur.ready.atPC, hp]
  have g : BlGuard s w x := ⟨cf, enc, nr, formAvoidsOkPL_append_left hw.av, cur.bt, cur.sep,
    by rw [target]; exact low⟩
  obtain ⟨t, _, _, h⟩ := bl cur.ready g
  obtain ⟨r, k⟩ := cur.advance hw h.cycle (h.pc.trans target) half next (fun _ _ _ _ _ => h.frame _)
  exact ⟨t, h.cycle, r, ⟨k, h.frame, h.vec, h.extra⟩, by rw [h.gpr, cur.ready.atPC], h.sp⟩
theorem Cursor.subStack {code : Text} {s : State} {pc p : BitVec 64} {w v : BitVec 32}
    (cur : Cursor code s pc w) (hw : Continues w) (nr : IsaWitness.Release.Export.CardNoRetry.NonRaiserWord w = true)
    (n : BitVec 12) (cf : classifyForm w = some IsaWitness.Forms.Impl.Forms.AddSubImm.Sub.form)
    (enc : IsaWitness.Forms.Impl.Forms.AddSubImm.Sub.data.encode ⟨1,31,31,n,0⟩ = w)
    (hp : pc + 4#64 = p) (half : p.getLsbD 55 = pc.getLsbD 55) (next : code p v) :
    ∃ t, UserCycle Rat fullInventory s t ∧ Cursor code t p v ∧ ReadFrame s t ∧
      t.regs.gpr = s.regs.gpr ∧ t.regs.SP_EL0 = s.regs.SP_EL0 - n.setWidth 64 := by
  obtain ⟨t, _, _, h⟩ := subSp cur.ready (cur.guard hw nr) ⟨1,31,31,n,0⟩ (show ¬ 31 < 31 by decide) cf enc
  have pc' : t.regs._PC = p := by rw [h.pc, cur.ready.atPC, hp]
  obtain ⟨r, k⟩ := cur.advance hw h.cycle pc' half next (fun _ _ _ _ _ => h.frame _)
  refine ⟨t, h.cycle, r, ⟨k, h.frame, h.vec, h.extra⟩, h.gpr, ?_⟩
  rw [h.sp]
  simp [addSubImmU, op64U, awc_sub64, IsaWitness.Forms.Impl.Forms.AddSubImm.immOf,
    IsaWitness.ModelIface.SailEq.zeroExtend_eq]
  rfl

end CertiFFI.Card.Walk
end
