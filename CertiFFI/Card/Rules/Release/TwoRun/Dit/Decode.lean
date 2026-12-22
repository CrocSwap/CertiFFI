/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Step.Export.InstructionFacts.Cycle.Internal.Dit.Run
public import CertiFFI.Card.Rules.Release.TwoRun.Dit.Defs
@[expose] public noncomputable section
open Sail ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.ModelIface.Model
open IsaWitness.ModelIface.Decode.MissingSys
open IsaWitness.Forms.System.Missing11
namespace CertiFFI.Card.Rules.Release.TwoRun.Dit
open IsaWitness.Release.TwoRun
set_option autoImplicit false
set_option maxRecDepth 8192
local instance : IsaWitness.ModelIface.Step.StepFacts := IsaWitness.Std.SveV1.stepSupplier

theorem bti_start (n : Int) (s : State) (p : Prog) (b : Bool) (hb : s.regs.PSTATE.BTYPE = 0#2) :
    (BtiStep.decodePrefix n [] (EodCases.eodW b p)).run s = p.run (start n s) := by
  change (EodCases.eodW b p).run (start n s) = _
  cases b
  · rfl
  change (Prog.test btiFault _ p).run (start n s) = _
  rw [_root_.IsaWitness.Shim.IsaWitness.Std.Prog.run_test, btiFault_of_btype (see := n) hb _ rfl]
  rfl

theorem two (a b : SysOp) (s v : State) (ha : a.run s = .ok () s)
    (hb : b.run s = .ok () v) :
    (IsaWitness.ModelIface.Decode.MissingSys.sysSeq (.sys a) (.sys b)).run s =
      .ok () v := by
  simp only [IsaWitness.ModelIface.Decode.MissingSys.sysSeq,
    _root_.IsaWitness.Shim.IsaWitness.Std.Prog.run_call,
    Call.run, ha, hb, _root_.IsaWitness.Shim.IsaWitness.Std.Prog.run_done]

variable {real : Type} [SailReal real]

theorem save (t : BitVec 5) (s : State) (h : Ready (.save t) s) (pc : Int) :
    (__DecodeA64 (real := real) pc (Op.save t).word : SailM Unit) s =
      .ok () ((Op.save t).result s) := by
  let x : Mrs.Fields := ⟨1, 3, 4, 2, 5, t⟩
  have he := step_mrs (real := real) x.o0 x.op1 x.crn x.crm x.op2 t pc s _ h.ready
    rfl (Mrs.extra_ok.encode_mask x)
  refine he.trans ?_
  rw [bti_start _ _ _ _ h.btype]
  apply two
  · exact _root_.IsaWitness.Shim.IsaWitness.Std.SysTable.checkSystemAccess_off
      3 3 4 2 5 t 1 (start 701 s) h.tme
  · exact SysTable.Dit.read t (start 701 s) h.user.el0

theorem restore (t : BitVec 5) (s : State) (h : Ready (.restore t) s) (pc : Int) :
    (__DecodeA64 (real := real) pc (Op.restore t).word : SailM Unit) s =
      .ok () ((Op.restore t).result s) := by
  let x : Msr.Fields := ⟨1, 3, 4, 2, 5, t⟩
  have he := step_msr (real := real) x.o0 x.op1 x.crn x.crm x.op2 t pc s _ h.ready
    rfl (Msr.extra_ok.encode_mask x)
  refine he.trans ?_
  rw [bti_start _ _ _ _ h.btype]
  apply two
  · exact _root_.IsaWitness.Shim.IsaWitness.Std.SysTable.checkSystemAccess_off
      3 3 4 2 5 t 0 (start 702 s) h.tme
  · exact SysTable.Dit.write t (start 702 s) ((userCtx_seeSet s 702).mpr h.user)

theorem flags (t : BitVec 5) (s : State) (h : Ready (.flags t) s) (pc : Int) :
    (__DecodeA64 (real := real) pc (Op.flags t).word : SailM Unit) s =
      .ok () ((Op.flags t).result s) := by
  let x : Msr.Fields := ⟨1, 3, 4, 2, 0, t⟩
  have he := step_msr (real := real) x.o0 x.op1 x.crn x.crm x.op2 t pc s _ h.ready
    rfl (Msr.extra_ok.encode_mask x)
  refine he.trans ?_
  rw [bti_start _ _ _ _ h.btype]
  apply two
  · exact _root_.IsaWitness.Shim.IsaWitness.Std.SysTable.checkSystemAccess_off
      3 3 4 2 0 t 0 (start 702 s) h.tme
  · exact SysTable.Dit.nzcv t (start 702 s) ((userCtx_seeSet s 702).mpr h.user)

private theorem imm_body (b : BitVec 1) (s : State)
    (hd : featureAt s.regs .FEAT_DIT = true) (ht : featureAt s.regs .FEAT_TME = false) :
    (MsrImm.complete 3 2 (b.zeroExtend 4)).run s =
      .ok () (setDit (skipState [4662, 4663] s) b) := by
  let v := skipState [4662, 4663] s
  have ha := _root_.IsaWitness.Shim.IsaWitness.Std.SysTable.checkSystemAccess_off
    0#2 3 4#4 (b.zeroExtend 4) 2 31#5 0#1 s ht
  unfold MsrImm.complete
  rw [_root_.IsaWitness.Shim.IsaWitness.Std.Prog.run_call]
  simp only [Call.run, SysOp.run, ha]
  change (MsrImm.featureGate .FEAT_DIT .PSTATEField_DIT (b.zeroExtend 4)).run v = _
  unfold MsrImm.featureGate SimdAccess.testRegs
  rw [_root_.IsaWitness.Shim.IsaWitness.Std.Prog.run_test]
  have hv : featureAt v.regs .FEAT_DIT = true := hd
  simp only [hv, ↓reduceIte, MsrImm.writePState,
    _root_.IsaWitness.Shim.IsaWitness.Std.Prog.run_call, Call.run, SysOp.run, SysTable.Dit.imm,
    _root_.IsaWitness.Shim.IsaWitness.Std.Prog.run_done]
  have low : ∀ x : BitVec 1,
      BitVec.setWidth 1 (BitVec.join1 [BitVec.access (x.zeroExtend 4) 0]) = x := by decide
  rw [low]
  rfl

theorem setBit (b : BitVec 1) (s : State) (h : Ready (.setBit b) s) (pc : Int) :
    (__DecodeA64 (real := real) pc (Op.setBit b).word : SailM Unit) s =
      .ok () ((Op.setBit b).result s) := by
  have valid : ∀ x : BitVec 1,
      MsrImmediate.rawEncode ⟨3, x.zeroExtend 4, 2⟩ ≠ 0xD500405F#32 ∧
      MsrImmediate.rawEncode ⟨3, x.zeroExtend 4, 2⟩ ≠ 0xD500401F#32 := by decide
  let x : MsrImmediate.Fields := ⟨⟨3, b.zeroExtend 4, 2⟩, valid b⟩
  have he := MsrImm.step_msr_imm (real := real) 3 (b.zeroExtend 4) 2 pc s _ h.ready
    rfl (MsrImmediate.extra_ok.encode_mask x) x.property.1 x.property.2
  refine he.trans ?_
  change (BtiStep.decodePrefix 703 [] (EodCases.eodW (featureAt s.regs .FEAT_BTI)
    (MsrImm.complete 3 2 (b.zeroExtend 4)))).run s = _
  rw [bti_start _ _ _ _ h.btype]
  exact imm_body b (start 703 s) h.dit h.tme

end CertiFFI.Card.Rules.Release.TwoRun.Dit
