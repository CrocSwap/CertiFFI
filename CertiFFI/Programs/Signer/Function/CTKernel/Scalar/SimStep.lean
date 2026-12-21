/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.CTKernel.Scalar.Common
public import CertiFFI.Card.Walk.Adds
public import CertiFFI.Card.Walk.AddSubCarry
public import CertiFFI.Card.Walk.Immediate
public import CertiFFI.Card.Walk.Movk
public import CertiFFI.Card.Walk.BitfieldMore
public import CertiFFI.Card.Walk.Ubfm
public import CertiFFI.Card.Walk.Csel

/-! Reusable 64-bit ALU evaluators for CT scalar walk proofs. -/

@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Function.CTKernel.Scalar.SimStep

open CertiFFI.Card.Walk
open CertiFFI.Card.Rules.Release.Export CertiFFI.Card.Rules.Release.Export.KitL1
open CertiFFI.Card.Rules.Release.Export.SvebM1b
open CertiFFI.Programs.Signer.Function.CTKernel.Scalar
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView
open IsaWitness.Forms.Impl IsaWitness.Forms.Impl.Forms
open Sail ArmFull

set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 4000000

/-- 64-bit unsigned addition carry bit (`1#1` iff `a.toNat + b.toNat ≥ 2^64`). -/
def addCarry64 (a b : BitVec 64) : BitVec 1 :=
  if a.toNat + b.toNat ≥ 2^64 then 1#1 else 0#1

private theorem bit1 (b : BitVec 1) : b = 0#1 ∨ b = 1#1 := by
  have h := b.isLt
  by_cases h0 : b.toNat = 0
  · left; exact BitVec.eq_of_toNat_eq h0
  · right; exact BitVec.eq_of_toNat_eq (by change b.toNat = 1; omega)

private theorem flagC (n z c v : BitVec 1) :
    Sail.BitVec.extractLsb (((n +++ z) +++ c) +++ v) 1 1 = c := by
  rcases bit1 n with rfl | rfl <;> rcases bit1 z with rfl | rfl <;>
    rcases bit1 c with rfl | rfl <;> rcases bit1 v with rfl | rfl <;> decide

/-- `AddWithCarry a b 0#1` gives sum `a + b` and carry `addCarry64 a b`. -/
theorem awc_add64_c (a b : BitVec 64) :
    (ArmFull.Functions.AddWithCarry a b 0#1).1 = a + b ∧
    Sail.BitVec.extractLsb (ArmFull.Functions.AddWithCarry a b 0#1).2 1 1 = addCarry64 a b := by
  have h1 : (ArmFull.Functions.AddWithCarry a b 0#1).1 = a + b := by
    have := KitL1.awc_add64 a b
    simpa [AddSubImm.opnd2, AddSubImm.cin] using this
  refine ⟨h1, ?_⟩
  rw [IsaWitness.ModelIface.KitL1BitsM.awc64_snd, flagC]
  have ha := a.isLt; have hb := b.isLt
  have h0 : (0#1 : BitVec 1).setWidth 64 = 0#64 := rfl
  have h0n : (0#1 : BitVec 1).toNat = 0 := rfl
  rw [h0, h0n, BitVec.add_zero]
  simp only [addCarry64]
  by_cases h : a.toNat + b.toNat ≥ 2^64
  · rw [ite_eq_left h, ite_eq_right]
    rw [BitVec.toNat_add]; omega
  · rw [ite_eq_right h, ite_eq_left]
    rw [BitVec.toNat_add]; omega

/-- `adds xd, xn, xm` (64-bit, no shift): value is `xn + xm`, C flag is `addCarry64 xn xm`. -/
theorem addsShift64_val_c (s : State) (rn rm rd : BitVec 5)
    (ln : rn.toNat < 31) (lm : rm.toNat < 31) :
    let r := AddSubShift.result true false ⟨1#1, 0#2, rm, 0#6, rn, rd⟩ (onGpr (gprVec (projRegs s)))
    r.1 = s.regs.gpr[rn.toNat]'ln + s.regs.gpr[rm.toNat]'lm ∧
    Sail.BitVec.extractLsb r.2 1 1 = addCarry64 (s.regs.gpr[rn.toNat]'ln) (s.regs.gpr[rm.toNat]'lm) := by
  have hrm : AddSubShift.rd64 rm (onGpr (gprVec (projRegs s))) = s.regs.gpr[rm.toNat]'lm := by
    simp [AddSubShift.rd64, KitL1.onGpr, Nat.ne_of_lt lm,
      Vector.getElem?_eq_getElem lm, gprVec, projRegs]
  have hrn : AddSubShift.rd64 rn (onGpr (gprVec (projRegs s))) = s.regs.gpr[rn.toNat]'ln := by
    simp [AddSubShift.rd64, KitL1.onGpr, Nat.ne_of_lt ln,
      Vector.getElem?_eq_getElem ln, gprVec, projRegs]
  have hsh : ∀ v : BitVec 64, AddSubShift.shiftV (AddSubShift.decShift 0#2) v (0#6 : BitVec 6).toNat = v := by
    intro v
    change v <<< (Sail.Int.toNatChecked (0 : Int)) = v
    exact BitVec.shiftLeft_zero v
  simp only [AddSubShift.result, ↓reduceIte, AddSubImm.opnd2, AddSubImm.cin, hrm, hrn, hsh]
  exact awc_add64_c (s.regs.gpr[rn.toNat]'ln) (s.regs.gpr[rm.toNat]'lm)

/-- `adds xd, xn, #imm` (64-bit, `sh = 0`): C flag is `addCarry64 xn (zeroExtend 64 imm)`. -/
theorem addsImm64_c (s : State) (rd rn : BitVec 5) (imm : BitVec 12) (ln : rn.toNat < 31) :
    Sail.BitVec.extractLsb (addSubImmU false ⟨1#1, rd, rn, imm, 0#1⟩ (projRegs s)).2 1 1 =
    addCarry64 (s.regs.gpr[rn.toNat]'ln) (BitVec.zeroExtend 64 imm) := by
  have hop : op64U rn (projRegs s) = s.regs.gpr[rn.toNat]'ln := by
    simp only [op64U, projRegs, ln, ↓reduceDIte]; rfl
  unfold addSubImmU
  simp only [↓reduceIte, hop, AddSubImm.opnd2, AddSubImm.immOf, AddSubImm.cin]
  simpa [Sail.BitVec.zeroExtend, BitVec.zeroExtend] using
    (awc_add64_c (s.regs.gpr[rn.toNat]'ln) (BitVec.setWidth 64 imm)).2

/-- `sbc xd, xzr, xzr`: `if C = 1#1 then 0#64 else -1#64`. -/
theorem sbc64_xzr_xzr (s : State) (hel : s.regs.PSTATE.EL = 0#2) (rd : BitVec 5) :
    (carryResult true (AddSubCarry.Sbc.operands ⟨1#1, 31#5, 31#5, rd⟩) (projRegs s)).1 =
    if s.regs.PSTATE.C = 1#1 then 0#64 else -1#64 := by
  simp only [carryResult, carryVal, AddSubCarry.Sbc.operands, ↓reduceIte, rd64G, projRegs,
    hel, beq_self_eq_true, BitVec.toNat_ofNat]
  rcases bit1 s.regs.PSTATE.C with h0 | h1
  · rw [h0]; decide
  · rw [h1]; decide

/-- `sbc xd, xn, xzr`: `if C = 1#1 then xn else xn - 1#64`. -/
theorem sbc64_xn_xzr (s : State) (hel : s.regs.PSTATE.EL = 0#2) (rn rd : BitVec 5)
    (ln : rn.toNat < 31) :
    (carryResult true (AddSubCarry.Sbc.operands ⟨1#1, 31#5, rn, rd⟩) (projRegs s)).1 =
    if s.regs.PSTATE.C = 1#1 then s.regs.gpr[rn.toNat]'ln else s.regs.gpr[rn.toNat]'ln - 1#64 := by
  simp only [carryResult, carryVal, AddSubCarry.Sbc.operands, ↓reduceIte, rd64G, Nat.ne_of_lt ln,
    Vector.getElem?_eq_getElem ln, Option.getD_some, gprVec, projRegs, Vector.getElem_ofFn,
    hel, beq_self_eq_true, BitVec.toNat_ofNat, AddSubImm.opnd2]
  have hnot0 : ~~~(0#64 : BitVec 64) = -1#64 := by decide
  rw [hnot0]
  rcases bit1 s.regs.PSTATE.C with h0 | h1
  · rw [h0]; simp only [show (0#1 = 1#1) = False by decide, ↓reduceIte]
    change (ArmFull.Functions.AddWithCarry (s.regs.gpr[rn.toNat]'ln) (-1#64) 0#1).1 = _
    rw [(awc_add64_c (s.regs.gpr[rn.toNat]'ln) (-1#64)).1]
    exact (BitVec.sub_eq_add_neg _ _).symm
  · rw [h1]; simp only [↓reduceIte]
    change (ArmFull.Functions.AddWithCarry (s.regs.gpr[rn.toNat]'ln) (-1#64) 1#1).1 = _
    have h := KitL1.awc_sub64 (s.regs.gpr[rn.toNat]'ln) 0#64
    simp only [AddSubImm.opnd2, AddSubImm.cin, ↓reduceIte, hnot0] at h
    rw [h]; exact BitVec.sub_zero _

/-- `csinc xd, xn, xn, lo` (`cinc xd, xn, hs`, cond `3#4`): `if C = 1#1 then xn + 1 else xn`. -/
theorem csinc_hs_val (s : State) (hel : s.regs.PSTATE.EL = 0#2) (rn rd : BitVec 5)
    (ln : rn.toNat < 31) :
    selectU true false (Conditional.Csinc.operands ⟨1#1, rn, 3#4, rn, rd⟩) (projRegs s) =
    if s.regs.PSTATE.C = 1#1 then s.regs.gpr[rn.toNat]'ln + 1#64 else s.regs.gpr[rn.toNat]'ln := by
  unfold selectU Conditional.selectValue holdsU
  simp only [Conditional.Csinc.operands, projRegs, hel, beq_self_eq_true, ↓reduceIte,
    AddSubShift.rd64, Nat.ne_of_lt ln, Vector.getElem?_eq_getElem ln, Option.getD_some,
    Conditional.alter]
  have hclear : ∀ p : ProcState, p.C = 0#1 → Conditional.holds 3#4 p = true := by
    intro p hp; rw [KitL1.holds_nzcv, hp]
    rcases bit1 p.N with hn | hn <;> rcases bit1 p.Z with hz | hz <;>
      rcases bit1 p.V with hv | hv <;> rw [hn, hz, hv] <;> decide
  rcases bit1 s.regs.PSTATE.C with h0 | h1
  · rw [h0, hclear _ rfl]; simp [KitL1.onGpr, gprVec]
  · rw [h1, Lower.carrySet _ rfl]; simp [KitL1.onGpr, gprVec, AddSubImm.opnd2, Sail.BitVec.addInt]

/-- `movz` 64-bit value is independent of old `Rd`, so concrete immediates close by `decide`. -/
theorem movz64_eq (s : State) (hw : BitVec 2) (imm : BitVec 16) (rd : BitVec 5) :
    moveWideG .MoveWideOp_Z ⟨1#1, hw, imm, rd⟩ (gprVec (projRegs s)) =
    MoveWide.moveResult .MoveWideOp_Z hw imm 0#64 := by
  have h1 : (ArmFull.MoveWideOp.MoveWideOp_Z == ArmFull.MoveWideOp.MoveWideOp_K) = false := by decide
  have h2 : (ArmFull.MoveWideOp.MoveWideOp_Z == ArmFull.MoveWideOp.MoveWideOp_N) = false := by decide
  simp [moveWideG, MoveWide.moveResult, h1, h2]

/-- `movn` 64-bit value is independent of old `Rd`, so concrete immediates close by `decide`. -/
theorem movn64_eq (s : State) (hw : BitVec 2) (imm : BitVec 16) (rd : BitVec 5) :
    moveWideG .MoveWideOp_N ⟨1#1, hw, imm, rd⟩ (gprVec (projRegs s)) =
    MoveWide.moveResult .MoveWideOp_N hw imm 0#64 := by
  have h1 : (ArmFull.MoveWideOp.MoveWideOp_N == ArmFull.MoveWideOp.MoveWideOp_K) = false := by decide
  have h2 : (ArmFull.MoveWideOp.MoveWideOp_N == ArmFull.MoveWideOp.MoveWideOp_N) = true := by decide
  simp [moveWideG, MoveWide.moveResult, h1, h2]

/-- `movk` 64-bit value given old `Rd = old`, so concrete `old` and `imm` close by `decide`. -/
theorem movk64_eq (s : State) (hw : BitVec 2) (imm : BitVec 16) (rd : BitVec 5)
    (ld : rd.toNat < 31) (old : BitVec 64) (ho : s.regs.gpr[rd.toNat]'ld = old) :
    moveWideG .MoveWideOp_K ⟨1#1, hw, imm, rd⟩ (gprVec (projRegs s)) =
    MoveWide.moveResult .MoveWideOp_K hw imm old := by
  simp [moveWideG, rd64G, Nat.ne_of_lt ld, Vector.getElem?_eq_getElem ld,
    gprVec, projRegs, ho]

theorem operandG_64 (s : State) (rn : BitVec 5) (ln : rn.toNat < 31) :
    operandG 64 rn (gprVec (projRegs s)) = s.regs.gpr[rn.toNat]'ln := by
  simp only [operandG, LogicalImm.operand, ↓reduceIte]
  apply BitVec.eq_of_toNat_eq
  simp only [Sail.BitVec.castWidth]
  unfold AddSubShift.rd64 KitL1.onGpr
  simp [Nat.ne_of_lt ln, Vector.getElem?_eq_getElem ln, gprVec, projRegs]

/-- `sbfm`/`ubfm` 64-bit value (`inzero = true`) depends only on `Rn`, not old `Rd`. -/
theorem bitfield64_inzero_eq (s : State) (extend : Bool) (immr imms : BitVec 6)
    (rn rd : BitVec 5) (ln : rn.toNat < 31)
    (hm : (Bitfield.masks ⟨1#1, 1#1, immr, imms, rn, rd⟩).isSome = true)
    (src wm tm : BitVec 64) (hs : s.regs.gpr[rn.toNat]'ln = src)
    (hwm : ((Bitfield.masks ⟨1#1, 1#1, immr, imms, rn, rd⟩).get hm).1 = wm)
    (htm : ((Bitfield.masks ⟨1#1, 1#1, immr, imms, rn, rd⟩).get hm).2 = tm) :
    bitfieldG extend true ⟨1#1, 1#1, immr, imms, rn, rd⟩
      ((Bitfield.masks ⟨1#1, 1#1, immr, imms, rn, rd⟩).get hm).1
      ((Bitfield.masks ⟨1#1, 1#1, immr, imms, rn, rd⟩).get hm).2
      (gprVec (projRegs s)) =
    BitVec.setWidth 64
      (Bitfield.result extend true 0#64 src immr.toNat imms.toNat wm tm) := by
  unfold bitfieldG
  rw [hwm, htm]
  change BitVec.setWidth 64
    (Bitfield.result extend true (operandG 64 rd (gprVec (projRegs s)))
      (operandG 64 rn (gprVec (projRegs s))) immr.toNat imms.toNat wm tm) = _
  rw [operandG_64 s rn ln, hs]
  simp only [Bitfield.result, ↓reduceIte]

end CertiFFI.Programs.Signer.Function.CTKernel.Scalar.SimStep
end
