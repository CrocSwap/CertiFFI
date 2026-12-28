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
public import CertiFFI.Card.Walk.CselMore
public import CertiFFI.Card.Walk.MovnAdr
public import CertiFFI.Card.Walk.Shift

/-! Reusable 64-bit ALU evaluators for CT scalar walk proofs. -/

open IsaWitness.Release.Export.KitL1 (addSubImmU bitfieldG gprVec holdsU moveWideG onGpr op64U operandG rd64G selectU userNZCV)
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
    have := IsaWitness.Release.Export.KitL1.awc_add64 a b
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
    simp [AddSubShift.rd64, IsaWitness.Release.Export.KitL1.onGpr, Nat.ne_of_lt lm,
      Vector.getElem?_eq_getElem lm, gprVec, projRegs]
  have hrn : AddSubShift.rd64 rn (onGpr (gprVec (projRegs s))) = s.regs.gpr[rn.toNat]'ln := by
    simp [AddSubShift.rd64, IsaWitness.Release.Export.KitL1.onGpr, Nat.ne_of_lt ln,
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
    have h := IsaWitness.Release.Export.KitL1.awc_sub64 (s.regs.gpr[rn.toNat]'ln) 0#64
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
    intro p hp; rw [IsaWitness.Release.Export.KitL1.holds_nzcv, hp]
    rcases bit1 p.N with hn | hn <;> rcases bit1 p.Z with hz | hz <;>
      rcases bit1 p.V with hv | hv <;> rw [hn, hz, hv] <;> decide
  rcases bit1 s.regs.PSTATE.C with h0 | h1
  · rw [h0, hclear _ rfl]; simp [IsaWitness.Release.Export.KitL1.onGpr, gprVec]
  · rw [h1, IsaWitness.Release.Export.Walk.Lower.carrySet _ rfl]; simp [IsaWitness.Release.Export.KitL1.onGpr, gprVec, AddSubImm.opnd2, Sail.BitVec.addInt]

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
  unfold AddSubShift.rd64 IsaWitness.Release.Export.KitL1.onGpr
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


/-- 64-bit unsigned subtraction carry/not-borrow bit (`1#1` iff `b.toNat ≤ a.toNat`). -/
def subCarry64 (a b : BitVec 64) : BitVec 1 :=
  if b.toNat ≤ a.toNat then 1#1 else 0#1

private theorem flagZ64 (n z c v : BitVec 1) :
    Sail.BitVec.extractLsb (((n +++ z) +++ c) +++ v) 2 2 = z := by
  rcases bit1 n with rfl | rfl <;> rcases bit1 z with rfl | rfl <;>
    rcases bit1 c with rfl | rfl <;> rcases bit1 v with rfl | rfl <;> decide

/-- `AddWithCarry a (~~~b) 1#1` gives `a - b`, `C = subCarry64 a b`, and `Z = (a == b)`. -/
theorem awc_sub64_cz (a b : BitVec 64) :
    (ArmFull.Functions.AddWithCarry a (~~~b) 1#1).1 = a - b ∧
    Sail.BitVec.extractLsb (ArmFull.Functions.AddWithCarry a (~~~b) 1#1).2 1 1 = subCarry64 a b ∧
    Sail.BitVec.extractLsb (ArmFull.Functions.AddWithCarry a (~~~b) 1#1).2 2 2 =
      (if a = b then 1#1 else 0#1) := by
  have h1 : (ArmFull.Functions.AddWithCarry a (~~~b) 1#1).1 = a - b := by
    have := IsaWitness.Release.Export.KitL1.awc_sub64 a b
    simpa [AddSubImm.opnd2, AddSubImm.cin] using this
  refine ⟨h1, ?_, ?_⟩
  · rw [IsaWitness.ModelIface.KitL1BitsM.awc64_snd, flagC]
    have ha := a.isLt; have hb := b.isLt
    have hnot : (~~~b).toNat = 2^64 - 1 - b.toNat := BitVec.toNat_not
    have hsum : (a + ~~~b + (1#1 : BitVec 1).setWidth 64).toNat =
        (a.toNat + (2^64 - 1 - b.toNat) + 1) % 2^64 := by
      simp [BitVec.toNat_add, hnot]
    simp only [subCarry64]
    by_cases h : b.toNat ≤ a.toNat
    · rw [ite_eq_left h, ite_eq_right]
      rw [hsum, hnot]; simp only [BitVec.toNat_ofNat]; omega
    · rw [ite_eq_right h, ite_eq_left]
      rw [hsum, hnot]; simp only [BitVec.toNat_ofNat]; omega
  · rw [IsaWitness.ModelIface.KitL1BitsM.awc64_snd, flagZ64]
    have hsub : a + ~~~b + (1#1 : BitVec 1).setWidth 64 = a - b := by
      bv_omega
    rw [hsub]
    by_cases h : a = b
    · subst h; simp [BitVec.sub_self, ArmFull.Functions.IsZero]
    · have hne : a - b ≠ 0#64 := fun heq => h (by bv_omega)
      have hz : ArmFull.Functions.IsZero (a - b) = false := by
        change (a - b == 0#64) = false; exact beq_false_of_ne hne
      rw [hz, ite_eq_right h]; rfl

/-- `subs xd, xn, xm` (64-bit, no shift): value `xn - xm`, `C = subCarry64 xn xm`, `Z = (xn == xm)`. -/
theorem subsShift64_val_cz (s : State) (rn rm rd : BitVec 5)
    (ln : rn.toNat < 31) (lm : rm.toNat < 31) :
    let r := AddSubShift.result true true ⟨1#1, 0#2, rm, 0#6, rn, rd⟩ (onGpr (gprVec (projRegs s)))
    r.1 = s.regs.gpr[rn.toNat]'ln - s.regs.gpr[rm.toNat]'lm ∧
    Sail.BitVec.extractLsb r.2 1 1 = subCarry64 (s.regs.gpr[rn.toNat]'ln) (s.regs.gpr[rm.toNat]'lm) ∧
    Sail.BitVec.extractLsb r.2 2 2 = (if s.regs.gpr[rn.toNat]'ln = s.regs.gpr[rm.toNat]'lm then 1#1 else 0#1) := by
  have hrm : AddSubShift.rd64 rm (onGpr (gprVec (projRegs s))) = s.regs.gpr[rm.toNat]'lm := by
    simp [AddSubShift.rd64, IsaWitness.Release.Export.KitL1.onGpr, Nat.ne_of_lt lm,
      Vector.getElem?_eq_getElem lm, gprVec, projRegs]
  have hrn : AddSubShift.rd64 rn (onGpr (gprVec (projRegs s))) = s.regs.gpr[rn.toNat]'ln := by
    simp [AddSubShift.rd64, IsaWitness.Release.Export.KitL1.onGpr, Nat.ne_of_lt ln,
      Vector.getElem?_eq_getElem ln, gprVec, projRegs]
  have hsh : ∀ v : BitVec 64, AddSubShift.shiftV (AddSubShift.decShift 0#2) v (0#6 : BitVec 6).toNat = v := by
    intro v; change v <<< (Sail.Int.toNatChecked (0 : Int)) = v; exact BitVec.shiftLeft_zero v
  simp only [AddSubShift.result, ↓reduceIte, AddSubImm.opnd2, AddSubImm.cin, hrm, hrn, hsh]
  exact awc_sub64_cz (s.regs.gpr[rn.toNat]'ln) (s.regs.gpr[rm.toNat]'lm)

/-- `csinv xd, xzr, xzr, ls` (`csetm xd, hi`, cond `9#4`): `-1#64` iff `C = 1#1 ∧ Z = 0#1`, else `0#64`. -/
theorem csinv_ls_xzr_val (s : State) (hel : s.regs.PSTATE.EL = 0#2) (rd : BitVec 5) :
    selectU false true (Conditional.Csinv.operands ⟨1#1, 31#5, 9#4, 31#5, rd⟩) (projRegs s) =
    if s.regs.PSTATE.C = 1#1 ∧ s.regs.PSTATE.Z = 0#1 then -1#64 else 0#64 := by
  unfold selectU Conditional.selectValue holdsU
  simp only [Conditional.Csinv.operands, projRegs, hel, beq_self_eq_true, ↓reduceIte,
    AddSubShift.rd64, show (31#5 : BitVec 5).toNat = 31 by decide, Conditional.alter]
  have hls : ∀ p : ProcState,
      Conditional.holds 9#4 p = (if p.C = 1#1 ∧ p.Z = 0#1 then false else true) := by
    intro p; rw [IsaWitness.Release.Export.KitL1.holds_nzcv]
    rcases bit1 p.N with hn | hn <;> rcases bit1 p.Z with hz | hz <;>
      rcases bit1 p.C with hc | hc <;> rcases bit1 p.V with hv | hv <;>
      rw [hn, hz, hc, hv] <;> decide
  rw [hls]
  rcases bit1 s.regs.PSTATE.C with hc | hc <;> rcases bit1 s.regs.PSTATE.Z with hz | hz <;>
    rw [hc, hz] <;> decide

/-- `orn xd, xzr, xm` (`mvn xd, xm`, 64-bit, no shift): `~~~xm`. -/
theorem orn64_xzr_val (s : State) (rm rd : BitVec 5) (lm : rm.toNat < 31) :
    logicalValue .LogicalOp_ORR true (LogicalShift.Orn.operands ⟨1#1, 0#2, rm, 0#6, 31#5, rd⟩) s =
    ~~~(s.regs.gpr[rm.toNat]'lm) := by
  unfold logicalValue LogicalShift.result LogicalShift.Orn.operands
  simp only [beq_self_eq_true, ↓reduceIte, AddSubShift.rd64,
    show (31#5 : BitVec 5).toNat = 31 by decide,
    Nat.ne_of_lt lm, Vector.getElem?_eq_getElem lm, Option.getD_some,
    IsaWitness.Release.Export.KitL1.onGpr, gprVec, projRegs, Vector.getElem_ofFn,
    BitVec.toNat_ofNat, Nat.zero_mod, LogicalShift.value, AddSubShift.decShift,
    AddSubImm.opnd2, VariableShift.shift, LogicalImm.applyOp]
  change 0#64 ||| ~~~(s.regs.gpr[rm.toNat]'lm <<< (0 : Nat)) = _
  rw [BitVec.shiftLeft_zero, BitVec.zero_or]

theorem userNZCV_C (s : State) (hel : s.regs.PSTATE.EL = 0#2) :
    Sail.BitVec.extractLsb (userNZCV (projRegs s)) 1 1 = s.regs.PSTATE.C := by
  unfold userNZCV; simp only [projRegs, hel, beq_self_eq_true, ↓reduceIte]
  rcases bit1 s.regs.PSTATE.N with hn | hn <;> rcases bit1 s.regs.PSTATE.Z with hz | hz <;>
    rcases bit1 s.regs.PSTATE.C with hc | hc <;> rcases bit1 s.regs.PSTATE.V with hv | hv <;>
    rw [hn, hz, hc, hv] <;> decide

theorem masks_63_63 (rn rd : BitVec 5)
    (hm : (Bitfield.masks ⟨1#1, 1#1, 63#6, 63#6, rn, rd⟩).isSome = true) :
    ((Bitfield.masks ⟨1#1, 1#1, 63#6, 63#6, rn, rd⟩).get hm).1 = -1#64 ∧
    ((Bitfield.masks ⟨1#1, 1#1, 63#6, 63#6, rn, rd⟩).get hm).2 = 1#64 := by
  have hmap : (Bitfield.masks ⟨1#1, 1#1, 63#6, 63#6, 0#5, 0#5⟩).map (fun p => (p.1.toNat, p.2.toNat)) =
      some (18446744073709551615, 1) := by decide +kernel
  have hsome : Bitfield.masks ⟨1#1, 1#1, 63#6, 63#6, 0#5, 0#5⟩ = some (-1#64, 1#64) := by
    cases h : Bitfield.masks ⟨1#1, 1#1, 63#6, 63#6, 0#5, 0#5⟩ with
    | none => simp [h] at hmap
    | some p =>
      simp only [h, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hmap
      congr 1; exact Prod.ext (BitVec.eq_of_toNat_eq hmap.1) (BitVec.eq_of_toNat_eq hmap.2)
  have hsome' : Bitfield.masks ⟨1#1, 1#1, 63#6, 63#6, rn, rd⟩ = some (-1#64, 1#64) := hsome
  have hget : (Bitfield.masks ⟨1#1, 1#1, 63#6, 63#6, rn, rd⟩).get hm = (-1#64, 1#64) := by
    have aux : ∀ {α : Type} {o : Option α} (h : o.isSome = true) {v : α}, o = some v → o.get h = v := by
      intro _ o h v hv; subst hv; rfl
    exact aux hm hsome'
  rw [hget]; exact ⟨rfl, rfl⟩


/-- `subs xd, xn, #imm` (64-bit, `sh = 0`): value `xn - zeroExtend 64 imm`, `C = subCarry64`. -/
theorem subsImm64_val_c (s : State) (rd rn : BitVec 5) (imm : BitVec 12) (ln : rn.toNat < 31) :
    let r := addSubImmU true ⟨1#1, rd, rn, imm, 0#1⟩ (projRegs s)
    r.1 = s.regs.gpr[rn.toNat]'ln - BitVec.zeroExtend 64 imm ∧
    Sail.BitVec.extractLsb r.2 1 1 = subCarry64 (s.regs.gpr[rn.toNat]'ln) (BitVec.zeroExtend 64 imm) := by
  have hop : op64U rn (projRegs s) = s.regs.gpr[rn.toNat]'ln := by
    simp only [op64U, projRegs, ln, ↓reduceDIte]; rfl
  unfold addSubImmU
  simp only [↓reduceIte, hop, AddSubImm.opnd2, AddSubImm.immOf, AddSubImm.cin]
  have h := awc_sub64_cz (s.regs.gpr[rn.toNat]'ln) (BitVec.setWidth 64 imm)
  exact ⟨by simpa [Sail.BitVec.zeroExtend, BitVec.zeroExtend] using h.1,
         by simpa [Sail.BitVec.zeroExtend, BitVec.zeroExtend] using h.2.1⟩

/-- `csel xd, xzr, xm, eq` (cond `0#4`): `if Z = 1#1 then 0#64 else xm`. -/
theorem csel_eq_xzr_val (s : State) (hel : s.regs.PSTATE.EL = 0#2) (rm rd : BitVec 5)
    (lm : rm.toNat < 31) :
    selectU false false (Conditional.Csel.operands ⟨1#1, rm, 0#4, 31#5, rd⟩) (projRegs s) =
    if s.regs.PSTATE.Z = 1#1 then 0#64 else s.regs.gpr[rm.toNat]'lm := by
  unfold selectU Conditional.selectValue holdsU
  simp only [Conditional.Csel.operands, projRegs, hel, beq_self_eq_true, ↓reduceIte,
    AddSubShift.rd64, show (31#5 : BitVec 5).toNat = 31 by decide,
    Nat.ne_of_lt lm, Vector.getElem?_eq_getElem lm, Option.getD_some,
    IsaWitness.Release.Export.KitL1.onGpr, gprVec, Conditional.alter, AddSubImm.opnd2]
  have heq : ∀ p : ProcState, Conditional.holds 0#4 p = (if p.Z = 1#1 then true else false) := by
    intro p; rw [IsaWitness.Release.Export.KitL1.holds_nzcv]
    rcases bit1 p.N with hn | hn <;> rcases bit1 p.Z with hz | hz <;>
      rcases bit1 p.C with hc | hc <;> rcases bit1 p.V with hv | hv <;>
      rw [hn, hz, hc, hv] <;> decide
  rw [heq]
  rcases bit1 s.regs.PSTATE.Z with hz | hz <;> simp [hz]

/-- `add xd, xn, xm, asr #63` (64-bit): `xn + xm.sshiftRight 63`. -/
theorem addShift_asr63_val (s : State) (rn rm rd : BitVec 5)
    (ln : rn.toNat < 31) (lm : rm.toNat < 31) :
    (AddSubShift.result false false ⟨1#1, 2#2, rm, 63#6, rn, rd⟩ (onGpr (gprVec (projRegs s)))).1 =
    s.regs.gpr[rn.toNat]'ln + (s.regs.gpr[rm.toNat]'lm).sshiftRight 63 := by
  have hrm : AddSubShift.rd64 rm (onGpr (gprVec (projRegs s))) = s.regs.gpr[rm.toNat]'lm := by
    simp [AddSubShift.rd64, IsaWitness.Release.Export.KitL1.onGpr, Nat.ne_of_lt lm,
      Vector.getElem?_eq_getElem lm, gprVec, projRegs]
  have hrn : AddSubShift.rd64 rn (onGpr (gprVec (projRegs s))) = s.regs.gpr[rn.toNat]'ln := by
    simp [AddSubShift.rd64, IsaWitness.Release.Export.KitL1.onGpr, Nat.ne_of_lt ln,
      Vector.getElem?_eq_getElem ln, gprVec, projRegs]
  have hsh : ∀ v : BitVec 64,
      AddSubShift.shiftV (AddSubShift.decShift 2#2) v (63#6 : BitVec 6).toNat = v.sshiftRight 63 := by
    intro v; rfl
  simp only [AddSubShift.result, ↓reduceIte, AddSubImm.opnd2, AddSubImm.cin, hrm, hrn, hsh]
  exact (awc_add64_c _ _).1

theorem userNZCV_Z (s : State) (hel : s.regs.PSTATE.EL = 0#2) :
    Sail.BitVec.extractLsb (userNZCV (projRegs s)) 2 2 = s.regs.PSTATE.Z := by
  unfold userNZCV; simp only [projRegs, hel, beq_self_eq_true, ↓reduceIte]
  rcases bit1 s.regs.PSTATE.N with hn | hn <;> rcases bit1 s.regs.PSTATE.Z with hz | hz <;>
    rcases bit1 s.regs.PSTATE.C with hc | hc <;> rcases bit1 s.regs.PSTATE.V with hv | hv <;>
    rw [hn, hz, hc, hv] <;> decide



/-- 64-bit unsigned addition with carry-in: carry-out bit (`1#1` iff `a + b + c ≥ 2^64`). -/
def adcCarry64 (a b : BitVec 64) (c : BitVec 1) : BitVec 1 :=
  if a.toNat + b.toNat + c.toNat ≥ 2^64 then 1#1 else 0#1

private theorem flagN64 (n z c v : BitVec 1) :
    Sail.BitVec.extractLsb (((n +++ z) +++ c) +++ v) 3 3 = n := by
  rcases bit1 n with rfl | rfl <;> rcases bit1 z with rfl | rfl <;>
    rcases bit1 c with rfl | rfl <;> rcases bit1 v with rfl | rfl <;> decide

/-- `AddWithCarry a b c` gives `a + b + c.setWidth 64` and `C = adcCarry64 a b c`. -/
theorem awc_adc64_c (a b : BitVec 64) (c : BitVec 1) :
    (ArmFull.Functions.AddWithCarry a b c).1 = a + b + c.setWidth 64 ∧
    Sail.BitVec.extractLsb (ArmFull.Functions.AddWithCarry a b c).2 1 1 = adcCarry64 a b c := by
  have ha := a.isLt; have hb := b.isLt; have hc := c.isLt
  have h1 : (ArmFull.Functions.AddWithCarry a b c).1 = a + b + c.setWidth 64 := by
    rcases bit1 c with rfl | rfl
    · rw [(awc_add64_c a b).1]; exact (BitVec.add_zero _).symm
    · have h := IsaWitness.Release.Export.KitL1.awc_sub64 a (~~~b)
      simp only [AddSubImm.opnd2, AddSubImm.cin, ↓reduceIte, BitVec.not_not] at h
      rw [h]; bv_omega
  refine ⟨h1, ?_⟩
  rw [IsaWitness.ModelIface.KitL1BitsM.awc64_snd, flagC]
  have hsum : (a + b + c.setWidth 64).toNat = (a.toNat + b.toNat + c.toNat) % 2^64 := by
    simp [BitVec.toNat_add, BitVec.toNat_setWidth]
  simp only [adcCarry64]
  by_cases h : a.toNat + b.toNat + c.toNat ≥ 2^64
  · rw [ite_eq_left h, ite_eq_right]
    rw [hsum]; omega
  · rw [ite_eq_right h, ite_eq_left]
    rw [hsum]; omega

/-- `adcs xd, xn, xm` (64-bit): value `xn + xm + C`, `C' = adcCarry64 xn xm C`. -/
theorem adcs64_val_c (s : State) (hel : s.regs.PSTATE.EL = 0#2) (rn rm rd : BitVec 5)
    (ln : rn.toNat < 31) (lm : rm.toNat < 31) :
    let r := carryResult false (AddSubCarry.Adcs.operands ⟨1#1, rm, rn, rd⟩) (projRegs s)
    r.1 = s.regs.gpr[rn.toNat]'ln + s.regs.gpr[rm.toNat]'lm + s.regs.PSTATE.C.setWidth 64 ∧
    Sail.BitVec.extractLsb r.2 1 1 = adcCarry64 (s.regs.gpr[rn.toNat]'ln) (s.regs.gpr[rm.toNat]'lm) s.regs.PSTATE.C := by
  simp only [carryResult, carryVal, AddSubCarry.Adcs.operands, ↓reduceIte, rd64G,
    Nat.ne_of_lt ln, Nat.ne_of_lt lm, Vector.getElem?_eq_getElem ln, Vector.getElem?_eq_getElem lm,
    Option.getD_some, gprVec, projRegs, Vector.getElem_ofFn, hel, beq_self_eq_true, AddSubImm.opnd2]
  exact awc_adc64_c (s.regs.gpr[rn.toNat]'ln) (s.regs.gpr[rm.toNat]'lm) s.regs.PSTATE.C

/-- `adc xd, xn, xm` (64-bit): value `xn + xm + C`. -/
theorem adc64_val (s : State) (hel : s.regs.PSTATE.EL = 0#2) (rn rm rd : BitVec 5)
    (ln : rn.toNat < 31) (lm : rm.toNat < 31) :
    (carryResult false (AddSubCarry.Adc.operands ⟨1#1, rm, rn, rd⟩) (projRegs s)).1 =
    s.regs.gpr[rn.toNat]'ln + s.regs.gpr[rm.toNat]'lm + s.regs.PSTATE.C.setWidth 64 := by
  simp only [carryResult, carryVal, AddSubCarry.Adc.operands, ↓reduceIte, rd64G,
    Nat.ne_of_lt ln, Nat.ne_of_lt lm, Vector.getElem?_eq_getElem ln, Vector.getElem?_eq_getElem lm,
    Option.getD_some, gprVec, projRegs, Vector.getElem_ofFn, hel, beq_self_eq_true, AddSubImm.opnd2]
  exact (awc_adc64_c (s.regs.gpr[rn.toNat]'ln) (s.regs.gpr[rm.toNat]'lm) s.regs.PSTATE.C).1

/-- `add xd, xn, xm` (64-bit, no shift): `xn + xm`. -/
theorem addShift64_val (s : State) (rn rm rd : BitVec 5)
    (ln : rn.toNat < 31) (lm : rm.toNat < 31) :
    (AddSubShift.result false false ⟨1#1, 0#2, rm, 0#6, rn, rd⟩ (onGpr (gprVec (projRegs s)))).1 =
    s.regs.gpr[rn.toNat]'ln + s.regs.gpr[rm.toNat]'lm :=
  (addsShift64_val_c s rn rm rd ln lm).1

/-- `adds xd, xn, #imm` (64-bit, `sh = 0`): value `xn + zeroExtend 64 imm`, `C = addCarry64`. -/
theorem addsImm64_val_c (s : State) (rd rn : BitVec 5) (imm : BitVec 12) (ln : rn.toNat < 31) :
    let r := addSubImmU false ⟨1#1, rd, rn, imm, 0#1⟩ (projRegs s)
    r.1 = s.regs.gpr[rn.toNat]'ln + BitVec.zeroExtend 64 imm ∧
    Sail.BitVec.extractLsb r.2 1 1 = addCarry64 (s.regs.gpr[rn.toNat]'ln) (BitVec.zeroExtend 64 imm) := by
  have hop : op64U rn (projRegs s) = s.regs.gpr[rn.toNat]'ln := by
    simp only [op64U, projRegs, ln, ↓reduceDIte]; rfl
  unfold addSubImmU
  simp only [↓reduceIte, hop, AddSubImm.opnd2, AddSubImm.immOf, AddSubImm.cin]
  have h := awc_add64_c (s.regs.gpr[rn.toNat]'ln) (BitVec.setWidth 64 imm)
  exact ⟨by simpa [Sail.BitVec.zeroExtend, BitVec.zeroExtend] using h.1,
         by simpa [Sail.BitVec.zeroExtend, BitVec.zeroExtend] using h.2⟩

/-- `csinc wd, wzr, wzr, lo` (`cset wd, hs`, `sf = 0, cond = 3#4`): `if C = 1#1 then 1#64 else 0#64`. -/
theorem csinc32_hs_xzr_val (s : State) (hel : s.regs.PSTATE.EL = 0#2) (rd : BitVec 5) :
    selectU true false (Conditional.Csinc.operands ⟨0#1, 31#5, 3#4, 31#5, rd⟩) (projRegs s) =
    if s.regs.PSTATE.C = 1#1 then 1#64 else 0#64 := by
  unfold selectU Conditional.selectValue holdsU
  simp only [Conditional.Csinc.operands, projRegs, hel, beq_self_eq_true, ↓reduceIte,
    show ((0#1 : BitVec 1) == 1#1) = false by decide, Bool.false_eq_true,
    AddSubShift.rd32, show (31#5 : BitVec 5).toNat = 31 by decide,
    Conditional.alter, Sail.BitVec.zeroExtend]
  have hclear : ∀ p : ProcState, p.C = 0#1 → Conditional.holds 3#4 p = true := by
    intro p hp; rw [IsaWitness.Release.Export.KitL1.holds_nzcv, hp]
    rcases bit1 p.N with hn | hn <;> rcases bit1 p.Z with hz | hz <;>
      rcases bit1 p.V with hv | hv <;> rw [hn, hz, hv] <;> decide
  rcases bit1 s.regs.PSTATE.C with h0 | h1
  · rw [h0, hclear _ rfl]; decide
  · rw [h1, IsaWitness.Release.Export.Walk.Lower.carrySet _ rfl]; decide

/-- `sbcs xd, xn, xzr` (64-bit) when result is `if b then 0#64 else -1#64`: `N = if b then 0#1 else 1#1`. -/
theorem sbcs64_xn_xzr_n_flag (s : State) (hel : s.regs.PSTATE.EL = 0#2) (rn rd : BitVec 5)
    (ln : rn.toNat < 31) (b : Bool)
    (hv : (if s.regs.PSTATE.C = 1#1 then s.regs.gpr[rn.toNat]'ln else s.regs.gpr[rn.toNat]'ln - 1#64) =
          (if b then 0#64 else -1#64)) :
    let r := carryResult true (AddSubCarry.Sbcs.operands ⟨1#1, 31#5, rn, rd⟩) (projRegs s)
    r.1 = (if b then 0#64 else -1#64) ∧
    Sail.BitVec.extractLsb r.2 3 3 = (if b then 0#1 else 1#1) := by
  have hval : (carryResult true (AddSubCarry.Sbcs.operands ⟨1#1, 31#5, rn, rd⟩) (projRegs s)).1 =
      (if b then 0#64 else -1#64) :=
    (sbc64_xn_xzr s hel rn rd ln).trans hv
  refine ⟨hval, ?_⟩
  simp only [carryResult, carryVal, AddSubCarry.Sbcs.operands, ↓reduceIte, rd64G, Nat.ne_of_lt ln,
    Vector.getElem?_eq_getElem ln, Option.getD_some, gprVec, projRegs, Vector.getElem_ofFn,
    hel, beq_self_eq_true, BitVec.toNat_ofNat, AddSubImm.opnd2]
  have hnot0 : ~~~(0#64 : BitVec 64) = -1#64 := by decide
  rw [hnot0, IsaWitness.ModelIface.KitL1BitsM.awc64_snd, flagN64]
  rcases bit1 s.regs.PSTATE.C with h0 | h1
  · rw [h0] at hv ⊢; simp only [show (0#1 = 1#1) = False by decide, ↓reduceIte] at hv ⊢
    have hsum : s.regs.gpr[rn.toNat]'ln + -1#64 + (0#1 : BitVec 1).setWidth 64 =
        s.regs.gpr[rn.toNat]'ln - 1#64 := by bv_omega
    change BitVec.setWidth 1 (Sail.BitVec.join1 [Sail.BitVec.access (s.regs.gpr[rn.toNat]'ln + -1#64 + (0#1 : BitVec 1).setWidth 64) 63]) = _
    rw [hsum, hv]; cases b <;> decide
  · rw [h1] at hv ⊢; simp only [↓reduceIte] at hv ⊢
    have hsum : s.regs.gpr[rn.toNat]'ln + -1#64 + (1#1 : BitVec 1).setWidth 64 =
        s.regs.gpr[rn.toNat]'ln := by bv_omega
    change BitVec.setWidth 1 (Sail.BitVec.join1 [Sail.BitVec.access (s.regs.gpr[rn.toNat]'ln + -1#64 + (1#1 : BitVec 1).setWidth 64) 63]) = _
    rw [hsum, hv]; cases b <;> decide

/-- `csel xd, xn, xm, mi` (cond `4#4`): `if N = 1#1 then xn else xm`. -/
theorem csel_mi_val (s : State) (hel : s.regs.PSTATE.EL = 0#2) (rn rm rd : BitVec 5)
    (ln : rn.toNat < 31) (lm : rm.toNat < 31) :
    selectU false false (Conditional.Csel.operands ⟨1#1, rm, 4#4, rn, rd⟩) (projRegs s) =
    if s.regs.PSTATE.N = 1#1 then s.regs.gpr[rn.toNat]'ln else s.regs.gpr[rm.toNat]'lm := by
  unfold selectU Conditional.selectValue holdsU
  simp only [Conditional.Csel.operands, projRegs, hel, beq_self_eq_true, ↓reduceIte,
    AddSubShift.rd64, Nat.ne_of_lt ln, Nat.ne_of_lt lm,
    Vector.getElem?_eq_getElem ln, Vector.getElem?_eq_getElem lm, Option.getD_some,
    IsaWitness.Release.Export.KitL1.onGpr, gprVec, Conditional.alter, AddSubImm.opnd2]
  have hmi : ∀ p : ProcState, Conditional.holds 4#4 p = (if p.N = 1#1 then true else false) := by
    intro p; rw [IsaWitness.Release.Export.KitL1.holds_nzcv]
    rcases bit1 p.N with hn | hn <;> rcases bit1 p.Z with hz | hz <;>
      rcases bit1 p.C with hc | hc <;> rcases bit1 p.V with hv | hv <;>
      rw [hn, hz, hc, hv] <;> decide
  rw [hmi]
  rcases bit1 s.regs.PSTATE.N with hn | hn <;> simp [hn]

theorem userNZCV_N (s : State) (hel : s.regs.PSTATE.EL = 0#2) :
    Sail.BitVec.extractLsb (userNZCV (projRegs s)) 3 3 = s.regs.PSTATE.N := by
  unfold userNZCV; simp only [projRegs, hel, beq_self_eq_true, ↓reduceIte]
  rcases bit1 s.regs.PSTATE.N with hn | hn <;> rcases bit1 s.regs.PSTATE.Z with hz | hz <;>
    rcases bit1 s.regs.PSTATE.C with hc | hc <;> rcases bit1 s.regs.PSTATE.V with hv | hv <;>
    rw [hn, hz, hc, hv] <;> decide

end CertiFFI.Programs.Signer.Function.CTKernel.Scalar.SimStep
end
