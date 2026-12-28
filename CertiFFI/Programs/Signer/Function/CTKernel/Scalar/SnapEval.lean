/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Walk.OpStepMem
public import CertiFFI.Programs.Signer.Function.CTKernel.Scalar.SimStep
public import CertiFFI.Programs.Signer.Function.CTKernel.Scalar.CondSubN

/-! Pure symbolic evaluators for `OpStep` / `walk_gen --emit-blocks` snapshots
(`Vector (BitVec 64) 31` + `BitVec 4` + `Bytes`), powering joined proofs for
`ct_sc_add`, `ct_sc_from_bytes`, `ct_sc_mul`, `ct_sc_sqr_n`, and `ct_sc_inv`. -/

open IsaWitness.Release.Export.KitL1 (addSubImmU bitfieldG gprVec holdsU logicalImmG logicalOperandG moveWideG onGpr op64U operandG rd64G selectU)
@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Function.CTKernel.Scalar.SnapEval

open CertiFFI.Card.Walk CertiFFI.Card.Walk.OpStep
open CertiFFI.Card.Rules.Release.Export CertiFFI.Card.Rules.Release.Export.KitL1
open CertiFFI.Card.Rules.Release.Export.SvebM1b
open CertiFFI.Programs.Signer.Function.CTKernel.Scalar
open CertiFFI.Programs.Signer.Function.CTKernel.Scalar.SimStep
open CertiFFI.Programs.Signer.Function.CTKernel.Scalar.CondSubN
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView
open IsaWitness.Forms.Impl IsaWitness.Forms.Impl.Forms
open Sail ArmFull

set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 4000000

private theorem bit1 (b : BitVec 1) : b = 0#1 ∨ b = 1#1 := by
  have h := b.isLt
  by_cases h0 : b.toNat = 0
  · left; exact BitVec.eq_of_toNat_eq h0
  · right; exact BitVec.eq_of_toNat_eq (by change b.toNat = 1; omega)

private theorem flagN (n z c v : BitVec 1) :
    Sail.BitVec.extractLsb (((n +++ z) +++ c) +++ v) 3 3 = n := by
  rcases bit1 n with rfl | rfl <;> rcases bit1 z with rfl | rfl <;>
    rcases bit1 c with rfl | rfl <;> rcases bit1 v with rfl | rfl <;> decide

/-- `rd64G` on an in-bounds GPR index. -/
theorem rd64G_eq (g : Vector (BitVec 64) 31) (r : BitVec 5) (lr : r.toNat < 31) :
    rd64G r g = g[r.toNat]'lr := by
  simp [rd64G, Nat.ne_of_lt lr, Vector.getElem?_eq_getElem lr]

/-- `baseOf` on an in-bounds GPR index. -/
theorem baseOf_gpr (g : Vector (BitVec 64) 31) (sp : BitVec 64) (r : BitVec 5) (lr : r.toNat < 31) :
    baseOf g sp r = g[r.toNat]'lr := by
  simp [baseOf, Nat.ne_of_lt lr, rd64G_eq g r lr]

/-- `movz` on pure `g`. -/
theorem movzG_eq (g : Vector (BitVec 64) 31) (hw : BitVec 2) (imm : BitVec 16) (rd : BitVec 5) :
    moveWideG .MoveWideOp_Z ⟨1#1, hw, imm, rd⟩ g =
    MoveWide.moveResult .MoveWideOp_Z hw imm 0#64 := by
  have h1 : (ArmFull.MoveWideOp.MoveWideOp_Z == ArmFull.MoveWideOp.MoveWideOp_K) = false := by decide
  have h2 : (ArmFull.MoveWideOp.MoveWideOp_Z == ArmFull.MoveWideOp.MoveWideOp_N) = false := by decide
  simp [moveWideG, MoveWide.moveResult, h1, h2]

/-- `movn` on pure `g`. -/
theorem movnG_eq (g : Vector (BitVec 64) 31) (hw : BitVec 2) (imm : BitVec 16) (rd : BitVec 5) :
    moveWideG .MoveWideOp_N ⟨1#1, hw, imm, rd⟩ g =
    MoveWide.moveResult .MoveWideOp_N hw imm 0#64 := by
  have h1 : (ArmFull.MoveWideOp.MoveWideOp_N == ArmFull.MoveWideOp.MoveWideOp_K) = false := by decide
  have h2 : (ArmFull.MoveWideOp.MoveWideOp_N == ArmFull.MoveWideOp.MoveWideOp_N) = true := by decide
  simp [moveWideG, MoveWide.moveResult, h1, h2]

/-- `movk` on pure `g` given `g[rd] = old`. -/
theorem movkG_eq (g : Vector (BitVec 64) 31) (hw : BitVec 2) (imm : BitVec 16) (rd : BitVec 5)
    (ld : rd.toNat < 31) (old : BitVec 64) (ho : g[rd.toNat]'ld = old) :
    moveWideG .MoveWideOp_K ⟨1#1, hw, imm, rd⟩ g =
    MoveWide.moveResult .MoveWideOp_K hw imm old := by
  simp [moveWideG, rd64G_eq g rd ld, ho]

/-- `adds xd, xn, xm` (no shift) on pure `g`. -/
theorem addsShiftG_val_c (g : Vector (BitVec 64) 31) (rn rm rd : BitVec 5)
    (ln : rn.toNat < 31) (lm : rm.toNat < 31) :
    let r := AddSubShift.result true false ⟨1#1, 0#2, rm, 0#6, rn, rd⟩ (onGpr g)
    r.1 = g[rn.toNat]'ln + g[rm.toNat]'lm ∧
    Sail.BitVec.extractLsb r.2 1 1 = addCarry64 (g[rn.toNat]'ln) (g[rm.toNat]'lm) := by
  have hrm : AddSubShift.rd64 rm (onGpr g) = g[rm.toNat]'lm := by
    simp [AddSubShift.rd64, onGpr, Nat.ne_of_lt lm, Vector.getElem?_eq_getElem lm]
  have hrn : AddSubShift.rd64 rn (onGpr g) = g[rn.toNat]'ln := by
    simp [AddSubShift.rd64, onGpr, Nat.ne_of_lt ln, Vector.getElem?_eq_getElem ln]
  have hsh : ∀ v : BitVec 64, AddSubShift.shiftV (AddSubShift.decShift 0#2) v (0#6 : BitVec 6).toNat = v := by
    intro v; change v <<< (Sail.Int.toNatChecked (0 : Int)) = v; exact BitVec.shiftLeft_zero v
  simp only [AddSubShift.result, ↓reduceIte, AddSubImm.opnd2, AddSubImm.cin, hrm, hrn, hsh]
  exact awc_add64_c (g[rn.toNat]'ln) (g[rm.toNat]'lm)

/-- `add xd, xn, xm` (no shift) on pure `g`. -/
theorem addShiftG_val (g : Vector (BitVec 64) 31) (rn rm rd : BitVec 5)
    (ln : rn.toNat < 31) (lm : rm.toNat < 31) :
    (AddSubShift.result false false ⟨1#1, 0#2, rm, 0#6, rn, rd⟩ (onGpr g)).1 =
    g[rn.toNat]'ln + g[rm.toNat]'lm :=
  (addsShiftG_val_c g rn rm rd ln lm).1

/-- `sub xd, xzr, xm` (`neg xd, xm`, no shift) on pure `g`. -/
theorem subShiftG_xzr_val (g : Vector (BitVec 64) 31) (rm rd : BitVec 5) (lm : rm.toNat < 31) :
    (AddSubShift.result false true ⟨1#1, 0#2, rm, 0#6, 31#5, rd⟩ (onGpr g)).1 =
    0#64 - g[rm.toNat]'lm := by
  have hrm : AddSubShift.rd64 rm (onGpr g) = g[rm.toNat]'lm := by
    simp [AddSubShift.rd64, onGpr, Nat.ne_of_lt lm, Vector.getElem?_eq_getElem lm]
  have hrn : AddSubShift.rd64 31#5 (onGpr g) = 0#64 := by
    simp [AddSubShift.rd64]
  have hsh : ∀ v : BitVec 64, AddSubShift.shiftV (AddSubShift.decShift 0#2) v (0#6 : BitVec 6).toNat = v := by
    intro v; change v <<< (Sail.Int.toNatChecked (0 : Int)) = v; exact BitVec.shiftLeft_zero v
  simp only [AddSubShift.result, ↓reduceIte, AddSubImm.opnd2, AddSubImm.cin, hrm, hrn, hsh]
  exact (awc_sub64_cz 0#64 (g[rm.toNat]'lm)).1

/-- `adds xd, xn, #imm` (`sh = 0`) on `snapRegs`. -/
theorem addsImmG_val_c (pc : BitVec 64) (g : Vector (BitVec 64) 31) (sp : BitVec 64)
    (fl : BitVec 4) (rd rn : BitVec 5) (imm : BitVec 12) (ln : rn.toNat < 31) :
    let r := addSubImmU false ⟨1#1, rd, rn, imm, 0#1⟩ (snapRegs pc g sp fl)
    r.1 = g[rn.toNat]'ln + BitVec.zeroExtend 64 imm ∧
    Sail.BitVec.extractLsb r.2 1 1 = addCarry64 (g[rn.toNat]'ln) (BitVec.zeroExtend 64 imm) := by
  have hop : op64U rn (snapRegs pc g sp fl) = g[rn.toNat]'ln := by
    simp only [op64U, snapRegs, ln, ↓reduceDIte]; rfl
  unfold addSubImmU
  simp only [↓reduceIte, hop, AddSubImm.opnd2, AddSubImm.immOf, AddSubImm.cin]
  have h := awc_add64_c (g[rn.toNat]'ln) (BitVec.setWidth 64 imm)
  exact ⟨by simpa [Sail.BitVec.zeroExtend, BitVec.zeroExtend] using h.1,
         by simpa [Sail.BitVec.zeroExtend, BitVec.zeroExtend] using h.2⟩

/-- `adcs xd, xn, xm` via `carryVal`. -/
theorem adcsG_val_c (g : Vector (BitVec 64) 31) (c : BitVec 1)
    (rn rm rd : BitVec 5) (ln : rn.toNat < 31) (lm : rm.toNat < 31) :
    let r := carryVal false (AddSubCarry.Adcs.operands ⟨1#1, rm, rn, rd⟩) g c
    r.1 = g[rn.toNat]'ln + g[rm.toNat]'lm + c.setWidth 64 ∧
    Sail.BitVec.extractLsb r.2 1 1 = adcCarry64 (g[rn.toNat]'ln) (g[rm.toNat]'lm) c := by
  simp only [carryVal, AddSubCarry.Adcs.operands, beq_self_eq_true, ↓reduceIte, rd64G,
    Nat.ne_of_lt ln, Nat.ne_of_lt lm, Vector.getElem?_eq_getElem ln, Vector.getElem?_eq_getElem lm,
    Option.getD_some, AddSubImm.opnd2]
  exact awc_adc64_c (g[rn.toNat]'ln) (g[rm.toNat]'lm) c

/-- `adc xd, xn, xm` via `carryVal`. -/
theorem adcG_val (g : Vector (BitVec 64) 31) (c : BitVec 1)
    (rn rm rd : BitVec 5) (ln : rn.toNat < 31) (lm : rm.toNat < 31) :
    (carryVal false (AddSubCarry.Adc.operands ⟨1#1, rm, rn, rd⟩) g c).1 =
    g[rn.toNat]'ln + g[rm.toNat]'lm + c.setWidth 64 := by
  simp only [carryVal, AddSubCarry.Adc.operands, beq_self_eq_true, ↓reduceIte, rd64G,
    Nat.ne_of_lt ln, Nat.ne_of_lt lm, Vector.getElem?_eq_getElem ln, Vector.getElem?_eq_getElem lm,
    Option.getD_some, AddSubImm.opnd2]
  exact (awc_adc64_c (g[rn.toNat]'ln) (g[rm.toNat]'lm) c).1

/-- `sbc xd, xzr, xzr` via `carryVal`. -/
theorem sbcG_xzr_xzr (g : Vector (BitVec 64) 31) (c : BitVec 1) (rd : BitVec 5) :
    (carryVal true (AddSubCarry.Sbc.operands ⟨1#1, 31#5, 31#5, rd⟩) g c).1 =
    if c = 1#1 then 0#64 else -1#64 := by
  simp only [carryVal, AddSubCarry.Sbc.operands, beq_self_eq_true, ↓reduceIte, rd64G,
    BitVec.toNat_ofNat]
  rcases bit1 c with h0 | h1
  · rw [h0]; decide
  · rw [h1]; decide

/-- `sbc xd, xn, xzr` via `carryVal`. -/
theorem sbcG_xn_xzr (g : Vector (BitVec 64) 31) (c : BitVec 1)
    (rn rd : BitVec 5) (ln : rn.toNat < 31) :
    (carryVal true (AddSubCarry.Sbc.operands ⟨1#1, 31#5, rn, rd⟩) g c).1 =
    if c = 1#1 then g[rn.toNat]'ln else g[rn.toNat]'ln - 1#64 := by
  simp only [carryVal, AddSubCarry.Sbc.operands, beq_self_eq_true, ↓reduceIte, rd64G,
    Nat.ne_of_lt ln, Vector.getElem?_eq_getElem ln, Option.getD_some, BitVec.toNat_ofNat,
    AddSubImm.opnd2]
  have hnot0 : ~~~(0#64 : BitVec 64) = -1#64 := by decide
  rw [hnot0]
  rcases bit1 c with h0 | h1
  · rw [h0]; simp only [show (0#1 = 1#1) = False by decide, ↓reduceIte]
    rw [(awc_add64_c (g[rn.toNat]'ln) (-1#64)).1]; exact (BitVec.sub_eq_add_neg _ _).symm
  · rw [h1]; simp only [↓reduceIte]
    have h := IsaWitness.Release.Export.KitL1.awc_sub64 (g[rn.toNat]'ln) 0#64
    simp only [AddSubImm.opnd2, AddSubImm.cin, ↓reduceIte, hnot0] at h
    rw [h]; exact BitVec.sub_zero _

/-- `sbcs xd, xn, xzr` via `carryVal` when result is `carryFlag b`. -/
theorem sbcsG_xn_xzr_n_flag (g : Vector (BitVec 64) 31) (c : BitVec 1)
    (rn rd : BitVec 5) (ln : rn.toNat < 31) (b : Bool)
    (hv : (if c = 1#1 then g[rn.toNat]'ln else g[rn.toNat]'ln - 1#64) = carryFlag b) :
    let r := carryVal true (AddSubCarry.Sbcs.operands ⟨1#1, 31#5, rn, rd⟩) g c
    r.1 = carryFlag b ∧ Sail.BitVec.extractLsb r.2 3 3 = (if b then 0#1 else 1#1) := by
  have hval : (carryVal true (AddSubCarry.Sbcs.operands ⟨1#1, 31#5, rn, rd⟩) g c).1 =
      carryFlag b := (sbcG_xn_xzr g c rn rd ln).trans hv
  refine ⟨hval, ?_⟩
  simp only [carryVal, AddSubCarry.Sbcs.operands, beq_self_eq_true, ↓reduceIte, rd64G,
    Nat.ne_of_lt ln, Vector.getElem?_eq_getElem ln, Option.getD_some, BitVec.toNat_ofNat,
    AddSubImm.opnd2]
  have hnot0 : ~~~(0#64 : BitVec 64) = -1#64 := by decide
  rw [hnot0, IsaWitness.ModelIface.KitL1BitsM.awc64_snd, flagN]
  rcases bit1 c with h0 | h1
  · rw [h0] at hv ⊢; simp only [show (0#1 = 1#1) = False by decide, ↓reduceIte] at hv ⊢
    have hsum : g[rn.toNat]'ln + -1#64 + (0#1 : BitVec 1).setWidth 64 = g[rn.toNat]'ln - 1#64 := by bv_omega
    rw [hsum, hv]; cases b <;> decide
  · rw [h1] at hv ⊢; simp only [↓reduceIte] at hv ⊢
    have hsum : g[rn.toNat]'ln + -1#64 + (1#1 : BitVec 1).setWidth 64 = g[rn.toNat]'ln := by bv_omega
    rw [hsum, hv]; cases b <;> decide

/-- `csinc xd, xn, xn, lo` (`cinc xd, xn, hs`, cond `3#4`) on `snapRegs`. -/
theorem csincG_hs_val (pc : BitVec 64) (g : Vector (BitVec 64) 31) (sp : BitVec 64)
    (fl : BitVec 4) (rn rd : BitVec 5) (ln : rn.toNat < 31) :
    selectU true false (Conditional.Csinc.operands ⟨1#1, rn, 3#4, rn, rd⟩) (snapRegs pc g sp fl) =
    if Sail.BitVec.extractLsb fl 1 1 = 1#1 then g[rn.toNat]'ln + 1#64 else g[rn.toNat]'ln := by
  unfold selectU Conditional.selectValue holdsU
  simp only [Conditional.Csinc.operands, snapRegs, ↓reduceIte, AddSubShift.rd64,
    Nat.ne_of_lt ln, Vector.getElem?_eq_getElem ln, Option.getD_some,
    Conditional.alter]
  have hclear : ∀ p : ProcState, p.C = 0#1 → Conditional.holds 3#4 p = true := by
    intro p hp; rw [IsaWitness.Release.Export.KitL1.holds_nzcv, hp]
    rcases bit1 p.N with hn | hn <;> rcases bit1 p.Z with hz | hz <;>
      rcases bit1 p.V with hv | hv <;> rw [hn, hz, hv] <;> decide
  rcases bit1 (Sail.BitVec.extractLsb fl 1 1) with h0 | h1
  · rw [h0, hclear _ rfl]; simp [onGpr, gprVec]
  · rw [h1, IsaWitness.Release.Export.Walk.Lower.carrySet _ rfl]; simp [onGpr, gprVec, AddSubImm.opnd2, Sail.BitVec.addInt]

/-- `csinc wd, wzr, wzr, lo` (`cset wd, hs`, `sf = 0, cond = 3#4`) on `snapRegs`. -/
theorem csinc32G_hs_xzr_val (pc : BitVec 64) (g : Vector (BitVec 64) 31) (sp : BitVec 64)
    (fl : BitVec 4) (rd : BitVec 5) :
    selectU true false (Conditional.Csinc.operands ⟨0#1, 31#5, 3#4, 31#5, rd⟩) (snapRegs pc g sp fl) =
    if Sail.BitVec.extractLsb fl 1 1 = 1#1 then 1#64 else 0#64 := by
  unfold selectU Conditional.selectValue holdsU
  simp only [Conditional.Csinc.operands, snapRegs, ↓reduceIte,
    show ((0#1 : BitVec 1) == 1#1) = false by decide, Bool.false_eq_true,
    AddSubShift.rd32, show (31#5 : BitVec 5).toNat = 31 by decide,
    Conditional.alter, Sail.BitVec.zeroExtend]
  have hclear : ∀ p : ProcState, p.C = 0#1 → Conditional.holds 3#4 p = true := by
    intro p hp; rw [IsaWitness.Release.Export.KitL1.holds_nzcv, hp]
    rcases bit1 p.N with hn | hn <;> rcases bit1 p.Z with hz | hz <;>
      rcases bit1 p.V with hv | hv <;> rw [hn, hz, hv] <;> decide
  rcases bit1 (Sail.BitVec.extractLsb fl 1 1) with h0 | h1
  · rw [h0, hclear _ rfl]; decide
  · rw [h1, IsaWitness.Release.Export.Walk.Lower.carrySet _ rfl]; decide

/-- `csel xd, xn, xm, mi` (cond `4#4`) on `snapRegs`. -/
theorem cselG_mi_val (pc : BitVec 64) (g : Vector (BitVec 64) 31) (sp : BitVec 64)
    (fl : BitVec 4) (rn rm rd : BitVec 5) (ln : rn.toNat < 31) (lm : rm.toNat < 31) :
    selectU false false (Conditional.Csel.operands ⟨1#1, rm, 4#4, rn, rd⟩) (snapRegs pc g sp fl) =
    if Sail.BitVec.extractLsb fl 3 3 = 1#1 then g[rn.toNat]'ln else g[rm.toNat]'lm := by
  unfold selectU Conditional.selectValue holdsU
  simp only [Conditional.Csel.operands, snapRegs, beq_self_eq_true, ↓reduceIte, AddSubShift.rd64,
    Nat.ne_of_lt ln, Nat.ne_of_lt lm, Vector.getElem?_eq_getElem ln, Vector.getElem?_eq_getElem lm,
    Option.getD_some, onGpr, gprVec, Conditional.alter, AddSubImm.opnd2]
  have hmi : ∀ p : ProcState, Conditional.holds 4#4 p = (if p.N = 1#1 then true else false) := by
    intro p; rw [IsaWitness.Release.Export.KitL1.holds_nzcv]
    rcases bit1 p.N with hn | hn <;> rcases bit1 p.Z with hz | hz <;>
      rcases bit1 p.C with hc | hc <;> rcases bit1 p.V with hv | hv <;>
      rw [hn, hz, hc, hv] <;> decide
  rw [hmi]
  rcases bit1 (Sail.BitVec.extractLsb fl 3 3) with hn | hn <;> simp [hn]

/-- `and xd, xn, xm` (no shift) on pure `g`. -/
theorem andShiftG_val (g : Vector (BitVec 64) 31) (rn rm rd : BitVec 5)
    (ln : rn.toNat < 31) (lm : rm.toNat < 31) :
    (LogicalShift.result .LogicalOp_AND false (LogicalShift.And.operands ⟨1#1, 0#2, rm, 0#6, rn, rd⟩) (onGpr g)).1 =
    g[rn.toNat]'ln &&& g[rm.toNat]'lm := by
  unfold LogicalShift.result LogicalShift.And.operands
  simp only [beq_self_eq_true, ↓reduceIte, AddSubShift.rd64, onGpr,
    Nat.ne_of_lt ln, Nat.ne_of_lt lm, Vector.getElem?_eq_getElem ln, Vector.getElem?_eq_getElem lm,
    Option.getD_some, BitVec.toNat_ofNat, Nat.zero_mod, LogicalShift.value, AddSubShift.decShift,
    AddSubImm.opnd2, VariableShift.shift, LogicalImm.applyOp, Bool.false_eq_true]
  change g[rn.toNat]'ln &&& (g[rm.toNat]'lm <<< (0 : Nat)) = _
  rw [BitVec.shiftLeft_zero]

/-- `and xd, xn, #1` (`immr = 0, imms = 0`) on pure `g`. -/
theorem andImm1G_val (g : Vector (BitVec 64) 31) (rn rd : BitVec 5) (ln : rn.toNat < 31)
    (hm : (LogicalImm.masks ⟨1#1, 1#1, 0#6, 0#6, rn, rd⟩).isSome = true) :
    Sail.BitVec.zeroExtend (logicalImmG .LogicalOp_AND rn
      ((LogicalImm.masks ⟨1#1, 1#1, 0#6, 0#6, rn, rd⟩).get hm).1 g) 64 =
    g[rn.toNat]'ln &&& 1#64 := by
  have hmap : (LogicalImm.masks ⟨1#1, 1#1, 0#6, 0#6, 0#5, 0#5⟩).map (fun p => p.1.toNat) = some 1 := by
    decide +kernel
  have h1 : ((LogicalImm.masks ⟨1#1, 1#1, 0#6, 0#6, rn, rd⟩).get hm).1 = 1#64 := by
    have hsome : LogicalImm.masks ⟨1#1, 1#1, 0#6, 0#6, 0#5, 0#5⟩ =
        (LogicalImm.masks ⟨1#1, 1#1, 0#6, 0#6, rn, rd⟩) := rfl
    cases h : LogicalImm.masks ⟨1#1, 1#1, 0#6, 0#6, 0#5, 0#5⟩ with
    | none => simp [h] at hmap
    | some p =>
      simp only [h, Option.map_some, Option.some.injEq] at hmap
      have h' : LogicalImm.masks ⟨1#1, 1#1, 0#6, 0#6, rn, rd⟩ = some p := hsome.symm.trans h
      have hget : (LogicalImm.masks ⟨1#1, 1#1, 0#6, 0#6, rn, rd⟩).get hm = p := by
        have aux : ∀ {α : Type} {o : Option α} (h : o.isSome = true) {v : α}, o = some v → o.get h = v := by
          intro _ o h v hv; subst hv; rfl
        exact aux hm h'
      rw [hget]; exact BitVec.eq_of_toNat_eq hmap
  rw [h1]
  simp only [logicalImmG, logicalOperandG, rd64G_eq g rn ln,
    LogicalImm.applyOp, Sail.BitVec.zeroExtend, BitVec.castWidth]
  rfl

/-- `sbfm xd, xn, #63, #63` on pure `g` given `g[rn] = carryFlag b`. -/
theorem sbfm63G_carryFlag (g : Vector (BitVec 64) 31) (rn rd : BitVec 5) (ln : rn.toNat < 31)
    (hm : (Bitfield.masks ⟨1#1, 1#1, 63#6, 63#6, rn, rd⟩).isSome = true)
    (b : Bool) (hs : g[rn.toNat]'ln = carryFlag b) :
    bitfieldG true true ⟨1#1, 1#1, 63#6, 63#6, rn, rd⟩
      ((Bitfield.masks ⟨1#1, 1#1, 63#6, 63#6, rn, rd⟩).get hm).1
      ((Bitfield.masks ⟨1#1, 1#1, 63#6, 63#6, rn, rd⟩).get hm).2 g = carryFlag b := by
  obtain ⟨hwm, htm⟩ := masks_63_63 rn rd hm
  unfold bitfieldG; rw [hwm, htm]
  have hop : operandG 64 rn g = carryFlag b := by
    simp only [operandG, LogicalImm.operand, ↓reduceIte]
    apply BitVec.eq_of_toNat_eq; simp only [Sail.BitVec.castWidth]
    unfold AddSubShift.rd64 onGpr
    simp [Nat.ne_of_lt ln, Vector.getElem?_eq_getElem ln, hs]
  change BitVec.setWidth 64 (Bitfield.result true true (operandG 64 rd g) (operandG 64 rn g) 63 63 (-1#64) 1#64) = _
  rw [hop]; simp only [Bitfield.result, ↓reduceIte]
  cases b <;> (apply BitVec.eq_of_toNat_eq; decide +kernel)


/-- Single byte insertion used to describe the public REV value. -/
def revLane64 (src : BitVec 64) (pos : Nat × Nat) (dst : BitVec 64) :=
  Sail.BitVec.updateSubrange' dst pos.2 8 (BitVec.extractLsb' pos.1 8 src)

def reverse64 (src : BitVec 64) :=
  [(0,56),(8,48),(16,40),(24,32),(32,24),(40,16),(48,8),(56,0)].foldl
    (fun dst pos => revLane64 src pos dst) 0

theorem rev64G_val (g : Vector (BitVec 64) 31) (rn : BitVec 5) (ln : rn.toNat < 31) :
    Reversal.Byte.value .X64 rn (onGpr g) = reverse64 (g[rn.toNat]'ln) := by
  change reverse64 (AddSubShift.rd64 rn (onGpr g)) = _
  simp only [AddSubShift.rd64, onGpr, Nat.ne_of_lt ln, Vector.getElem?_eq_getElem ln,
    Option.getD_some, ↓reduceIte]

/-- 64-bit `mov xd, xm` (`orr xd, xzr, xm`) over `onGpr g`. -/
theorem orrMovG_val (g : Vector (BitVec 64) 31) (rm rd : BitVec 5) (lm : rm.toNat < 31) :
    (LogicalShift.result .LogicalOp_ORR false
      (LogicalShift.Orr.operands ⟨1#1, 0#2, rm, 0#6, 31#5, rd⟩)
      (onGpr g)).1 = g[rm.toNat]'lm := by
  unfold LogicalShift.result LogicalShift.Orr.operands
  simp only [beq_self_eq_true, ↓reduceIte, AddSubShift.rd64, onGpr,
    Nat.ne_of_lt lm, Vector.getElem?_eq_getElem lm,
    Option.getD_some, BitVec.toNat_ofNat, Nat.zero_mod, LogicalShift.value, AddSubShift.decShift,
    AddSubImm.opnd2, VariableShift.shift, LogicalImm.applyOp, Bool.false_eq_true]
  change 0#64 ||| (g[rm.toNat]'lm <<< (0 : Nat)) = _
  rw [BitVec.shiftLeft_zero, BitVec.zero_or]

/-- 64-bit `storeData` over `onGpr g`. -/
theorem storeData64_onGpr (g : Vector (BitVec 64) 31) (r : BitVec 5) (lr : r.toNat < 31) :
    IsaWitness.Forms.Impl.LdstKit.storeData 64 r (onGpr g) = g[r.toNat]'lr := by
  simp [IsaWitness.Forms.Impl.LdstKit.storeData, onGpr, Nat.ne_of_lt lr, lr]

private theorem int_subrange_nat_63_0 (n : Nat) :
    ArmFull.Functions.integer_subrange (n : Int) 63 0 = BitVec.ofNat 64 n := by
  change (BitVec.ofInt 65 n).extractLsb' 0 64 = _
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.extractLsb',BitVec.toNat_ofNat,BitVec.toNat_ofInt,Nat.shiftRight_eq_div_pow]
  omega

private theorem int_subrange_nat_127_64 (n : Nat) :
    ArmFull.Functions.integer_subrange (n : Int) 127 64 = BitVec.ofNat 64 (n / 2 ^ 64) := by
  change (BitVec.ofInt 129 n).extractLsb' 64 64 = _
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.extractLsb',BitVec.toNat_ofNat,BitVec.toNat_ofInt,Nat.shiftRight_eq_div_pow]
  omega

theorem align_bits16_toNat (x : BitVec 64) :
    (ArmFull.Functions.Align_bits x 16).toNat = (x.toNat / 16) * 16 := by
  change ((BitVec.ofInt 65 (ArmFull.Functions.fdiv_int (Int.ofNat x.toNat) 16 * 16)).extractLsb' 0 64).toNat = _
  have div : ArmFull.Functions.fdiv_int (Int.ofNat x.toNat) 16 = Int.ofNat (x.toNat / 16) := by
    have nn : decide (Int.ofNat x.toNat < (0 : Int)) = false :=
      decide_eq_false (Int.not_lt.mpr (Int.natCast_nonneg x.toNat))
    unfold ArmFull.Functions.fdiv_int
    simp only [nn, show decide ((16 : Int) < 0) = false by decide,
      Bool.false_and,Bool.and_false,Bool.false_eq_true,↓reduceIte]
    <;> rfl
  rw [div]
  have hx := x.isLt
  change (((x.toNat / 16) * 16) % 2 ^ 65) % 2 ^ 64 = (x.toNat / 16) * 16
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]

/-- 64-bit `mul xd, xn, xm` (`madd xd, xn, xm, xzr`) over `g`. -/
theorem mulG_val (g : Vector (BitVec 64) 31) (rn rm rd : BitVec 5)
    (ln : rn.toNat < 31) (lm : rm.toNat < 31) :
    mulVal (Multiply.Madd.op ⟨1#1, rm, 31#5, rn, rd⟩)
      (Multiply.Madd.operands ⟨1#1, rm, 31#5, rn, rd⟩) g =
      (g[rn.toNat]'ln) * (g[rm.toNat]'lm) := by
  unfold mulVal Multiply.Madd.op Multiply.Madd.operands
  simp only [beq_self_eq_true, Bool.false_eq_true, ↓reduceIte,
    rd64G_eq g rn ln, rd64G_eq g rm lm]
  have hzr : rd64G 31#5 g = 0#64 := by unfold rd64G; simp
  rw [hzr]
  simp only [BitVec.toNat_ofNat, Nat.zero_mod, Int.natCast_zero, Int.zero_add,
    ← Int.natCast_mul, int_subrange_nat_63_0]
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_mul]

/-- 64-bit `umulh xd, xn, xm` over `g`. -/
theorem umulhG_val (g : Vector (BitVec 64) 31) (rn rm rd : BitVec 5)
    (ln : rn.toNat < 31) (lm : rm.toNat < 31) :
    mulVal (Multiply.Umulh.op ⟨rm, rn, rd⟩)
      (Multiply.Umulh.operands ⟨rm, rn, rd⟩) g =
      BitVec.ofNat 64 (((g[rn.toNat]'ln).toNat * (g[rm.toNat]'lm).toNat) / 2 ^ 64) := by
  unfold mulVal Multiply.Umulh.op Multiply.Umulh.operands
  simp only [↓reduceIte, rd64G_eq g rn ln, rd64G_eq g rm lm,
    ← Int.natCast_mul, int_subrange_nat_127_64]

/-- 64-bit `subs xd, xn, xm` (`cmp xn, xm` when `rd = 31`) carry flag: `C = 1 ↔ xm ≤ xn`. -/
theorem subsShiftG_c (g : Vector (BitVec 64) 31) (rn rm rd : BitVec 5)
    (ln : rn.toNat < 31) (lm : rm.toNat < 31) :
    Sail.BitVec.extractLsb
      (AddSubShift.result true true ⟨1#1, 0#2, rm, 0#6, rn, rd⟩ (onGpr g)).2 1 1 =
      (if (g[rm.toNat]'lm).toNat ≤ (g[rn.toNat]'ln).toNat then 1#1 else 0#1) := by
  unfold AddSubShift.result
  simp only [↓reduceIte, AddSubShift.rd64, onGpr,
    Nat.ne_of_lt ln, Nat.ne_of_lt lm, Vector.getElem?_eq_getElem ln, Vector.getElem?_eq_getElem lm,
    Option.getD_some, BitVec.toNat_ofNat, Nat.zero_mod, AddSubShift.decShift,
    AddSubImm.opnd2]
  change Sail.BitVec.extractLsb
    (ArmFull.Functions.AddWithCarry (g[rn.toNat]'ln) (~~~((g[rm.toNat]'lm) <<< (0 : Nat))) 1#1).2 1 1 = _
  rw [BitVec.shiftLeft_zero]
  have h := (awc_sub64_cz (g[rn.toNat]'ln) (g[rm.toNat]'lm)).2.1
  rw [h]; rfl

/-- `cinc xd, xn, cc` (`csinc xd, xn, xn, hs`, cond = `2#4`) on `snapRegs`. -/
theorem csincG_cc_val (pc : BitVec 64) (g : Vector (BitVec 64) 31) (sp : BitVec 64)
    (fl : BitVec 4) (rn rd : BitVec 5) (ln : rn.toNat < 31) :
    selectU true false (Conditional.Csinc.operands ⟨1#1, rn, 2#4, rn, rd⟩) (snapRegs pc g sp fl) =
    if Sail.BitVec.extractLsb fl 1 1 = 0#1 then g[rn.toNat]'ln + 1#64 else g[rn.toNat]'ln := by
  unfold selectU Conditional.selectValue holdsU
  simp only [Conditional.Csinc.operands, snapRegs, ↓reduceIte, AddSubShift.rd64,
    Nat.ne_of_lt ln, Vector.getElem?_eq_getElem ln, Option.getD_some,
    Conditional.alter]
  have hcond : ∀ p : ProcState, Conditional.holds 2#4 p = (if p.C = 1#1 then true else false) := by
    intro p; rw [IsaWitness.Release.Export.KitL1.holds_nzcv]
    rcases bit1 p.N with hn | hn <;> rcases bit1 p.Z with hz | hz <;>
      rcases bit1 p.C with hc | hc <;> rcases bit1 p.V with hv | hv <;>
      rw [hn, hz, hc, hv] <;> decide
  rw [hcond]
  rcases bit1 (Sail.BitVec.extractLsb fl 1 1) with h0 | h1
  · rw [h0]; simp [onGpr, gprVec, AddSubImm.opnd2, Sail.BitVec.addInt]
  · rw [h1]; simp [onGpr, gprVec]

/-- `cset wd, cc` (`csinc wd, wzr, wzr, hs`, cond = `2#4`) on `snapRegs`. -/
theorem csinc32G_cc_xzr_val (pc : BitVec 64) (g : Vector (BitVec 64) 31) (sp : BitVec 64)
    (fl : BitVec 4) (rd : BitVec 5) :
    selectU true false (Conditional.Csinc.operands ⟨0#1, 31#5, 2#4, 31#5, rd⟩) (snapRegs pc g sp fl) =
    if Sail.BitVec.extractLsb fl 1 1 = 0#1 then 1#64 else 0#64 := by
  unfold selectU Conditional.selectValue holdsU
  simp only [Conditional.Csinc.operands, snapRegs, ↓reduceIte,
    show ((0#1 : BitVec 1) == 1#1) = false by decide, Bool.false_eq_true,
    AddSubShift.rd32, show (31#5 : BitVec 5).toNat = 31 by decide,
    Conditional.alter, Sail.BitVec.zeroExtend]
  have hcond : ∀ p : ProcState, Conditional.holds 2#4 p = (if p.C = 1#1 then true else false) := by
    intro p; rw [IsaWitness.Release.Export.KitL1.holds_nzcv]
    rcases bit1 p.N with hn | hn <;> rcases bit1 p.Z with hz | hz <;>
      rcases bit1 p.C with hc | hc <;> rcases bit1 p.V with hv | hv <;>
      rw [hn, hz, hc, hv] <;> decide
  rw [hcond]
  rcases bit1 (Sail.BitVec.extractLsb fl 1 1) with h0 | h1
  · simp [h0, AddSubImm.opnd2, Sail.BitVec.addInt]
  · simp [h1]

/-- `csel xd, xn, xzr, cc` (cond = `3#4`) on `snapRegs`. -/
theorem cselG_cc_xzr_val (pc : BitVec 64) (g : Vector (BitVec 64) 31) (sp : BitVec 64)
    (fl : BitVec 4) (rn rd : BitVec 5) (ln : rn.toNat < 31) :
    selectU false false (Conditional.Csel.operands ⟨1#1, 31#5, 3#4, rn, rd⟩) (snapRegs pc g sp fl) =
    if Sail.BitVec.extractLsb fl 1 1 = 0#1 then g[rn.toNat]'ln else 0#64 := by
  unfold selectU Conditional.selectValue holdsU
  simp only [Conditional.Csel.operands, snapRegs, beq_self_eq_true, ↓reduceIte, AddSubShift.rd64,
    Nat.ne_of_lt ln, Vector.getElem?_eq_getElem ln, Option.getD_some,
    show (31#5 : BitVec 5).toNat = 31 by decide,
    onGpr, gprVec, Conditional.alter, AddSubImm.opnd2]
  have hcond : ∀ p : ProcState, Conditional.holds 3#4 p = (if p.C = 0#1 then true else false) := by
    intro p; rw [IsaWitness.Release.Export.KitL1.holds_nzcv]
    rcases bit1 p.N with hn | hn <;> rcases bit1 p.Z with hz | hz <;>
      rcases bit1 p.C with hc | hc <;> rcases bit1 p.V with hv | hv <;>
      rw [hn, hz, hc, hv] <;> decide
  rw [hcond]
  rcases bit1 (Sail.BitVec.extractLsb fl 1 1) with h0 | h0 <;> simp [h0]

/-- `adcs xd, xn, xzr` via `carryVal`. -/
theorem adcsG_xn_xzr_val_c (g : Vector (BitVec 64) 31) (c : BitVec 1)
    (rn rd : BitVec 5) (ln : rn.toNat < 31) :
    let r := carryVal false (AddSubCarry.Adcs.operands ⟨1#1, 31#5, rn, rd⟩) g c
    r.1 = g[rn.toNat]'ln + (if c = 1#1 then 1#64 else 0#64) ∧
    Sail.BitVec.extractLsb r.2 1 1 = adcCarry64 (g[rn.toNat]'ln) 0#64 c := by
  unfold carryVal AddSubCarry.Adcs.operands
  simp only [beq_self_eq_true, ↓reduceIte, rd64G_eq g rn ln]
  have hzr : rd64G 31#5 g = 0#64 := by unfold rd64G; simp
  rw [hzr]
  have h := awc_adc64_c (g[rn.toNat]'ln) 0#64 c
  refine ⟨?_, h.2⟩
  simp only [AddSubImm.opnd2, Bool.false_eq_true, ↓reduceIte]; rw [h.1, BitVec.add_zero]
  rcases bit1 c with rfl | rfl <;> simp

end CertiFFI.Programs.Signer.Function.CTKernel.Scalar.SnapEval
end
