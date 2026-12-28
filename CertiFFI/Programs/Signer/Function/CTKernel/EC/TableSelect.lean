/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Walk.Values
public import CertiFFI.Programs.Signer.Function.CTKernel.EC.BlockGlue
public import CertiFFI.Programs.Signer.Function.CTKernel.Gen.CtTableSelectBlocks

/-!
# Binary→Math Functional Proof: `ct_table_select` (41 words)

Proves that the compiled AArch64 code of `ct_table_select` (`CtTableSelectBlocks.block0..block3`,
15-iteration constant-time loop `i = 1..15` calling `ct_ge_cmov` at index 21, and `ret` at index 40)
inhabits `TableSelectCalleeContract` (selecting `tbl idx.toNat` for any `idx.toNat < 16`, where
`tbl 0 = { x := 0, y := 0, inf := 1 }` and `tbl 1..15` live at `tblPtr + 72*(i-1)`).

Uses pure structural recursion on `rem = 15 - k : Nat` (zero well-founded recursion / `PSigma`).
Standard 3 axioms only.
-/

@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Function.CTKernel.EC
open IsaWitness.Release.Export.Walk.Site (el0ReadByte_seeReset)
open IsaWitness.Release.Export.KitMem (Untagged)

open OSWitness.Machine OSWitness.Contract OSWitness.Linux OSWitness.Deploy
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Translate IsaWitness.Std.UserView
open IsaWitness.Forms.Impl IsaWitness.Forms.Impl.Forms
open CertiFFI.Card.Rules.Release.Export
open CertiFFI.Card.Walk
open CertiFFI.Card.Walk.Region
open CertiFFI.Card.Walk.OpStep
open IsaWitness.Release.Export.Walk.Site (el0ReadByte_seeReset)
open CertiFFI.Math.Limbs4
open CertiFFI.Programs.Signer.Function.CTKernel.FE
open CertiFFI.Programs.Signer.Function.CTKernel.Gen.CtTableSelect
open CertiFFI.Programs.Signer.Function.CTKernel.Gen.CtTableSelectBlocks
open KitMem S3Rebuild S3RebuildCfg SvebM1b CycleKeepsUser

set_option autoImplicit false
set_option maxHeartbeats 1500000
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.modelFacts_Model_LocFrame_Restore IsaWitness.Release.Export.SveV1Closed.step_StepFacts

/-! ## Entry Precondition, Table Address, & 128-Byte Frame Layout -/

/-- Zero/infinity `GeVal` written to `acc` in block 0 (`tbl 0`). -/
def tsInfGeVal : GeVal :=
  { x := { d0 := 0#64, d1 := 0#64, d2 := 0#64, d3 := 0#64 }
    y := { d0 := 0#64, d1 := 0#64, d2 := 0#64, d3 := 0#64 }
    inf := 1#64 }

/-- Saved callee-save slots in `[sp0 - 48, sp0)` (`sp + 80 .. sp + 128`). -/
def TsFrame128Saved (s : State) (sp0 x29 x30 x22 x21 x20 x19 : BitVec 64) : Prop :=
  (∀ j < 16, el0ReadByte? s (sp0 - 48#64 + BitVec.ofNat 64 j) =
    some ((IsaWitness.Release.Export.SvebM1b.pair16 x29 x30).extractLsb' (8 * j) 8)) ∧
  (∀ j < 16, el0ReadByte? s (sp0 - 32#64 + BitVec.ofNat 64 j) =
    some ((IsaWitness.Release.Export.SvebM1b.pair16 x22 x21).extractLsb' (8 * j) 8)) ∧
  (∀ j < 16, el0ReadByte? s (sp0 - 16#64 + BitVec.ofNat 64 j) =
    some ((IsaWitness.Release.Export.SvebM1b.pair16 x20 x19).extractLsb' (8 * j) 8))

/-- Total-correctness entry precondition for `ct_table_select` (`128 + geCmovStack` stack bytes). -/
structure TableSelectPre (E : Env) (base tblPtr : BitVec 64) (tbl : Nat → GeVal)
    (geCmovStack : Nat) (geCmovPre : BitVec 64 → BitVec 64 → State → Prop)
    (outPtr : BitVec 64) (s₀ : State) : Prop where
  relocated : (b0_g_5 base s₀.regs.gpr s₀.regs.SP_EL0 none (el0ReadByte? (seeReset s₀)))[21] = tblPtr
  tblZero : tbl 0 = tsInfGeVal
  tblMem : ∀ k < 15, GeMemAt s₀ (tblPtr + BitVec.ofNat 64 (72 * k)) (tbl (k + 1))
  tblLow : (tblPtr).toNat + 15 * 72 ≤ 2 ^ 55
  tblDisjFrame : DisjointRange (tblPtr) (15 * 72) (s₀.regs.SP_EL0 - 128#64) 128
  tblDisjScratch : DisjointRange (tblPtr) (15 * 72)
    (s₀.regs.SP_EL0 - 128#64 - BitVec.ofNat 64 geCmovStack) geCmovStack
  branchLow : (Table.destination (pcAt base 25) (⟨524278, 1⟩ : Branch.BCond.Fields).imm19).toNat < 2 ^ 55
  sp128Align : ((s₀.regs.SP_EL0 - 128#64) != ArmFull.Functions.Align_bits (s₀.regs.SP_EL0 - 128#64) 16) = false
  spGe128 : 128 ≤ s₀.regs.SP_EL0.toNat
  spLow : s₀.regs.SP_EL0.toNat ≤ 2 ^ 55
  wrAcc : ∀ off ∈ ([8, 24, 40, 56, 80, 96, 112] : List Nat),
    WriteNormalOK E s₀ (s₀.regs.SP_EL0 - 128#64 + BitVec.ofNat 64 off) 16 ∧
    Mem.Store.isAligned (s₀.regs.SP_EL0 - 128#64 + BitVec.ofNat 64 off) 8 = true
  wrInf : WriteOK E s₀ (s₀.regs.SP_EL0 - 128#64 + 72#64) 8 ∧
    Mem.Store.isAligned (s₀.regs.SP_EL0 - 128#64 + 72#64) 8 = true
  frameNormal : ∀ j < 128,
    IsaWitness.Release.Export.ReadReadyView.NormalLeaf (seeReset s₀)
      (s₀.regs.SP_EL0 - 128#64 + BitVec.ofNat 64 j)
  outLow : outPtr.toNat + 72 ≤ 2 ^ 55
  outWr16 : ∀ off ∈ ([0, 16, 32, 56] : List Nat),
    WriteNormalOK E s₀ (outPtr + BitVec.ofNat 64 off) 16 ∧
    Mem.Store.isAligned (outPtr + BitVec.ofNat 64 off) 8 = true
  outWr8 : WriteOK E s₀ (outPtr + 48#64) 8 ∧
    Mem.Store.isAligned (outPtr + 48#64) 8 = true
  outDisjFrame : DisjointRange outPtr 72 (s₀.regs.SP_EL0 - 128#64) 128
  frameDisjScratch : DisjointRange (s₀.regs.SP_EL0 - 128#64) 128
    (s₀.regs.SP_EL0 - 128#64 - BitVec.ofNat 64 geCmovStack) geCmovStack
  cmovPre : ∀ s, Walks (seeReset s₀) (seeReset s) → (∃ w, E.code (gprAt s 30) w) → s.regs.SP_EL0 = s₀.regs.SP_EL0 - 128#64 →
    ∀ k < 15, geCmovPre (s₀.regs.SP_EL0 - 120#64) (tblPtr + BitVec.ofNat 64 (72 * k)) s
  retMapped : ∃ retW, E.code (gprAt s₀ 30) retW
  stackSplit : ∀ va, InRange (s₀.regs.SP_EL0 - 128#64) 128 va →
    InStackScratch s₀.regs.SP_EL0 (128 + geCmovStack) va
  scratchSplit : ∀ va, InStackScratch (s₀.regs.SP_EL0 - 128#64) geCmovStack va →
    InStackScratch s₀.regs.SP_EL0 (128 + geCmovStack) va

/-! ## Top-Level BitVec & Instruction Helpers -/

private theorem ts_pcAt_step (base : BitVec 64) (i : Nat) :
    pcAt base i + 4#64 = pcAt base (i + 1) := by
  unfold pcAt; rw [Nat.mul_add, BitVec.ofNat_add, BitVec.add_assoc]

private theorem ts_sp_sub128 (sp0 : BitVec 64) : sp0 - BitVec.ofNat 64 (128 : BitVec 12).toNat = sp0 - 128#64 := by bv_omega
private theorem ts_sp_add128 (sp0 : BitVec 64) : sp0 - 128#64 + BitVec.ofNat 64 (128 : BitVec 12).toNat = sp0 := by bv_omega
private theorem ts_sp_add8   (sp0 : BitVec 64) : sp0 - 128#64 + BitVec.ofNat 64 (8 : BitVec 12).toNat = sp0 - 120#64 := by bv_omega
private theorem ts_sp_add80  (sp0 : BitVec 64) : sp0 - 128#64 + 80#64 = sp0 - 48#64 := by bv_omega
private theorem ts_sp_add96  (sp0 : BitVec 64) : sp0 - 128#64 + 96#64 = sp0 - 32#64 := by bv_omega
private theorem ts_sp_add112 (sp0 : BitVec 64) : sp0 - 128#64 + 112#64 = sp0 - 16#64 := by bv_omega
private theorem ts_acc_0  (sp0 : BitVec 64) : sp0 - 120#64 = sp0 - 128#64 + 8#64 := by bv_omega
private theorem ts_acc_16 (sp0 : BitVec 64) : sp0 - 120#64 + 16#64 = sp0 - 128#64 + 24#64 := by bv_omega
private theorem ts_acc_32 (sp0 : BitVec 64) : sp0 - 120#64 + 32#64 = sp0 - 128#64 + 40#64 := by bv_omega
private theorem ts_acc_48 (sp0 : BitVec 64) : sp0 - 120#64 + 48#64 = sp0 - 128#64 + 56#64 := by bv_omega
private theorem ts_acc_64 (sp0 : BitVec 64) : sp0 - 120#64 + 64#64 = sp0 - 128#64 + 72#64 := by bv_omega
private theorem ts_out_32_16 (p : BitVec 64) : p + 32#64 + 16#64 = p + 48#64 := by bv_omega
private theorem ts_out_32_24 (p : BitVec 64) : p + 32#64 + 24#64 = p + 56#64 := by bv_omega
private theorem ts_out_56_8  (p : BitVec 64) : p + 56#64 + 8#64  = p + 64#64 := by bv_omega

private theorem ts_movz_1_22 (g : Vector (BitVec 64) 31) :
    IsaWitness.Release.Export.KitL1.moveWideG .MoveWideOp_Z (⟨0, 0, 1, 22⟩ : MoveWide.Fields) g = 1#64 := by
  unfold IsaWitness.Release.Export.KitL1.moveWideG MoveWide.moveResult
  have h1 : (⟨0, 0, 1, 22⟩ : MoveWide.Fields).sf = 1#1 ↔ False := by decide
  have h2 : (ArmFull.MoveWideOp.MoveWideOp_Z == ArmFull.MoveWideOp.MoveWideOp_N) = true ↔ False := by decide
  have h3 : (ArmFull.MoveWideOp.MoveWideOp_Z == ArmFull.MoveWideOp.MoveWideOp_K) = true ↔ False := by decide
  simp only [h1, h2, h3, ↓reduceIte]; decide

private theorem ts_eor_val (g : Vector (BitVec 64) 31) (rm rn rd : BitVec 5)
    (hrm : rm.toNat < 31) (hrn : rn.toNat < 31) :
    (LogicalShift.result .LogicalOp_EOR false
      (LogicalShift.Eor.operands ⟨1, 0, rm, 0, rn, rd⟩) (IsaWitness.Release.Export.KitL1.onGpr g)).1 =
      g[rn.toNat] ^^^ g[rm.toNat] := by
  change IsaWitness.Release.Export.KitL1.rd64G rn g ^^^ (IsaWitness.Release.Export.KitL1.rd64G rm g <<< (0 : Nat)) = g[rn.toNat] ^^^ g[rm.toNat]
  rw [BitVec.shiftLeft_zero]
  simp only [IsaWitness.Release.Export.KitL1.rd64G, ite_eq_right (Nat.ne_of_lt hrn), ite_eq_right (Nat.ne_of_lt hrm),
    Vector.getElem?_eq_getElem hrn, Vector.getElem?_eq_getElem hrm, Option.getD_some]

private theorem ts_sub_add (sp : BitVec 64) (d : Nat) :
    sp - BitVec.ofNat 64 (128 + d) = sp - 128#64 - BitVec.ofNat 64 d := by
  rw [BitVec.ofNat_add]; generalize BitVec.ofNat 64 d = x; bv_omega
private theorem ts_sub_add_cancel (sp : BitVec 64) (d : Nat) :
    sp - BitVec.ofNat 64 (128 + d) + BitVec.ofNat 64 d = sp - 128#64 := by
  rw [BitVec.ofNat_add]; generalize BitVec.ofNat 64 d = x; bv_omega

private theorem ts_tbl_notStack {sp0 tblPtr : BitVec 64} {d : Nat}
    (hF : DisjointRange tblPtr (15 * 72) (sp0 - 128#64) 128)
    (hS : DisjointRange tblPtr (15 * 72) (sp0 - 128#64 - BitVec.ofNat 64 d) d) :
    ∀ va, InRange tblPtr (15 * 72) va → ¬ InStackScratch sp0 (128 + d) va := by
  intro va hva ⟨j, hj, hq⟩
  by_cases hlt : j < d
  · exact hS va hva ⟨j, hlt, by rw [hq, ts_sub_add]⟩
  · have hj' : BitVec.ofNat 64 j = BitVec.ofNat 64 d + BitVec.ofNat 64 (j - d) := by
      rw [← BitVec.ofNat_add]; congr 1; omega
    exact hF va hva ⟨j - d, by omega, by rw [hq, hj', ← BitVec.add_assoc, ts_sub_add_cancel]⟩

private theorem ts_ubfm_lsr63 (g : Vector (BitVec 64) 31) :
    IsaWitness.Release.Export.KitL1.bitfieldG false true (⟨1, 1, 63, 63, 8, 2⟩ : MaskImmediate.Fields)
      ((Bitfield.masks (⟨1, 1, 63, 63, 8, 2⟩ : MaskImmediate.Fields)).get (by decide +kernel)).1
      ((Bitfield.masks (⟨1, 1, 63, 63, 8, 2⟩ : MaskImmediate.Fields)).get (by decide +kernel)).2 g =
      g[8] >>> 63 := by
  have hw : ((Bitfield.masks (⟨1, 1, 63, 63, 8, 2⟩ : MaskImmediate.Fields)).get (by decide +kernel)).1 = 0xffffffffffffffff#64 :=
    BitVec.eq_of_toNat_eq (by decide +kernel)
  have ht : ((Bitfield.masks (⟨1, 1, 63, 63, 8, 2⟩ : MaskImmediate.Fields)).get (by decide +kernel)).2 = 1#64 :=
    BitVec.eq_of_toNat_eq (by decide +kernel)
  rw [hw, ht]
  unfold IsaWitness.Release.Export.KitL1.bitfieldG Forms.Bitfield.result
  have hop : IsaWitness.Release.Export.KitL1.operandG 64 (8#5) g = g[8] := by
    unfold IsaWitness.Release.Export.KitL1.operandG LogicalImm.operand AddSubShift.rd64 IsaWitness.Release.Export.KitL1.onGpr; simp
  change BitVec.setWidth 64
    ((0#64 &&& ~~~1#64) |||
     ((0#64 &&& ~~~0xffffffffffffffff#64 ||| ArmFull.Functions.ROR (IsaWitness.Release.Export.KitL1.operandG 64 8#5 g) 63 &&& 0xffffffffffffffff#64) &&& 1#64)) =
    g[8] >>> 63
  rw [hop]
  generalize hx : g[8] = x
  have hror : (ArmFull.Functions.ROR x 63).getLsbD 0 = x.getLsbD 63 := by
    change (Sail.BitVec.castWidth (m := 64) (x >>> 63 ||| x <<< 1)).getLsbD 0 = x.getLsbD 63
    unfold Sail.BitVec.castWidth; simp
  apply BitVec.eq_of_getLsbD_eq; intro i _
  cases i with
  | zero =>
    simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_zero,
      Bool.false_and, Bool.false_or, BitVec.getLsbD_ushiftRight, Nat.add_zero]
    rw [hror]; simp
  | succ k =>
    have h1k : (1#64 : BitVec 64).getLsbD (k + 1) = false := by
      simp only [BitVec.getLsbD, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by decide : 1 < 2 ^ 64),
        Nat.testBit_succ, show (1 : Nat) / 2 = 0 from rfl, Nat.zero_testBit]
    have hge : (x >>> 63).getLsbD (k + 1) = false := by
      rw [BitVec.getLsbD_ushiftRight]
      simp only [BitVec.getLsbD]
      exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le x.isLt (Nat.pow_le_pow_right (by omega) (by omega)))
    simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_zero,
      Bool.false_and, Bool.false_or, h1k, Bool.and_false, hge]

private theorem ts_flag_eq (i idx : BitVec 64) (hi1 : 1 ≤ i.toNat) (hi16 : i.toNat < 16) (hidx : idx.toNat < 16) :
    (((i ^^^ idx) - 1#64) &&& ~~~idx) >>> 63 = (if i == idx then 1#64 else 0#64) := by
  by_cases h : i = idx
  · subst h
    have hx : i ^^^ i = 0#64 := BitVec.xor_self
    have hsub : (0#64 : BitVec 64) - 1#64 = BitVec.allOnes 64 := rfl
    rw [hx, hsub, BitVec.allOnes_and, beq_self_eq_true]; simp only [↓reduceIte]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ushiftRight, BitVec.toNat_not, BitVec.toNat_ofNat]
    have : 2 ^ 64 = 2 * 2 ^ 63 := by decide
    omega
  · have hne : (i == idx) = false := beq_false_of_ne h
    rw [hne]; simp only [Bool.false_eq_true, ↓reduceIte]
    have hxpos : 0 < (i ^^^ idx).toNat := by
      cases h0 : (i ^^^ idx).toNat with
      | zero => exact absurd (BitVec.xor_eq_zero_iff.mp (BitVec.eq_of_toNat_eq h0)) h
      | succ _ => omega
    have hxlt : (i ^^^ idx).toNat < 16 := by
      rw [BitVec.toNat_xor]; exact Nat.xor_lt_two_pow (n := 4) (by omega) (by omega)
    have hsublt : ((i ^^^ idx) - 1#64).toNat < 16 := by
      rw [BitVec.toNat_sub]; simp only [BitVec.toNat_ofNat]; omega
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ushiftRight, BitVec.toNat_and, BitVec.toNat_ofNat]
    have hle : ((i ^^^ idx) - 1#64).toNat &&& (~~~idx).toNat ≤ ((i ^^^ idx) - 1#64).toNat := Nat.and_le_left
    have : 16 < 2 ^ 63 := by decide
    omega

private theorem ts_b2_cond (k : Nat) (hk : k < 15) (pc sp : BitVec 64) (g : Vector (BitVec 64) 31)
    (hg22 : g[22] = BitVec.ofNat 64 (k + 2)) :
    condHolds (⟨524278, 1⟩ : Branch.BCond.Fields).cond
      (IsaWitness.Release.Export.KitL1.addSubImmU true (⟨1, 31, 22, 16, 0⟩ : AddSubImm.Fields) (snapRegs pc g sp 0#4)).2 =
      decide (k + 1 < 15) := by
  have hfl : (IsaWitness.Release.Export.KitL1.addSubImmU true (⟨1, 31, 22, 16, 0⟩ : AddSubImm.Fields) (snapRegs pc g sp 0#4)).2 =
      (ArmFull.Functions.AddWithCarry (BitVec.ofNat 64 (k + 2)) (AddSubImm.opnd2 true 16#64) (AddSubImm.cin true)).2 := by
    change (ArmFull.Functions.AddWithCarry (IsaWitness.Release.Export.KitL1.op64U 22#5 (snapRegs pc g sp 0#4))
      (AddSubImm.opnd2 true (AddSubImm.immOf 16#12 0#1)) (AddSubImm.cin true)).2 = _
    have hop : IsaWitness.Release.Export.KitL1.op64U 22#5 (snapRegs pc g sp 0#4) = BitVec.ofNat 64 (k + 2) := by
      simp only [IsaWitness.Release.Export.KitL1.op64U, snapRegs, show (22#5).toNat < 31 by decide, ↓reduceDIte]
      exact hg22
    rw [hop]; congr 2
  rw [hfl]
  have h15 : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨
      k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 := by omega
  rcases h15 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private theorem geMemAt_of_memAgree_all {s t : State} {ptr : BitVec 64} {v : GeVal}
    {P : BitVec 64 → Prop} (hg : GeMemAt s ptr v) (hag : MemAgreeOn P s t)
    (hin : ∀ va, InRange ptr 72 va → P va) : GeMemAt t ptr v :=
  ⟨feMemAt_of_memAgree_all hg.1 hag (fun _ h => hin _ (inRange_sub (off := 0) (len := 32) (total := 72) (by omega) (by simpa using h))),
   feMemAt_of_memAgree_all hg.2.1 hag (fun _ h => hin _ (inRange_sub (off := 32) (len := 32) (total := 72) (by omega) h)),
   word64At_of_memAgree_all hg.2.2 hag (fun _ h => hin _ (inRange_sub (off := 64) (len := 8) (total := 72) (by omega) h))⟩

private theorem call_ge_cmov {E : Env} (good : E.Safe) (det : CodeDet E.code)
    {callPC pc : BitVec 64} {stk : Nat} {pre : BitVec 64 → BitVec 64 → State → Prop}
    (site : BlSite E callPC pc) (hCallee : GeCmovCalleeContract E pc stk pre)
    (s₀ s_entry : State) (rPtr aPtr flag : BitVec 64) (r a : GeVal) (P : BitVec 64 → Prop)
    (hW : Walks (seeReset s₀) (seeReset s_entry))
    (hRLow : rPtr.toNat + 72 ≤ 2 ^ 55) (hALow : aPtr.toNat + 72 ≤ 2 ^ 55)
    (hP_r : ∀ va, P va → ¬ InRange rPtr 72 va)
    (hP_scr : ∀ va, P va → ¬ InStackScratch s_entry.regs.SP_EL0 stk va)
    (hPre : ∀ s_pre, Walks (seeReset s₀) (seeReset s_pre) → (∃ w, E.code (gprAt s_pre 30) w) →
      s_pre.regs.SP_EL0 = s_entry.regs.SP_EL0 → pre rPtr aPtr s_pre)
    (h0 : gprAt s_entry 0 = rPtr) (h1 : gprAt s_entry 1 = aPtr) (h2 : gprAt s_entry 2 = flag)
    (hR : GeMemAt s_entry rPtr r) (hA : GeMemAt s_entry aPtr a) :
    Contract E callPC (callPC + 4#64) (fun s => s = s_entry)
      (fun t =>
        Walks (seeReset s₀) (seeReset t) ∧
        GeMemAt t rPtr (geCmovVal r a flag) ∧
        t.regs.SP_EL0 = s_entry.regs.SP_EL0 ∧
        (∀ i, 19 ≤ i → i ≤ 29 → gprAt t i = gprAt s_entry i) ∧
        MemAgreeOn (fun q => Untagged q ∧ P q) s_entry t) := by
  intro s hAt hsEq; subst s
  have cCall := stepBlCall good det site
    (s₀ := s₀) (g := s_entry.regs.gpr) (sp := s_entry.regs.SP_EL0)
    (fl := none) (V := el0ReadByte? (seeReset s_entry))
    (Q := fun s_pre t =>
      GeMemAt t rPtr (geCmovVal r a flag) ∧ CalleeSavedEq s_pre t ∧ MemAgreeOn (fun q => Untagged q ∧ P q) s_pre t)
    (fun s_pre hSt_pre => by
      have hsp_pre : s_pre.regs.SP_EL0 = s_entry.regs.SP_EL0 := hSt_pre.2.2.1
      have hagree : MemAgreeOn (fun q => Untagged q) s_entry s_pre := by
        intro q hu; rw [el0ReadByte_of_atState hSt_pre hu, el0ReadByte_seeReset]
      have hR' := geMemAt_of_memAgree_all hR hagree (fun va h => untagged_of_inRange hRLow h)
      have hA' := geMemAt_of_memAgree_all hA hagree (fun va h => untagged_of_inRange hALow h)
      have hc := hCallee s_pre (callPC + 4#64) rPtr aPtr flag r a (fun q => Untagged q ∧ P q) (fun _ h => h.1) (fun va h => hP_r va h.2) (fun va h => by rw [hsp_pre]; exact hP_scr va h.2)
      refine Contract.conseq (fun s' hs' => ?_) hc (fun _ hq => hq)
      subst s'
      refine ⟨rfl, hPre s_pre hSt_pre.1 (by rw [gprAt_of_atState hSt_pre (by decide), Vector.getElem_set_self]; exact site.resume) hsp_pre, ?_, ?_, ?_, ?_, hR', hA'⟩
      · rw [gprAt_of_atState hSt_pre (by decide), getElem_set_ne _ (by decide) (by decide) (by decide),
            ← gprAt_eq_getElem (by decide)]; exact h0
      · rw [gprAt_of_atState hSt_pre (by decide), getElem_set_ne _ (by decide) (by decide) (by decide),
            ← gprAt_eq_getElem (by decide)]; exact h1
      · rw [gprAt_of_atState hSt_pre (by decide), getElem_set_ne _ (by decide) (by decide) (by decide),
            ← gprAt_eq_getElem (by decide)]; exact h2
      · rw [gprAt_of_atState hSt_pre (by decide)]; simp)
  obtain ⟨nc, t, rc, hAt', s_pre, hSt_pre, ⟨hRes, hCS, hMem⟩, hWt⟩ := cCall s_entry hAt (atState_of_walk hW)
  refine ⟨nc, t, rc, hAt', hWt, hRes, hCS.2.trans hSt_pre.2.2.1, ?_, ?_⟩
  · intro i hlo hhi; have hi : i < 31 := by omega
    have hcs := hCS.1 i hlo (by omega)
    rw [gprAt_of_atState hSt_pre hi, getElem_set_ne _ (by decide) hi (by omega), ← gprAt_eq_getElem hi] at hcs
    exact hcs
  · intro q ⟨hu, hq⟩; rw [hMem q ⟨hu, hq⟩, el0ReadByte_of_atState hSt_pre hu, el0ReadByte_seeReset]

/-! ## Compact Loop Invariant `TsState` -/

private structure TsState (s₀ : State) (tblPtr outPtr idx : BitVec 64) (tbl : Nat → GeVal) (k : Nat) (s : State) : Prop where
  walk  : Walks (seeReset s₀) (seeReset s)
  sp    : s.regs.SP_EL0 = s₀.regs.SP_EL0 - 128#64
  x19   : gprAt s 19 = outPtr
  x20   : gprAt s 20 = idx
  x21   : gprAt s 21 = tblPtr + BitVec.ofNat 64 (72 * k)
  x22   : gprAt s 22 = BitVec.ofNat 64 (k + 1)
  acc   : GeMemAt s (s₀.regs.SP_EL0 - 120#64) (if idx.toNat ≤ k then tbl idx.toNat else tbl 0)
  tblM  : ∀ m < 15, GeMemAt s (tblPtr + BitVec.ofNat 64 (72 * m)) (tbl (m + 1))
  frame : TsFrame128Saved s s₀.regs.SP_EL0 (gprAt s₀ 29) (gprAt s₀ 30) (gprAt s₀ 22) (gprAt s₀ 21) (gprAt s₀ 20) (gprAt s₀ 19)
  cs    : ∀ i, 23 ≤ i → i ≤ 28 → gprAt s i = gprAt s₀ i

private theorem ts_save_untagged {sp0 : BitVec 64} (hGe : 128 ≤ sp0.toNat) (hLow : sp0.toNat ≤ 2 ^ 55)
    {va : BitVec 64} (h : InRange (sp0 - 48#64) 48 va) : Untagged va := by
  have hlow48 : (sp0 - 48#64).toNat + 48 ≤ 2 ^ 55 := by rw [sp_sub_toNat (by omega)]; omega
  exact untagged_of_inRange hlow48 h

private theorem tsFrame_of_memAgree {s₀ s t : State} {P : BitVec 64 → Prop}
    (hFr : TsFrame128Saved s s₀.regs.SP_EL0 (gprAt s₀ 29) (gprAt s₀ 30) (gprAt s₀ 22) (gprAt s₀ 21) (gprAt s₀ 20) (gprAt s₀ 19))
    (hAg : MemAgreeOn P s t)
    (hIn : ∀ va, InRange (s₀.regs.SP_EL0 - 48#64) 48 va → P va) :
    TsFrame128Saved t s₀.regs.SP_EL0 (gprAt s₀ 29) (gprAt s₀ 30) (gprAt s₀ 22) (gprAt s₀ 21) (gprAt s₀ 20) (gprAt s₀ 19) := by
  have h1 : ∀ off, off + 16 ≤ 48 → ∀ j < 16, P (s₀.regs.SP_EL0 - 48#64 + BitVec.ofNat 64 off + BitVec.ofNat 64 j) := by
    intro off ho j hj; exact hIn _ ⟨off + j, by omega, by rw [BitVec.add_assoc, BitVec.ofNat_add]⟩
  refine ⟨fun j hj => ?_, fun j hj => ?_, fun j hj => ?_⟩
  · rw [hAg _ (hIn _ ⟨j, by omega, rfl⟩)]; exact hFr.1 j hj
  · rw [hAg _ (by rw [show s₀.regs.SP_EL0 - 32#64 = s₀.regs.SP_EL0 - 48#64 + 16#64 by bv_omega]; exact h1 16 (by omega) j hj)]; exact hFr.2.1 j hj
  · rw [hAg _ (by rw [show s₀.regs.SP_EL0 - 16#64 = s₀.regs.SP_EL0 - 48#64 + 32#64 by bv_omega]; exact h1 32 (by omega) j hj)]; exact hFr.2.2 j hj

/-! ## Block 0 Summary (`[0 .. 15)`): 128-Byte Prologue & `acc := tbl 0` -/

private theorem ts_b0_off1  : LoadStore.StpOffset.offset (⟨1, 12, 21, 31, 22⟩) = 96#64  := by decide
private theorem ts_b0_off5  : LoadStore.StpOffset.offset (⟨1, 14, 19, 31, 20⟩) = 112#64 := by decide
private theorem ts_b0_off8  : LoadStore.StpOffset.offset (⟨1, 10, 30, 31, 29⟩) = 80#64  := by decide
private theorem ts_b0_off10 : LoadStore.StpOffset.offset (⟨1, 7, 31, 31, 31⟩)  = 56#64  := by decide
private theorem ts_b0_off11 : LoadStore.StpOffset.offset (⟨1, 5, 31, 31, 31⟩)  = 40#64  := by decide
private theorem ts_b0_off12 : LoadStore.StpOffset.offset (⟨1, 3, 31, 31, 31⟩)  = 24#64  := by decide
private theorem ts_b0_off13 : LoadStore.StpOffset.offset (⟨1, 1, 31, 31, 31⟩)  = 8#64   := by decide
private theorem ts_b0_off14 : LoadStore.StrImmU.offset   (⟨1, 9, 31, 22⟩)      = 72#64  := by decide
private theorem ts_b0_db14  : IsaWitness.Forms.Impl.LdstKit.dbytes (LoadStore.StrImmU.dsz (⟨1, 9, 31, 22⟩)) = 8 := by decide

private theorem storeData_64_xzr (g : Vector (BitVec 64) 31) :
    IsaWitness.Forms.Impl.LdstKit.storeData 64 31#5 (IsaWitness.Release.Export.KitL1.onGpr g) = 0#64 := by
  unfold IsaWitness.Forms.Impl.LdstKit.storeData IsaWitness.Release.Export.KitL1.onGpr Sail.BitVec.castWidth; simp

private theorem strU64_byte (f : LoadStore.StrImmU.Fields) (hdsz : LoadStore.StrImmU.dsz f = 64)
    (rt : BitVec 5) (g : Vector (BitVec 64) 31) (hr : rt.toNat < 31) (j : Nat) :
    (Sail.BitVec.castWidth (m := IsaWitness.Forms.Impl.LdstKit.dbytes (LoadStore.StrImmU.dsz f) * 8)
      (IsaWitness.Forms.Impl.LdstKit.storeData (LoadStore.StrImmU.dsz f) rt (IsaWitness.Release.Export.KitL1.onGpr g))).extractLsb' (8 * j) 8 =
    g[rt.toNat].extractLsb' (8 * j) 8 := by
  have h1 : ∀ (d : Nat) (hd : d = 64),
      (Sail.BitVec.castWidth (m := IsaWitness.Forms.Impl.LdstKit.dbytes d * 8)
        (IsaWitness.Forms.Impl.LdstKit.storeData d rt (IsaWitness.Release.Export.KitL1.onGpr g))).extractLsb' (8 * j) 8 =
      g[rt.toNat].extractLsb' (8 * j) 8 := by
    intro d hd; subst hd; rw [storeData_64_onGpr g rt hr]; rfl
  exact h1 _ hdsz

private theorem ts_b0_mem (base sp0 : BitVec 64) (g0 : Vector (BitVec 64) 31)
    (fl : Option (BitVec 4)) (V0 : Bytes)
    (hGe : 128 ≤ sp0.toNat) (hLow : sp0.toNat ≤ 2 ^ 55) :
    (∀ q, ¬ InRange (sp0 - 128#64) 128 q → b0_V_15 base g0 sp0 fl V0 q = V0 q) ∧
    (∀ off ∈ ([8, 24, 40, 56] : List Nat), ∀ j < 16,
      b0_V_15 base g0 sp0 fl V0 (sp0 - 128#64 + BitVec.ofNat 64 off + BitVec.ofNat 64 j) =
        some ((IsaWitness.Release.Export.SvebM1b.pair16 0#64 0#64).extractLsb' (8 * j) 8)) ∧
    (∀ j < 8, b0_V_15 base g0 sp0 fl V0 (sp0 - 128#64 + 72#64 + BitVec.ofNat 64 j) =
      some ((1#64).extractLsb' (8 * j) 8)) ∧
    (∀ j < 16, b0_V_15 base g0 sp0 fl V0 (sp0 - 48#64 + BitVec.ofNat 64 j) =
      some ((IsaWitness.Release.Export.SvebM1b.pair16 g0[29] g0[30]).extractLsb' (8 * j) 8)) ∧
    (∀ j < 16, b0_V_15 base g0 sp0 fl V0 (sp0 - 32#64 + BitVec.ofNat 64 j) =
      some ((IsaWitness.Release.Export.SvebM1b.pair16 g0[22] g0[21]).extractLsb' (8 * j) 8)) ∧
    (∀ j < 16, b0_V_15 base g0 sp0 fl V0 (sp0 - 16#64 + BitVec.ofNat 64 j) =
      some ((IsaWitness.Release.Export.SvebM1b.pair16 g0[20] g0[19]).extractLsb' (8 * j) 8)) := by
  have hsp1 : b0_sp_1 base g0 sp0 fl V0 = sp0 - 128#64 := by
    unfold b0_sp_1; rw [subImm_sp_val (pcAt base 0) sp0 g0 31 128, ts_sp_sub128]
  have h3_22 : (b0_g_3 base g0 sp0 fl V0)[22] = 1#64 := by
    unfold b0_g_3; rw [getElem_setIfInBounds_eq _ (by decide), ts_movz_1_22]
  have h5_ne : ∀ {i : Nat} (hi : i < 31), i ≠ 21 → i ≠ 22 → (b0_g_5 base g0 sp0 fl V0)[i] = g0[i] := by
    intro i hi h21 h22; unfold b0_g_5; rw [getElem_setIfInBounds_ne _ hi (by omega)]
    unfold b0_g_4; rw [getElem_setIfInBounds_ne _ hi (by change 21 ≠ i; omega)]
    unfold b0_g_3; rw [getElem_setIfInBounds_ne _ hi (by omega)]
  have h8_ne : ∀ {i : Nat} (hi : i < 31), i ≠ 19 → i ≠ 20 → i ≠ 21 → i ≠ 22 → (b0_g_8 base g0 sp0 fl V0)[i] = g0[i] := by
    intro i hi h19 h20 h21 h22
    unfold b0_g_8; rw [getElem_setIfInBounds_ne _ hi (by change 19 ≠ i; omega)]
    unfold b0_g_7; rw [getElem_setIfInBounds_ne _ hi (by change 20 ≠ i; omega)]
    exact h5_ne hi h21 h22
  have h10_22 : (b0_g_10 base g0 sp0 fl V0)[22] = 1#64 := by
    unfold b0_g_10; rw [getElem_setIfInBounds_ne _ (by decide) (by decide)]
    unfold b0_g_8; rw [getElem_setIfInBounds_ne _ (by decide) (by decide)]
    unfold b0_g_7; rw [getElem_setIfInBounds_ne _ (by decide) (by decide)]
    unfold b0_g_5; rw [getElem_setIfInBounds_ne _ (by decide) (by decide)]
    unfold b0_g_4; rw [getElem_setIfInBounds_ne _ (by decide) (by decide), h3_22]
  generalize hg5 : b0_g_5 base g0 sp0 fl V0 = g5
  generalize hg8 : b0_g_8 base g0 sp0 fl V0 = g8
  generalize hg10 : b0_g_10 base g0 sp0 fl V0 = g10
  rw [hg5] at h5_ne; rw [hg8] at h8_ne; rw [hg10] at h10_22
  have hV15 : ∀ q, b0_V_15 base g0 sp0 fl V0 q =
      patch (patch (patch (patch (patch (patch (patch (patch V0
        (sp0 - 128#64 + 96#64)  16 (fun j => (IsaWitness.Release.Export.SvebM1b.pair16 g0[22] g0[21]).extractLsb' (8 * j) 8))
        (sp0 - 128#64 + 112#64) 16 (fun j => (IsaWitness.Release.Export.SvebM1b.pair16 g0[20] g0[19]).extractLsb' (8 * j) 8))
        (sp0 - 128#64 + 80#64)  16 (fun j => (IsaWitness.Release.Export.SvebM1b.pair16 g0[29] g0[30]).extractLsb' (8 * j) 8))
        (sp0 - 128#64 + 56#64)  16 (fun j => (IsaWitness.Release.Export.SvebM1b.pair16 0#64 0#64).extractLsb' (8 * j) 8))
        (sp0 - 128#64 + 40#64)  16 (fun j => (IsaWitness.Release.Export.SvebM1b.pair16 0#64 0#64).extractLsb' (8 * j) 8))
        (sp0 - 128#64 + 24#64)  16 (fun j => (IsaWitness.Release.Export.SvebM1b.pair16 0#64 0#64).extractLsb' (8 * j) 8))
        (sp0 - 128#64 + 8#64)   16 (fun j => (IsaWitness.Release.Export.SvebM1b.pair16 0#64 0#64).extractLsb' (8 * j) 8))
        (sp0 - 128#64 + 72#64)   8 (fun j => (1#64).extractLsb' (8 * j) 8) q := by
    intro q
    unfold b0_V_15 b0_V_14 b0_V_13 b0_V_12 b0_V_11 b0_V_9 b0_V_6 b0_V_2
    have hstr14 : ∀ j, (Sail.BitVec.castWidth (m := IsaWitness.Forms.Impl.LdstKit.dbytes (LoadStore.StrImmU.dsz (⟨1, 9, 31, 22⟩)) * 8)
        (IsaWitness.Forms.Impl.LdstKit.storeData (LoadStore.StrImmU.dsz (⟨1, 9, 31, 22⟩)) 22#5 (IsaWitness.Release.Export.KitL1.onGpr g10))).extractLsb' (8 * j) 8 =
        (1#64).extractLsb' (8 * j) 8 := by
      intro j; rw [strU64_byte ⟨1, 9, 31, 22⟩ (by decide) 22#5 g10 (by decide) j]
      have e22 : g10[(22#5).toNat] = 1#64 := h10_22; rw [e22]
    simp only [hg10, hg8, hg5, hsp1, baseOf_sp, ts_b0_off1, ts_b0_off5, ts_b0_off8, ts_b0_off10,
               ts_b0_off11, ts_b0_off12, ts_b0_off13, ts_b0_off14, ts_b0_db14, hstr14,
               fun g => storeData_64_onGpr g 22#5 (by decide), fun g => storeData_64_onGpr g 21#5 (by decide),
               fun g => storeData_64_onGpr g 20#5 (by decide), fun g => storeData_64_onGpr g 19#5 (by decide),
               fun g => storeData_64_onGpr g 29#5 (by decide), fun g => storeData_64_onGpr g 30#5 (by decide),
               storeData_64_xzr, stpLE_eq_pair16]
    have e20 : g5[(20#5).toNat] = g0[20] := h5_ne (by decide) (by decide) (by decide)
    have e19 : g5[(19#5).toNat] = g0[19] := h5_ne (by decide) (by decide) (by decide)
    have e29 : g8[(29#5).toNat] = g0[29] := h8_ne (by decide) (by decide) (by decide) (by decide) (by decide)
    have e30 : g8[(30#5).toNat] = g0[30] := h8_ne (by decide) (by decide) (by decide) (by decide) (by decide)
    simp only [e20, e19, e29, e30]; rfl
  have hFrLow : (sp0 - 128#64).toNat + 128 ≤ 2 ^ 55 := by rw [sp_sub_toNat hGe]; omega
  have hD : ∀ {o1 l1 o2 l2 : Nat}, o1 + l1 ≤ 128 → o2 + l2 ≤ 128 → (o1 + l1 ≤ o2 ∨ o2 + l2 ≤ o1) →
      DisjointRange (sp0 - 128#64 + BitVec.ofNat 64 o1) l1 (sp0 - 128#64 + BitVec.ofNat 64 o2) l2 :=
    fun h1 h2 hsep => range_sub_disj hFrLow h1 h2 hsep
  have hsub : ∀ {o l : Nat}, o + l ≤ 128 → ∀ q, InRange (sp0 - 128#64 + BitVec.ofNat 64 o) l q → InRange (sp0 - 128#64) 128 q :=
    fun ho _ h => inRange_sub ho h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro q hq; rw [hV15 q]
    rw [patch_outside (fun h => hq (hsub (o := 72) (l := 8) (by omega) q h)),
        patch_outside (fun h => hq (hsub (o := 8) (l := 16) (by omega) q h)),
        patch_outside (fun h => hq (hsub (o := 24) (l := 16) (by omega) q h)),
        patch_outside (fun h => hq (hsub (o := 40) (l := 16) (by omega) q h)),
        patch_outside (fun h => hq (hsub (o := 56) (l := 16) (by omega) q h)),
        patch_outside (fun h => hq (hsub (o := 80) (l := 16) (by omega) q h)),
        patch_outside (fun h => hq (hsub (o := 112) (l := 16) (by omega) q h)),
        patch_outside (fun h => hq (hsub (o := 96) (l := 16) (by omega) q h))]
  · intro off hoff j hj
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hoff
    rcases hoff with rfl | rfl | rfl | rfl
    · rw [hV15]
      have hin : InRange (sp0 - 128#64 + BitVec.ofNat 64 8) 16 (sp0 - 128#64 + 8#64 + BitVec.ofNat 64 j) := ⟨j, hj, rfl⟩
      rw [patch_outside (fun h => hD (o1 := 72) (l1 := 8) (o2 := 8) (l2 := 16) (by omega) (by omega) (by omega) _ h hin),
          patch_inside hj (by decide)]
    · rw [hV15]
      have hin : InRange (sp0 - 128#64 + BitVec.ofNat 64 24) 16 (sp0 - 128#64 + 24#64 + BitVec.ofNat 64 j) := ⟨j, hj, rfl⟩
      rw [patch_outside (fun h => hD (o1 := 72) (l1 := 8) (o2 := 24) (l2 := 16) (by omega) (by omega) (by omega) _ h hin),
          patch_outside (fun h => hD (o1 := 8) (l1 := 16) (o2 := 24) (l2 := 16) (by omega) (by omega) (by omega) _ h hin),
          patch_inside hj (by decide)]
    · rw [hV15]
      have hin : InRange (sp0 - 128#64 + BitVec.ofNat 64 40) 16 (sp0 - 128#64 + 40#64 + BitVec.ofNat 64 j) := ⟨j, hj, rfl⟩
      rw [patch_outside (fun h => hD (o1 := 72) (l1 := 8) (o2 := 40) (l2 := 16) (by omega) (by omega) (by omega) _ h hin),
          patch_outside (fun h => hD (o1 := 8) (l1 := 16) (o2 := 40) (l2 := 16) (by omega) (by omega) (by omega) _ h hin),
          patch_outside (fun h => hD (o1 := 24) (l1 := 16) (o2 := 40) (l2 := 16) (by omega) (by omega) (by omega) _ h hin),
          patch_inside hj (by decide)]
    · rw [hV15]
      have hin : InRange (sp0 - 128#64 + BitVec.ofNat 64 56) 16 (sp0 - 128#64 + 56#64 + BitVec.ofNat 64 j) := ⟨j, hj, rfl⟩
      rw [patch_outside (fun h => hD (o1 := 72) (l1 := 8) (o2 := 56) (l2 := 16) (by omega) (by omega) (by omega) _ h hin),
          patch_outside (fun h => hD (o1 := 8) (l1 := 16) (o2 := 56) (l2 := 16) (by omega) (by omega) (by omega) _ h hin),
          patch_outside (fun h => hD (o1 := 24) (l1 := 16) (o2 := 56) (l2 := 16) (by omega) (by omega) (by omega) _ h hin),
          patch_outside (fun h => hD (o1 := 40) (l1 := 16) (o2 := 56) (l2 := 16) (by omega) (by omega) (by omega) _ h hin),
          patch_inside hj (by decide)]
  · intro j hj; rw [hV15, patch_inside hj (by decide)]
  · intro j hj; rw [← ts_sp_add80, hV15]
    have hin : InRange (sp0 - 128#64 + BitVec.ofNat 64 80) 16 (sp0 - 128#64 + 80#64 + BitVec.ofNat 64 j) := ⟨j, hj, rfl⟩
    rw [patch_outside (fun h => hD (o1 := 72) (l1 := 8) (o2 := 80) (l2 := 16) (by omega) (by omega) (by omega) _ h hin),
        patch_outside (fun h => hD (o1 := 8) (l1 := 16) (o2 := 80) (l2 := 16) (by omega) (by omega) (by omega) _ h hin),
        patch_outside (fun h => hD (o1 := 24) (l1 := 16) (o2 := 80) (l2 := 16) (by omega) (by omega) (by omega) _ h hin),
        patch_outside (fun h => hD (o1 := 40) (l1 := 16) (o2 := 80) (l2 := 16) (by omega) (by omega) (by omega) _ h hin),
        patch_outside (fun h => hD (o1 := 56) (l1 := 16) (o2 := 80) (l2 := 16) (by omega) (by omega) (by omega) _ h hin),
        patch_inside hj (by decide)]
  · intro j hj; rw [← ts_sp_add96, hV15]
    have hin : InRange (sp0 - 128#64 + BitVec.ofNat 64 96) 16 (sp0 - 128#64 + 96#64 + BitVec.ofNat 64 j) := ⟨j, hj, rfl⟩
    rw [patch_outside (fun h => hD (o1 := 72) (l1 := 8) (o2 := 96) (l2 := 16) (by omega) (by omega) (by omega) _ h hin),
        patch_outside (fun h => hD (o1 := 8) (l1 := 16) (o2 := 96) (l2 := 16) (by omega) (by omega) (by omega) _ h hin),
        patch_outside (fun h => hD (o1 := 24) (l1 := 16) (o2 := 96) (l2 := 16) (by omega) (by omega) (by omega) _ h hin),
        patch_outside (fun h => hD (o1 := 40) (l1 := 16) (o2 := 96) (l2 := 16) (by omega) (by omega) (by omega) _ h hin),
        patch_outside (fun h => hD (o1 := 56) (l1 := 16) (o2 := 96) (l2 := 16) (by omega) (by omega) (by omega) _ h hin),
        patch_outside (fun h => hD (o1 := 80) (l1 := 16) (o2 := 96) (l2 := 16) (by omega) (by omega) (by omega) _ h hin),
        patch_outside (fun h => hD (o1 := 112) (l1 := 16) (o2 := 96) (l2 := 16) (by omega) (by omega) (by omega) _ h hin),
        patch_inside hj (by decide)]
  · intro j hj; rw [← ts_sp_add112, hV15]
    have hin : InRange (sp0 - 128#64 + BitVec.ofNat 64 112) 16 (sp0 - 128#64 + 112#64 + BitVec.ofNat 64 j) := ⟨j, hj, rfl⟩
    rw [patch_outside (fun h => hD (o1 := 72) (l1 := 8) (o2 := 112) (l2 := 16) (by omega) (by omega) (by omega) _ h hin),
        patch_outside (fun h => hD (o1 := 8) (l1 := 16) (o2 := 112) (l2 := 16) (by omega) (by omega) (by omega) _ h hin),
        patch_outside (fun h => hD (o1 := 24) (l1 := 16) (o2 := 112) (l2 := 16) (by omega) (by omega) (by omega) _ h hin),
        patch_outside (fun h => hD (o1 := 40) (l1 := 16) (o2 := 112) (l2 := 16) (by omega) (by omega) (by omega) _ h hin),
        patch_outside (fun h => hD (o1 := 56) (l1 := 16) (o2 := 112) (l2 := 16) (by omega) (by omega) (by omega) _ h hin),
        patch_outside (fun h => hD (o1 := 80) (l1 := 16) (o2 := 112) (l2 := 16) (by omega) (by omega) (by omega) _ h hin),
        patch_inside hj (by decide)]

private theorem ts_b0_summary {E : Env} (good : E.Safe) (det : CodeDet E.code)
    {base tblPtr outPtr idx : BitVec 64} {tbl : Nat → GeVal}
    {geCmovStack : Nat} {geCmovPre : BitVec 64 → BitVec 64 → State → Prop}
    (hCode : CodeAt E base) (s₀ : State)
    (hPre : TableSelectPre E base tblPtr tbl geCmovStack geCmovPre outPtr s₀)
    (hg0 : gprAt s₀ 0 = outPtr) (hg1 : gprAt s₀ 1 = idx) :
    Contract E (pcAt base 0) (pcAt base 15) (fun s => s = s₀)
      (fun t => TsState s₀ tblPtr outPtr idx tbl 0 t ∧
        MemAgreeOn (fun q => Untagged q ∧ ¬ InRange (s₀.regs.SP_EL0 - 128#64) 128 q) s₀ t) := by
  intro s hAt heq; subst s
  let g0 := s₀.regs.gpr; let sp0 := s₀.regs.SP_EL0; let V0 := el0ReadByte? (seeReset s₀)
  have hSt0 : atState s₀ g0 sp0 none V0 s₀ := atState_of_walk (Walks.refl _)
  have hg0' : g0[0] = outPtr := by rw [← gprAt_eq_getElem (by decide)]; exact hg0
  have hg1' : g0[1] = idx := by rw [← gprAt_eq_getElem (by decide)]; exact hg1
  have hsp1_eq : b0_sp_1 base g0 sp0 none V0 = sp0 - 128#64 := by
    unfold b0_sp_1; rw [subImm_sp_val (pcAt base 0) sp0 g0 31 128, ts_sp_sub128]
  have hsp_al : stackOK (b0_sp_1 base g0 sp0 none V0) 31#5 := fun _ => by rw [hsp1_eq]; exact hPre.sp128Align
  have hOk0 : Block0Ok E s₀ base g0 sp0 none V0 := by
    refine ⟨?_, ?_, hsp_al, ?_, ?_, hsp_al, ?_, ?_, hsp_al, ?_, ?_, hsp_al,
            ?_, ?_, hsp_al, ?_, ?_, hsp_al, ?_, ?_, hsp_al, ?_, ?_, hsp_al⟩
    · rw [baseOf_sp, hsp1_eq, ts_b0_off1]; exact (hPre.wrAcc 96 (by decide)).1
    · rw [baseOf_sp, hsp1_eq, ts_b0_off1]; exact (hPre.wrAcc 96 (by decide)).2
    · rw [baseOf_sp, hsp1_eq, ts_b0_off5]; exact (hPre.wrAcc 112 (by decide)).1
    · rw [baseOf_sp, hsp1_eq, ts_b0_off5]; exact (hPre.wrAcc 112 (by decide)).2
    · rw [baseOf_sp, hsp1_eq, ts_b0_off8]; exact (hPre.wrAcc 80 (by decide)).1
    · rw [baseOf_sp, hsp1_eq, ts_b0_off8]; exact (hPre.wrAcc 80 (by decide)).2
    · rw [baseOf_sp, hsp1_eq, ts_b0_off10]; exact (hPre.wrAcc 56 (by decide)).1
    · rw [baseOf_sp, hsp1_eq, ts_b0_off10]; exact (hPre.wrAcc 56 (by decide)).2
    · rw [baseOf_sp, hsp1_eq, ts_b0_off11]; exact (hPre.wrAcc 40 (by decide)).1
    · rw [baseOf_sp, hsp1_eq, ts_b0_off11]; exact (hPre.wrAcc 40 (by decide)).2
    · rw [baseOf_sp, hsp1_eq, ts_b0_off12]; exact (hPre.wrAcc 24 (by decide)).1
    · rw [baseOf_sp, hsp1_eq, ts_b0_off12]; exact (hPre.wrAcc 24 (by decide)).2
    · rw [baseOf_sp, hsp1_eq, ts_b0_off13]; exact (hPre.wrAcc 8 (by decide)).1
    · rw [baseOf_sp, hsp1_eq, ts_b0_off13]; exact (hPre.wrAcc 8 (by decide)).2
    · rw [baseOf_sp, hsp1_eq, ts_b0_off14, ts_b0_db14]; exact hPre.wrInf.1
    · rw [baseOf_sp, hsp1_eq, ts_b0_off14, ts_b0_db14]; exact hPre.wrInf.2
  obtain ⟨n0, s1, r0, hAt1, hSt1⟩ := block0 E good det s₀ base g0 sp0 none V0 hCode hOk0 s₀ hAt hSt0
  dsimp only [atSnap, block0_out] at hSt1
  have hm := ts_b0_mem base sp0 g0 none V0 hPre.spGe128 hPre.spLow
  have hFrLow : (sp0 - 128#64).toNat + 128 ≤ 2 ^ 55 := by rw [sp_sub_toNat hPre.spGe128]; have := hPre.spLow; omega
  have hUntF : ∀ {off len : Nat}, off + len ≤ 128 → ∀ j < len, Untagged (sp0 - 128#64 + BitVec.ofNat 64 off + BitVec.ofNat 64 j) :=
    fun {off len} ho j hj => untagged_of_inRange hFrLow ⟨off + j, by omega, by rw [BitVec.add_assoc, BitVec.ofNat_add]⟩
  have h3_22 : (b0_g_3 base g0 sp0 none V0)[22] = 1#64 := by
    unfold b0_g_3; rw [getElem_setIfInBounds_eq _ (by decide), ts_movz_1_22]
  have h5_21 : (b0_g_5 base g0 sp0 none V0)[21] = tblPtr := hPre.relocated
  have h7_20 : (b0_g_7 base g0 sp0 none V0)[20] = idx := by
    unfold b0_g_7; generalize hg5 : b0_g_5 base g0 sp0 none V0 = g5
    have h5_1 : g5[1] = idx := by
      rw [← hg5]; unfold b0_g_5; rw [getElem_setIfInBounds_ne _ (by decide) (by decide)]
      unfold b0_g_4; rw [getElem_setIfInBounds_ne _ (by decide) (by decide)]
      unfold b0_g_3; rw [getElem_setIfInBounds_ne _ (by decide) (by decide), hg1']
    rw [getElem_setIfInBounds_eq' _ (by decide) (by decide), mov_orr_val g5 1 20 (by decide)]; exact h5_1
  have h8_19 : (b0_g_8 base g0 sp0 none V0)[19] = outPtr := by
    unfold b0_g_8; generalize hg7 : b0_g_7 base g0 sp0 none V0 = g7
    have h7_0 : g7[0] = outPtr := by
      rw [← hg7]; unfold b0_g_7; rw [getElem_setIfInBounds_ne _ (by decide) (by decide)]
      unfold b0_g_5; rw [getElem_setIfInBounds_ne _ (by decide) (by decide)]
      unfold b0_g_4; rw [getElem_setIfInBounds_ne _ (by decide) (by decide)]
      unfold b0_g_3; rw [getElem_setIfInBounds_ne _ (by decide) (by decide), hg0']
    rw [getElem_setIfInBounds_eq' _ (by decide) (by decide), mov_orr_val g7 0 19 (by decide)]; exact h7_0
  have hAg : MemAgreeOn (fun q => Untagged q ∧ ¬ InRange (sp0 - 128#64) 128 q) s₀ s1 := by
    intro q ⟨hu, hq⟩; rw [el0ReadByte_of_atState hSt1 hu, hm.1 q hq]; dsimp only [V0]; rw [el0ReadByte_seeReset]
  refine ⟨n0, s1, r0, hAt1, ⟨hSt1.1, hSt1.2.2.1.trans hsp1_eq, ?_, ?_, ?_, ?_, ?_, ?_, ⟨?_, ?_, ?_⟩, ?_⟩, hAg⟩
  · rw [gprAt_of_atState hSt1 (by decide)]; unfold b0_g_10; rw [getElem_setIfInBounds_ne _ (by decide) (by decide), h8_19]
  · rw [gprAt_of_atState hSt1 (by decide)]; unfold b0_g_10; rw [getElem_setIfInBounds_ne _ (by decide) (by decide)]
    unfold b0_g_8; rw [getElem_setIfInBounds_ne _ (by decide) (by decide), h7_20]
  · rw [gprAt_of_atState hSt1 (by decide), Nat.mul_zero, BitVec.add_zero]
    unfold b0_g_10; rw [getElem_setIfInBounds_ne _ (by decide) (by decide)]
    unfold b0_g_8; rw [getElem_setIfInBounds_ne _ (by decide) (by decide)]
    unfold b0_g_7; rw [getElem_setIfInBounds_ne _ (by decide) (by decide), h5_21]
  · rw [gprAt_of_atState hSt1 (by decide)]
    unfold b0_g_10; rw [getElem_setIfInBounds_ne _ (by decide) (by decide)]
    unfold b0_g_8; rw [getElem_setIfInBounds_ne _ (by decide) (by decide)]
    unfold b0_g_7; rw [getElem_setIfInBounds_ne _ (by decide) (by decide)]
    unfold b0_g_5; rw [getElem_setIfInBounds_ne _ (by decide) (by decide)]
    unfold b0_g_4; rw [getElem_setIfInBounds_ne _ (by decide) (by decide), h3_22]
  · have hEq : (if idx.toNat ≤ 0 then tbl idx.toNat else tbl 0) = tsInfGeVal := by
      split
      · rename_i h0; have : idx.toNat = 0 := by omega
        rw [this, hPre.tblZero]
      · exact hPre.tblZero
    rw [hEq]
    refine ⟨feMemAt_of_pair16 (fun j hj => ?_) (fun j hj => ?_),
            feMemAt_of_pair16 (fun j hj => ?_) (fun j hj => ?_),
            word64At_of_bytes (fun j hj => ?_)⟩
    · rw [ts_acc_0, el0ReadByte_of_atState hSt1 (hUntF (off := 8) (len := 16) (by omega) j hj)]
      exact hm.2.1 8 (by decide) j hj
    · rw [ts_acc_16, el0ReadByte_of_atState hSt1 (hUntF (off := 24) (len := 16) (by omega) j hj)]
      exact hm.2.1 24 (by decide) j hj
    · rw [ts_acc_32, el0ReadByte_of_atState hSt1 (hUntF (off := 40) (len := 16) (by omega) j hj)]
      exact hm.2.1 40 (by decide) j hj
    · rw [ts_out_32_16, ts_acc_48, el0ReadByte_of_atState hSt1 (hUntF (off := 56) (len := 16) (by omega) j hj)]
      exact hm.2.1 56 (by decide) j hj
    · rw [ts_acc_64, el0ReadByte_of_atState hSt1 (hUntF (off := 72) (len := 8) (by omega) j hj)]
      exact hm.2.2.1 j hj
  · intro m hm'
    refine geMemAt_of_memAgree_all (hPre.tblMem m hm') hAg (fun va hva => ?_)
    have hin : InRange (tblPtr) (15 * 72) va := inRange_sub (off := 72 * m) (len := 72) (total := 15 * 72) (by omega) hva
    exact ⟨untagged_of_inRange hPre.tblLow hin, hPre.tblDisjFrame va hin⟩
  · intro j hj; rw [el0ReadByte_of_atState hSt1 (ts_save_untagged hPre.spGe128 hPre.spLow ⟨j, by omega, rfl⟩)]
    rw [gprAt_eq_getElem (by decide), gprAt_eq_getElem (by decide)]; exact hm.2.2.2.1 j hj
  · intro j hj; rw [el0ReadByte_of_atState hSt1 (by rw [← ts_sp_add96]; exact hUntF (off := 96) (len := 16) (by omega) j hj)]
    rw [gprAt_eq_getElem (by decide), gprAt_eq_getElem (by decide)]; exact hm.2.2.2.2.1 j hj
  · intro j hj; rw [el0ReadByte_of_atState hSt1 (by rw [← ts_sp_add112]; exact hUntF (off := 112) (len := 16) (by omega) j hj)]
    rw [gprAt_eq_getElem (by decide), gprAt_eq_getElem (by decide)]; exact hm.2.2.2.2.2 j hj
  · intro i hlo hhi; have hi : i < 31 := by omega
    rw [gprAt_of_atState hSt1 hi, gprAt_eq_getElem hi]
    unfold b0_g_10; rw [getElem_setIfInBounds_ne _ hi (by omega)]
    unfold b0_g_8; rw [getElem_setIfInBounds_ne _ hi (by change 19 ≠ i; omega)]
    unfold b0_g_7; rw [getElem_setIfInBounds_ne _ hi (by change 20 ≠ i; omega)]
    unfold b0_g_5; rw [getElem_setIfInBounds_ne _ hi (by omega)]
    unfold b0_g_4; rw [getElem_setIfInBounds_ne _ hi (by change 21 ≠ i; omega)]
    unfold b0_g_3; rw [getElem_setIfInBounds_ne _ hi (by omega)]

/-! ## Loop Body Summary (`[15 .. 21)` + `bl ct_ge_cmov` + `[22 .. 25]`) -/

private def TsLoopP (sp0 : BitVec 64) (stk : Nat) (va : BitVec 64) : Prop :=
  (¬ InRange (sp0 - 120#64) 72 va ∧ ¬ InStackScratch sp0 (128 + stk) va) ∨
  (InRange (sp0 - 48#64) 48 va)

private theorem ts_loop_step {E : Env} (good : E.Safe) (det : CodeDet E.code)
    {base tblPtr outPtr idx geCmovPC : BitVec 64} {tbl : Nat → GeVal}
    {geCmovStack : Nat} {geCmovPre : BitVec 64 → BitVec 64 → State → Prop}
    (hCode : CodeAt E base) (bl21 : BlSite E (pcAt base 21) geCmovPC)
    (hCmov : GeCmovCalleeContract E geCmovPC geCmovStack geCmovPre)
    (s₀ s : State) (k : Nat) (hk : k < 15) (hidx : idx.toNat < 16)
    (hPre : TableSelectPre E base tblPtr tbl geCmovStack geCmovPre outPtr s₀)
    (hSt : TsState s₀ tblPtr outPtr idx tbl k s) :
    Contract E (pcAt base 15) (if k + 1 < 15 then pcAt base 15 else pcAt base 26) (fun s' => s' = s)
      (fun t => TsState s₀ tblPtr outPtr idx tbl (k + 1) t ∧
        MemAgreeOn (fun q => Untagged q ∧ ¬ InStackScratch s₀.regs.SP_EL0 (128 + geCmovStack) q) s t) := by
  intro s' hAt heq; subst s'
  let sp0 := s₀.regs.SP_EL0
  let g := s.regs.gpr; let sp := s.regs.SP_EL0; let V := el0ReadByte? (seeReset s)
  have hS : atState s₀ g sp none V s := atState_of_walk hSt.walk
  have hg20 : g[20] = idx := by rw [← gprAt_eq_getElem (by decide)]; exact hSt.x20
  have hg21 : g[21] = tblPtr + BitVec.ofNat 64 (72 * k) := by rw [← gprAt_eq_getElem (by decide)]; exact hSt.x21
  have hg22 : g[22] = BitVec.ofNat 64 (k + 1) := by rw [← gprAt_eq_getElem (by decide)]; exact hSt.x22
  -- Block 1: [15 .. 21)
  obtain ⟨n1, s1, r1, hAt1, hT1⟩ := block1 E good det s₀ base g sp none V hCode ⟨trivial⟩ s hAt hS
  dsimp only [atSnap, block1_out] at hT1
  have hAg1 : MemAgreeOn (fun q => Untagged q) s s1 := by
    intro q hu; rw [el0ReadByte_of_atState hT1 hu]; dsimp only [V]; rw [el0ReadByte_seeReset]
  have hCS1 : ∀ i, 19 ≤ i → i ≤ 29 → gprAt s1 i = gprAt s i := by
    intro i hlo hhi; have hi : i < 31 := by omega
    rw [gprAt_of_atState hT1 hi, gprAt_eq_getElem hi]
    unfold b1_g_21; rw [getElem_setIfInBounds_ne _ hi (by omega)]
    unfold b1_g_20; rw [getElem_setIfInBounds_ne _ hi (by change 8 ≠ i; omega)]
    unfold b1_g_19; rw [getElem_setIfInBounds_ne _ hi (by omega)]
    unfold b1_g_18; rw [getElem_setIfInBounds_ne _ hi (by change 1 ≠ i; omega)]
    unfold b1_g_17; rw [getElem_setIfInBounds_ne _ hi (by omega)]
    unfold b1_g_16; rw [getElem_setIfInBounds_ne _ hi (by change 8 ≠ i; omega)]
  have h16_8 : (b1_g_16 base g sp none V)[8] = BitVec.ofNat 64 (k + 1) ^^^ idx := by
    unfold b1_g_16; rw [getElem_setIfInBounds_eq' _ (by decide) (by decide), ts_eor_val g 20 22 8 (by decide) (by decide)]
    have e20 : g[(20 : BitVec 5).toNat] = idx := hg20
    have e22 : g[(22 : BitVec 5).toNat] = BitVec.ofNat 64 (k + 1) := hg22
    rw [e20, e22]
  have h17_0 : (b1_g_17 base g sp none V)[0] = sp0 - 120#64 := by
    unfold b1_g_17; rw [getElem_setIfInBounds_eq _ (by decide), addImm_sp_val (pcAt base 16) sp _ 0 8]
    dsimp only [sp]; rw [hSt.sp, ts_sp_add8]
  have h18_1 : (b1_g_18 base g sp none V)[1] = tblPtr + BitVec.ofNat 64 (72 * k) := by
    unfold b1_g_18; generalize hg17 : b1_g_17 base g sp none V = g17
    have h17_21 : g17[21] = tblPtr + BitVec.ofNat 64 (72 * k) := by
      rw [← hg17]; unfold b1_g_17; rw [getElem_setIfInBounds_ne _ (by decide) (by decide)]
      unfold b1_g_16; rw [getElem_setIfInBounds_ne _ (by decide) (by decide), hg21]
    rw [getElem_setIfInBounds_eq' _ (by decide) (by decide), mov_orr_val g17 21 1 (by decide)]; exact h17_21
  have h19_8 : (b1_g_19 base g sp none V)[8] = (BitVec.ofNat 64 (k + 1) ^^^ idx) - 1#64 := by
    unfold b1_g_19; generalize hg18 : b1_g_18 base g sp none V = g18
    have h18_8 : g18[8] = BitVec.ofNat 64 (k + 1) ^^^ idx := by
      rw [← hg18]; unfold b1_g_18; rw [getElem_setIfInBounds_ne _ (by decide) (by decide)]
      unfold b1_g_17; rw [getElem_setIfInBounds_ne _ (by decide) (by decide), h16_8]
    rw [getElem_setIfInBounds_eq _ (by decide), subImm_gpr_val (pcAt base 18) sp g18 8 8 1 (by decide)]
    have e8 : g18[(8 : BitVec 5).toNat] = BitVec.ofNat 64 (k + 1) ^^^ idx := h18_8
    rw [e8]; rfl
  have h20_8 : (b1_g_20 base g sp none V)[8] = ((BitVec.ofNat 64 (k + 1) ^^^ idx) - 1#64) &&& ~~~idx := by
    unfold b1_g_20; generalize hg19 : b1_g_19 base g sp none V = g19; rw [hg19] at h19_8
    have h19_20 : g19[20] = idx := by
      rw [← hg19]; unfold b1_g_19; rw [getElem_setIfInBounds_ne _ (by decide) (by decide)]
      unfold b1_g_18; rw [getElem_setIfInBounds_ne _ (by decide) (by decide)]
      unfold b1_g_17; rw [getElem_setIfInBounds_ne _ (by decide) (by decide)]
      unfold b1_g_16; rw [getElem_setIfInBounds_ne _ (by decide) (by decide), hg20]
    rw [getElem_setIfInBounds_eq' _ (by decide) (by decide), bic_val g19 20 8 8 (by decide) (by decide)]
    have e8 : g19[(8 : BitVec 5).toNat] = (BitVec.ofNat 64 (k + 1) ^^^ idx) - 1#64 := h19_8
    have e20 : g19[(20 : BitVec 5).toNat] = idx := h19_20
    rw [e8, e20]
  have hx0_1 : gprAt s1 0 = sp0 - 120#64 := by
    rw [gprAt_of_atState hT1 (by decide)]
    unfold b1_g_21; rw [getElem_setIfInBounds_ne _ (by decide) (by decide)]
    unfold b1_g_20; rw [getElem_setIfInBounds_ne _ (by decide) (by decide)]
    unfold b1_g_19; rw [getElem_setIfInBounds_ne _ (by decide) (by decide)]
    unfold b1_g_18; rw [getElem_setIfInBounds_ne _ (by decide) (by decide), h17_0]
  have hx1_1 : gprAt s1 1 = tblPtr + BitVec.ofNat 64 (72 * k) := by
    rw [gprAt_of_atState hT1 (by decide)]
    unfold b1_g_21; rw [getElem_setIfInBounds_ne _ (by decide) (by decide)]
    unfold b1_g_20; rw [getElem_setIfInBounds_ne _ (by decide) (by decide)]
    unfold b1_g_19; rw [getElem_setIfInBounds_ne _ (by decide) (by decide), h18_1]
  have hx2_1 : gprAt s1 2 = (if BitVec.ofNat 64 (k + 1) == idx then 1#64 else 0#64) := by
    rw [gprAt_of_atState hT1 (by decide)]
    unfold b1_g_21; rw [getElem_setIfInBounds_eq _ (by decide), ts_ubfm_lsr63, h20_8]
    exact ts_flag_eq (BitVec.ofNat 64 (k + 1)) idx (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega)
      (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega) hidx
  have hspGe : 128 ≤ sp0.toNat := hPre.spGe128
  have hspLow : sp0.toNat ≤ 2 ^ 55 := hPre.spLow
  have hAccLow : (sp0 - 120#64).toNat + 72 ≤ 2 ^ 55 := by rw [sp_sub_toNat (by omega)]; omega
  have hTblKLow : (tblPtr + BitVec.ofNat 64 (72 * k)).toNat + 72 ≤ 2 ^ 55 := by
    have htLow := hPre.tblLow
    have h1 : (BitVec.ofNat 64 (72 * k)).toNat = 72 * k := by
      rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
    rw [BitVec.toNat_add, h1, Nat.mod_eq_of_lt (by omega)]; omega
  have hAcc1 := geMemAt_of_memAgree_all hSt.acc hAg1 (fun _ h => untagged_of_inRange hAccLow h)
  have hTblK1 := geMemAt_of_memAgree_all (hSt.tblM k hk) hAg1 (fun _ h => untagged_of_inRange hTblKLow h)
  have hSp1 : s1.regs.SP_EL0 = sp0 - 128#64 := hT1.2.2.1.trans hSt.sp
  -- Call 21: ct_ge_cmov(acc, tbl[k+1], flag)
  have hFrLow : (sp0 - 128#64).toNat + 128 ≤ 2 ^ 55 := by rw [sp_sub_toNat hspGe]; omega
  have hAccDisjSave : DisjointRange (sp0 - 120#64) 72 (sp0 - 48#64) 48 := by
    intro q h1 h2
    have h1' : InRange (sp0 - 128#64 + BitVec.ofNat 64 8) 72 q := by rwa [← ts_acc_0]
    have h2' : InRange (sp0 - 128#64 + BitVec.ofNat 64 80) 48 q := by rwa [ts_sp_add80]
    exact range_sub_disj hFrLow (off1 := 8) (len1 := 72) (off2 := 80) (len2 := 48) (by omega) (by omega) (by omega) q h1' h2'
  have hSaveInFr : ∀ va, InRange (sp0 - 48#64) 48 va → InRange (sp0 - 128#64) 128 va := by
    intro va h; have h' : InRange (sp0 - 128#64 + BitVec.ofNat 64 80) 48 va := by rwa [ts_sp_add80]
    exact inRange_sub (off := 80) (len := 48) (total := 128) (by omega) h'
  obtain ⟨nc, s2, rc, hAt2, hW2, hAcc2', hSp2, hCS2, hAg2⟩ :=
    call_ge_cmov good det bl21 hCmov s₀ s1 (sp0 - 120#64) (tblPtr + BitVec.ofNat 64 (72 * k))
      (if BitVec.ofNat 64 (k + 1) == idx then 1#64 else 0#64) _ (tbl (k + 1))
      (TsLoopP sp0 geCmovStack) hT1.1 hAccLow hTblKLow
      (fun va h => match h with
        | Or.inl ⟨h1, _⟩ => h1
        | Or.inr h2 => fun h1 => hAccDisjSave va h1 h2)
      (fun va h => by
        rw [hSp1]; rcases h with ⟨_, hnot⟩ | hsave
        · intro hscr; exact hnot (hPre.scratchSplit va hscr)
        · intro hscr; exact hPre.frameDisjScratch va (hSaveInFr va hsave) hscr)
      (fun sp hW hLR hsp => hPre.cmovPre sp hW hLR (hsp.trans hSp1) k hk)
      hx0_1 hx1_1 hx2_1 hAcc1 hTblK1 s1 hAt1 rfl
  rw [ts_pcAt_step] at hAt2
  have hAccEq : geCmovVal (if idx.toNat ≤ k then tbl idx.toNat else tbl 0) (tbl (k + 1))
      (if BitVec.ofNat 64 (k + 1) == idx then 1#64 else 0#64) =
      (if idx.toNat ≤ k + 1 then tbl idx.toNat else tbl 0) := by
    by_cases heq_idx : idx.toNat = k + 1
    · have hbv : BitVec.ofNat 64 (k + 1) = idx := BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; exact heq_idx.symm)
      rw [hbv, beq_self_eq_true]; simp only [↓reduceIte, heq_idx, Nat.le_refl, geCmovVal]
      simp
    · have hbv : (BitVec.ofNat 64 (k + 1) == idx) = false := by
        refine beq_false_of_ne (fun h => heq_idx ?_)
        have := congrArg BitVec.toNat h; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this; exact this.symm
      rw [hbv]; simp only [Bool.false_eq_true, ↓reduceIte, geCmovVal]
      by_cases hle : idx.toNat ≤ k
      · have hle' : idx.toNat ≤ k + 1 := by omega
        simp [hle, hle']
      · have hle' : ¬ idx.toNat ≤ k + 1 := by omega
        simp [hle, hle']
  rw [hAccEq] at hAcc2'
  -- Block 2: [22 .. 25] -> taken (15) or fall (26)
  have hSp2_eq : s2.regs.SP_EL0 = sp0 - 128#64 := hSp2.trans hSp1
  have hx21_2 : gprAt s2 21 = tblPtr + BitVec.ofNat 64 (72 * k) :=
    (hCS2 21 (by omega) (by omega)).trans ((hCS1 21 (by omega) (by omega)).trans hSt.x21)
  have hx22_2 : gprAt s2 22 = BitVec.ofNat 64 (k + 1) :=
    (hCS2 22 (by omega) (by omega)).trans ((hCS1 22 (by omega) (by omega)).trans hSt.x22)
  let g2 := s2.regs.gpr; let sp2 := s2.regs.SP_EL0; let V2 := el0ReadByte? (seeReset s2)
  have hS2 : atState s₀ g2 sp2 none V2 s2 := atState_of_walk hW2
  have hg2_21 : g2[21] = tblPtr + BitVec.ofNat 64 (72 * k) := by rw [← gprAt_eq_getElem (by decide)]; exact hx21_2
  have hg2_22 : g2[22] = BitVec.ofNat 64 (k + 1) := by rw [← gprAt_eq_getElem (by decide)]; exact hx22_2
  have h23_22 : (b2_g_23 base g2 sp2 none V2)[22] = BitVec.ofNat 64 (k + 2) := by
    unfold b2_g_23; rw [getElem_setIfInBounds_eq _ (by decide), addImm_gpr_val (pcAt base 22) sp2 g2 22 22 1 (by decide)]
    have e22 : g2[(22 : BitVec 5).toNat] = BitVec.ofNat 64 (k + 1) := hg2_22
    rw [e22, show BitVec.ofNat 64 (1 : BitVec 12).toNat = BitVec.ofNat 64 1 from rfl, ← BitVec.ofNat_add]
  have h24_21 : (b2_g_24 base g2 sp2 none V2)[21] = tblPtr + BitVec.ofNat 64 (72 * (k + 1)) := by
    unfold b2_g_24; generalize hg23 : b2_g_23 base g2 sp2 none V2 = g23
    have h23_21 : g23[21] = tblPtr + BitVec.ofNat 64 (72 * k) := by
      rw [← hg23]; unfold b2_g_23; rw [getElem_setIfInBounds_ne _ (by decide) (by decide), hg2_21]
    rw [getElem_setIfInBounds_eq _ (by decide), addImm_gpr_val (pcAt base 23) sp2 g23 21 21 72 (by decide)]
    have e21 : g23[(21 : BitVec 5).toNat] = tblPtr + BitVec.ofNat 64 (72 * k) := h23_21
    rw [e21, show BitVec.ofNat 64 (72 : BitVec 12).toNat = BitVec.ofNat 64 72 from rfl, BitVec.add_assoc, ← BitVec.ofNat_add, Nat.mul_add, Nat.mul_one]
  have h24_22 : (b2_g_24 base g2 sp2 none V2)[22] = BitVec.ofNat 64 (k + 2) := by
    unfold b2_g_24; rw [getElem_setIfInBounds_ne _ (by decide) (by decide), h23_22]
  have hCond : condHolds (⟨524278, 1⟩ : Branch.BCond.Fields).cond (b2_fl_25 base g2 sp2 none V2) = decide (k + 1 < 15) :=
    ts_b2_cond k hk (pcAt base 24) sp2 (b2_g_24 base g2 sp2 none V2) h24_22
  have hTblNotStk := ts_tbl_notStack hPre.tblDisjFrame hPre.tblDisjScratch
  have finish : ∀ (tgt : BitVec 64),
      Contract E (pcAt base 22) tgt (atState s₀ g2 sp2 none V2) (atSnap s₀ (block2_out base g2 sp2 none V2)) →
      Contract E (pcAt base 22) tgt (fun s'' => s'' = s2)
        (fun t => TsState s₀ tblPtr outPtr idx tbl (k + 1) t ∧
          MemAgreeOn (fun q => Untagged q ∧ ¬ InStackScratch sp0 (128 + geCmovStack) q) s t) := by
    intro tgt cB2 s'' hAt'' hs''; subst s''
    obtain ⟨n3, t, r3, hAt3, hT3⟩ := cB2 s2 hAt'' hS2
    dsimp only [atSnap, block2_out] at hT3
    have hAg3 : MemAgreeOn (fun q => Untagged q) s2 t := by
      intro q hu; rw [el0ReadByte_of_atState hT3 hu]; dsimp only [V2]; rw [el0ReadByte_seeReset]
    have hUnt3 : ∀ i (hi : i < 31), i ≠ 21 → i ≠ 22 → gprAt t i = gprAt s2 i := by
      intro i hi h21 h22; rw [gprAt_of_atState hT3 hi, gprAt_eq_getElem hi]
      unfold b2_g_25; rw [getElem_setIfInBounds_ne _ hi (by omega)]
      unfold b2_g_24; rw [getElem_setIfInBounds_ne _ hi (by omega)]
      unfold b2_g_23; rw [getElem_setIfInBounds_ne _ hi (by omega)]
    have hExt : MemAgreeOn (fun q => Untagged q ∧ ¬ InStackScratch sp0 (128 + geCmovStack) q) s t := by
      intro q ⟨hu, hns⟩
      have hp : TsLoopP sp0 geCmovStack q := Or.inl ⟨fun h => hns (hPre.stackSplit q (inRange_sub (off := 8) (len := 72) (total := 128) (by omega) (by rwa [← ts_acc_0]))), hns⟩
      exact (hAg3 q hu).trans ((hAg2 q ⟨hu, hp⟩).trans (hAg1 q hu))
    refine ⟨n3, t, r3, hAt3, ⟨hT3.1, hT3.2.2.1.trans hSp2_eq, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, hExt⟩
    · exact (hUnt3 19 (by decide) (by decide) (by decide)).trans ((hCS2 19 (by omega) (by omega)).trans ((hCS1 19 (by omega) (by omega)).trans hSt.x19))
    · exact (hUnt3 20 (by decide) (by decide) (by decide)).trans ((hCS2 20 (by omega) (by omega)).trans ((hCS1 20 (by omega) (by omega)).trans hSt.x20))
    · rw [gprAt_of_atState hT3 (by decide)]; unfold b2_g_25; rw [getElem_setIfInBounds_ne _ (by decide) (by decide), h24_21]
    · rw [gprAt_of_atState hT3 (by decide)]; unfold b2_g_25; rw [getElem_setIfInBounds_ne _ (by decide) (by decide), h24_22]
    · exact geMemAt_of_memAgree_all hAcc2' hAg3 (fun _ h => untagged_of_inRange hAccLow h)
    · intro m hm'
      refine geMemAt_of_memAgree_all (hSt.tblM m hm') hExt (fun va hva => ?_)
      have hin : InRange (tblPtr) (15 * 72) va := inRange_sub (off := 72 * m) (len := 72) (total := 15 * 72) (by omega) hva
      exact ⟨untagged_of_inRange hPre.tblLow hin, hTblNotStk va hin⟩
    · have hFr1 := tsFrame_of_memAgree hSt.frame hAg1 (fun _ h => ts_save_untagged hPre.spGe128 hPre.spLow h)
      have hFr2 := tsFrame_of_memAgree hFr1 hAg2 (fun _ h => ⟨ts_save_untagged hPre.spGe128 hPre.spLow h, Or.inr h⟩)
      exact tsFrame_of_memAgree hFr2 hAg3 (fun _ h => ts_save_untagged hPre.spGe128 hPre.spLow h)
    · intro i hlo hhi; have hi : i < 31 := by omega
      exact (hUnt3 i hi (by omega) (by omega)).trans ((hCS2 i (by omega) (by omega)).trans ((hCS1 i (by omega) (by omega)).trans (hSt.cs i hlo hhi)))
  by_cases hmore : k + 1 < 15
  · simp only [hmore, ↓reduceIte]
    have hCt : condHolds (⟨524278, 1⟩ : Branch.BCond.Fields).cond (b2_fl_25 base g2 sp2 none V2) = true := by rw [hCond]; simp [hmore]
    obtain ⟨n3, t, r3, hAt3, hSt3, hExt⟩ := finish (pcAt base 15) (block2_taken E good det s₀ base g2 sp2 none V2 hCode ⟨trivial⟩ hPre.branchLow hCt) s2 hAt2 rfl
    exact ⟨n1 + nc + n3, t, (r1.append rc).append r3, hAt3, hSt3, hExt⟩
  · simp only [hmore, ↓reduceIte]
    have hCf : condHolds (⟨524278, 1⟩ : Branch.BCond.Fields).cond (b2_fl_25 base g2 sp2 none V2) = false := by rw [hCond]; simp [hmore]
    obtain ⟨n3, t, r3, hAt3, hSt3, hExt⟩ := finish (pcAt base 26) (block2_fall E good det s₀ base g2 sp2 none V2 hCode ⟨trivial⟩ hPre.branchLow hCf) s2 hAt2 rfl
    exact ⟨n1 + nc + n3, t, (r1.append rc).append r3, hAt3, hSt3, hExt⟩

/-- Pure structural recursion on remaining iterations `rem : Nat` (zero `PSigma` / well-founded recursion!). -/
private theorem ts_loop_run {E : Env} (good : E.Safe) (det : CodeDet E.code)
    {base tblPtr outPtr idx geCmovPC : BitVec 64} {tbl : Nat → GeVal}
    {geCmovStack : Nat} {geCmovPre : BitVec 64 → BitVec 64 → State → Prop}
    (hCode : CodeAt E base) (bl21 : BlSite E (pcAt base 21) geCmovPC)
    (hCmov : GeCmovCalleeContract E geCmovPC geCmovStack geCmovPre)
    (s₀ : State) (hidx : idx.toNat < 16)
    (hPre : TableSelectPre E base tblPtr tbl geCmovStack geCmovPre outPtr s₀) :
    ∀ (rem k : Nat) (_hsum : k + rem = 15) (_hrem : 0 < rem) (s : State),
      TsState s₀ tblPtr outPtr idx tbl k s →
      Contract E (pcAt base 15) (pcAt base 26) (fun s' => s' = s)
        (fun t => TsState s₀ tblPtr outPtr idx tbl 15 t ∧
          MemAgreeOn (fun q => Untagged q ∧ ¬ InStackScratch s₀.regs.SP_EL0 (128 + geCmovStack) q) s t)
  | 0, _, _, hrem, _, _ => absurd hrem (by omega)
  | 1, k, hsum, _, s, hSt => by
      have hk14 : k = 14 := by omega
      subst hk14
      have hc := ts_loop_step good det hCode bl21 hCmov s₀ s 14 (by omega) hidx hPre hSt
      simpa using hc
  | rem' + 2, k, hsum, _, s, hSt => by
      intro s' hAt heq; subst s'
      have hk : k < 15 := by omega
      have hmore : k + 1 < 15 := by omega
      have hstep := ts_loop_step good det hCode bl21 hCmov s₀ s k hk hidx hPre hSt
      simp only [hmore, ↓reduceIte] at hstep
      obtain ⟨n1, s1, r1, hAt1, hSt1, hAg1⟩ := hstep s hAt rfl
      obtain ⟨n2, t, r2, hAt2, hSt2, hAg2⟩ :=
        ts_loop_run good det hCode bl21 hCmov s₀ hidx hPre (rem' + 1) (k + 1) (by omega) (by omega) s1 hSt1 s1 hAt1 rfl
      exact ⟨n1 + n2, t, r1.append r2, hAt2, hSt2, fun q hq => (hAg2 q hq).trans (hAg1 q hq)⟩

/-! ## Block 3 + RET Summary (`[26 .. 40)` + `ret` at 40): 72-Byte Copy & Epilogue -/

private theorem ts_b3_ldp26 : LoadStore.LdpOffset.offset (⟨1, 5, 10, 31, 9⟩)  = 40#64  := by decide
private theorem ts_b3_ldr27 : LoadStore.LdrImmU.offset   (⟨1, 9, 31, 11⟩)     = 72#64  := by decide
private theorem ts_b3_db27  : IsaWitness.Forms.Impl.LdstKit.dbytes (LoadStore.LdrImmU.dsz (⟨1, 9, 31, 11⟩)) = 8 := by decide
private theorem ts_b3_ldp28 : LoadStore.LdpOffset.offset (⟨1, 12, 21, 31, 22⟩) = 96#64  := by decide
private theorem ts_b3_ldp29 : LoadStore.LdpOffset.offset (⟨1, 10, 30, 31, 29⟩) = 80#64  := by decide
private theorem ts_b3_stp30 : LoadStore.StpOffset.offset (⟨1, 4, 10, 19, 9⟩)  = 32#64  := by decide
private theorem ts_b3_ldp31 : LoadStore.LdpOffset.offset (⟨1, 7, 9, 31, 8⟩)   = 56#64  := by decide
private theorem ts_b3_str32 : LoadStore.StrImmU.offset   (⟨1, 6, 19, 8⟩)      = 48#64  := by decide
private theorem ts_b3_db32  : IsaWitness.Forms.Impl.LdstKit.dbytes (LoadStore.StrImmU.dsz (⟨1, 6, 19, 8⟩)) = 8 := by decide
private theorem ts_b3_ldp33 : LoadStore.LdpOffset.offset (⟨1, 1, 8, 31, 10⟩)  = 8#64   := by decide
private theorem ts_b3_stp34 : LoadStore.StpOffset.offset (⟨1, 7, 11, 19, 9⟩)  = 56#64  := by decide
private theorem ts_b3_stp35 : LoadStore.StpOffset.offset (⟨1, 0, 8, 19, 10⟩)  = 0#64   := by decide
private theorem ts_b3_ldp36 : LoadStore.LdpOffset.offset (⟨1, 3, 8, 31, 9⟩)   = 24#64  := by decide
private theorem ts_b3_stp37 : LoadStore.StpOffset.offset (⟨1, 2, 8, 19, 9⟩)   = 16#64  := by decide
private theorem ts_b3_ldp38 : LoadStore.LdpOffset.offset (⟨1, 14, 19, 31, 20⟩) = 112#64 := by decide

private theorem ts_b3_regs (base sp : BitVec 64) (g : Vector (BitVec 64) 31)
    (fl : Option (BitVec 4)) (V : Bytes)
    (lo26 hi26 : BitVec 64)
    (d27 : BitVec (IsaWitness.Forms.Impl.LdstKit.dbytes (LoadStore.LdrImmU.dsz (⟨1, 9, 31, 11⟩)) * 8))
    (lo28 hi28 lo29 hi29 lo31 hi31 lo33 hi33 lo36 hi36 lo38 hi38 outPtr : BitVec 64)
    (hg19 : g[19] = outPtr) :
    (b3_g_30 base g sp fl V lo26 hi26 d27 lo28 hi28 lo29 hi29 lo31 hi31 lo33 hi33 lo36 hi36 lo38 hi38)[19] = outPtr ∧
    (b3_g_30 base g sp fl V lo26 hi26 d27 lo28 hi28 lo29 hi29 lo31 hi31 lo33 hi33 lo36 hi36 lo38 hi38)[9] = lo26 ∧
    (b3_g_30 base g sp fl V lo26 hi26 d27 lo28 hi28 lo29 hi29 lo31 hi31 lo33 hi33 lo36 hi36 lo38 hi38)[10] = hi26 ∧
    (b3_g_32 base g sp fl V lo26 hi26 d27 lo28 hi28 lo29 hi29 lo31 hi31 lo33 hi33 lo36 hi36 lo38 hi38)[19] = outPtr ∧
    (b3_g_32 base g sp fl V lo26 hi26 d27 lo28 hi28 lo29 hi29 lo31 hi31 lo33 hi33 lo36 hi36 lo38 hi38)[8] = lo31 ∧
    (b3_g_34 base g sp fl V lo26 hi26 d27 lo28 hi28 lo29 hi29 lo31 hi31 lo33 hi33 lo36 hi36 lo38 hi38)[19] = outPtr ∧
    (b3_g_34 base g sp fl V lo26 hi26 d27 lo28 hi28 lo29 hi29 lo31 hi31 lo33 hi33 lo36 hi36 lo38 hi38)[9] = hi31 ∧
    (b3_g_34 base g sp fl V lo26 hi26 d27 lo28 hi28 lo29 hi29 lo31 hi31 lo33 hi33 lo36 hi36 lo38 hi38)[11] = d27.cast (by decide) ∧
    (b3_g_34 base g sp fl V lo26 hi26 d27 lo28 hi28 lo29 hi29 lo31 hi31 lo33 hi33 lo36 hi36 lo38 hi38)[10] = lo33 ∧
    (b3_g_34 base g sp fl V lo26 hi26 d27 lo28 hi28 lo29 hi29 lo31 hi31 lo33 hi33 lo36 hi36 lo38 hi38)[8] = hi33 ∧
    (b3_g_37 base g sp fl V lo26 hi26 d27 lo28 hi28 lo29 hi29 lo31 hi31 lo33 hi33 lo36 hi36 lo38 hi38)[19] = outPtr ∧
    (b3_g_37 base g sp fl V lo26 hi26 d27 lo28 hi28 lo29 hi29 lo31 hi31 lo33 hi33 lo36 hi36 lo38 hi38)[9] = lo36 ∧
    (b3_g_37 base g sp fl V lo26 hi26 d27 lo28 hi28 lo29 hi29 lo31 hi31 lo33 hi33 lo36 hi36 lo38 hi38)[8] = hi36 ∧
    (b3_g_39 base g sp fl V lo26 hi26 d27 lo28 hi28 lo29 hi29 lo31 hi31 lo33 hi33 lo36 hi36 lo38 hi38)[19] = hi38 ∧
    (b3_g_39 base g sp fl V lo26 hi26 d27 lo28 hi28 lo29 hi29 lo31 hi31 lo33 hi33 lo36 hi36 lo38 hi38)[20] = lo38 ∧
    (b3_g_39 base g sp fl V lo26 hi26 d27 lo28 hi28 lo29 hi29 lo31 hi31 lo33 hi33 lo36 hi36 lo38 hi38)[21] = hi28 ∧
    (b3_g_39 base g sp fl V lo26 hi26 d27 lo28 hi28 lo29 hi29 lo31 hi31 lo33 hi33 lo36 hi36 lo38 hi38)[22] = lo28 ∧
    (b3_g_39 base g sp fl V lo26 hi26 d27 lo28 hi28 lo29 hi29 lo31 hi31 lo33 hi33 lo36 hi36 lo38 hi38)[29] = lo29 ∧
    (b3_g_39 base g sp fl V lo26 hi26 d27 lo28 hi28 lo29 hi29 lo31 hi31 lo33 hi33 lo36 hi36 lo38 hi38)[30] = hi29 ∧
    (∀ i (hi : i < 31), 23 ≤ i → i ≤ 28 →
      (b3_g_39 base g sp fl V lo26 hi26 d27 lo28 hi28 lo29 hi29 lo31 hi31 lo33 hi33 lo36 hi36 lo38 hi38)[i] = g[i]) := by
  have h27_19 : (b3_g_27 base g sp fl V lo26 hi26 d27 lo28 hi28 lo29 hi29 lo31 hi31 lo33 hi33 lo36 hi36 lo38 hi38)[19] = outPtr := by
    unfold b3_g_27; rw [getElem_setIfInBounds_ne _ (by decide) (by decide), getElem_setIfInBounds_ne _ (by decide) (by decide), hg19]
  have h28_19 : (b3_g_28 base g sp fl V lo26 hi26 d27 lo28 hi28 lo29 hi29 lo31 hi31 lo33 hi33 lo36 hi36 lo38 hi38)[19] = outPtr := by
    unfold b3_g_28; rw [getElem_setIfInBounds_ne _ (by decide) (by decide), h27_19]
  have h29_19 : (b3_g_29 base g sp fl V lo26 hi26 d27 lo28 hi28 lo29 hi29 lo31 hi31 lo33 hi33 lo36 hi36 lo38 hi38)[19] = outPtr := by
    unfold b3_g_29; rw [getElem_setIfInBounds_ne _ (by decide) (by decide), getElem_setIfInBounds_ne _ (by decide) (by decide), h28_19]
  have h30_19 : (b3_g_30 base g sp fl V lo26 hi26 d27 lo28 hi28 lo29 hi29 lo31 hi31 lo33 hi33 lo36 hi36 lo38 hi38)[19] = outPtr := by
    unfold b3_g_30; rw [getElem_setIfInBounds_ne _ (by decide) (by decide), getElem_setIfInBounds_ne _ (by decide) (by decide), h29_19]
  have h32_19 : (b3_g_32 base g sp fl V lo26 hi26 d27 lo28 hi28 lo29 hi29 lo31 hi31 lo33 hi33 lo36 hi36 lo38 hi38)[19] = outPtr := by
    unfold b3_g_32; rw [getElem_setIfInBounds_ne _ (by decide) (by decide), getElem_setIfInBounds_ne _ (by decide) (by decide), h30_19]
  have h34_19 : (b3_g_34 base g sp fl V lo26 hi26 d27 lo28 hi28 lo29 hi29 lo31 hi31 lo33 hi33 lo36 hi36 lo38 hi38)[19] = outPtr := by
    unfold b3_g_34; rw [getElem_setIfInBounds_ne _ (by decide) (by decide), getElem_setIfInBounds_ne _ (by decide) (by decide), h32_19]
  have h37_19 : (b3_g_37 base g sp fl V lo26 hi26 d27 lo28 hi28 lo29 hi29 lo31 hi31 lo33 hi33 lo36 hi36 lo38 hi38)[19] = outPtr := by
    unfold b3_g_37; rw [getElem_setIfInBounds_ne _ (by decide) (by decide), getElem_setIfInBounds_ne _ (by decide) (by decide), h34_19]
  refine ⟨h30_19, ?_, ?_, h32_19, ?_, h34_19, ?_, ?_, ?_, ?_, h37_19, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold b3_g_30; rw [getElem_setIfInBounds_ne _ (by decide) (by decide), getElem_setIfInBounds_ne _ (by decide) (by decide)]
    unfold b3_g_29; rw [getElem_setIfInBounds_ne _ (by decide) (by decide), getElem_setIfInBounds_ne _ (by decide) (by decide)]
    unfold b3_g_28; rw [getElem_setIfInBounds_ne _ (by decide) (by decide)]
    unfold b3_g_27; rw [getElem_setIfInBounds_ne _ (by decide) (by decide), getElem_setIfInBounds_eq _ (by decide)]
  · unfold b3_g_30; rw [getElem_setIfInBounds_ne _ (by decide) (by decide), getElem_setIfInBounds_ne _ (by decide) (by decide)]
    unfold b3_g_29; rw [getElem_setIfInBounds_ne _ (by decide) (by decide), getElem_setIfInBounds_ne _ (by decide) (by decide)]
    unfold b3_g_28; rw [getElem_setIfInBounds_ne _ (by decide) (by decide)]
    unfold b3_g_27; rw [getElem_setIfInBounds_eq _ (by decide)]
  · unfold b3_g_32; rw [getElem_setIfInBounds_ne _ (by decide) (by decide), getElem_setIfInBounds_eq _ (by decide)]
  · unfold b3_g_34; rw [getElem_setIfInBounds_ne _ (by decide) (by decide), getElem_setIfInBounds_ne _ (by decide) (by decide)]
    unfold b3_g_32; rw [getElem_setIfInBounds_eq _ (by decide)]
  · unfold b3_g_34; rw [getElem_setIfInBounds_ne _ (by decide) (by decide), getElem_setIfInBounds_ne _ (by decide) (by decide)]
    unfold b3_g_32; rw [getElem_setIfInBounds_ne _ (by decide) (by decide), getElem_setIfInBounds_ne _ (by decide) (by decide)]
    unfold b3_g_30; rw [getElem_setIfInBounds_ne _ (by decide) (by decide), getElem_setIfInBounds_ne _ (by decide) (by decide)]
    unfold b3_g_29; rw [getElem_setIfInBounds_ne _ (by decide) (by decide), getElem_setIfInBounds_ne _ (by decide) (by decide)]
    unfold b3_g_28; rw [getElem_setIfInBounds_eq _ (by decide)]; exact loadVal_64_id (d27.cast (by decide))
  · unfold b3_g_34; rw [getElem_setIfInBounds_ne _ (by decide) (by decide), getElem_setIfInBounds_eq _ (by decide)]
  · unfold b3_g_34; rw [getElem_setIfInBounds_eq _ (by decide)]
  · unfold b3_g_37; rw [getElem_setIfInBounds_ne _ (by decide) (by decide), getElem_setIfInBounds_eq _ (by decide)]
  · unfold b3_g_37; rw [getElem_setIfInBounds_eq _ (by decide)]
  · unfold b3_g_39; rw [getElem_setIfInBounds_eq _ (by decide)]
  · unfold b3_g_39; rw [getElem_setIfInBounds_ne _ (by decide) (by decide), getElem_setIfInBounds_eq _ (by decide)]
  · unfold b3_g_39; rw [getElem_setIfInBounds_ne _ (by decide) (by decide), getElem_setIfInBounds_ne _ (by decide) (by decide)]
    unfold b3_g_37; rw [getElem_setIfInBounds_ne _ (by decide) (by decide), getElem_setIfInBounds_ne _ (by decide) (by decide)]
    unfold b3_g_34; rw [getElem_setIfInBounds_ne _ (by decide) (by decide), getElem_setIfInBounds_ne _ (by decide) (by decide)]
    unfold b3_g_32; rw [getElem_setIfInBounds_ne _ (by decide) (by decide), getElem_setIfInBounds_ne _ (by decide) (by decide)]
    unfold b3_g_30; rw [getElem_setIfInBounds_ne _ (by decide) (by decide), getElem_setIfInBounds_ne _ (by decide) (by decide)]
    unfold b3_g_29; rw [getElem_setIfInBounds_eq _ (by decide)]
  · unfold b3_g_39; rw [getElem_setIfInBounds_ne _ (by decide) (by decide), getElem_setIfInBounds_ne _ (by decide) (by decide)]
    unfold b3_g_37; rw [getElem_setIfInBounds_ne _ (by decide) (by decide), getElem_setIfInBounds_ne _ (by decide) (by decide)]
    unfold b3_g_34; rw [getElem_setIfInBounds_ne _ (by decide) (by decide), getElem_setIfInBounds_ne _ (by decide) (by decide)]
    unfold b3_g_32; rw [getElem_setIfInBounds_ne _ (by decide) (by decide), getElem_setIfInBounds_ne _ (by decide) (by decide)]
    unfold b3_g_30; rw [getElem_setIfInBounds_ne _ (by decide) (by decide), getElem_setIfInBounds_ne _ (by decide) (by decide)]
    unfold b3_g_29; rw [getElem_setIfInBounds_ne _ (by decide) (by decide), getElem_setIfInBounds_eq _ (by decide)]
  · unfold b3_g_39; rw [getElem_setIfInBounds_ne _ (by decide) (by decide), getElem_setIfInBounds_ne _ (by decide) (by decide)]
    unfold b3_g_37; rw [getElem_setIfInBounds_ne _ (by decide) (by decide), getElem_setIfInBounds_ne _ (by decide) (by decide)]
    unfold b3_g_34; rw [getElem_setIfInBounds_ne _ (by decide) (by decide), getElem_setIfInBounds_ne _ (by decide) (by decide)]
    unfold b3_g_32; rw [getElem_setIfInBounds_ne _ (by decide) (by decide), getElem_setIfInBounds_ne _ (by decide) (by decide)]
    unfold b3_g_30; rw [getElem_setIfInBounds_ne _ (by decide) (by decide), getElem_setIfInBounds_eq _ (by decide)]
  · unfold b3_g_39; rw [getElem_setIfInBounds_ne _ (by decide) (by decide), getElem_setIfInBounds_ne _ (by decide) (by decide)]
    unfold b3_g_37; rw [getElem_setIfInBounds_ne _ (by decide) (by decide), getElem_setIfInBounds_ne _ (by decide) (by decide)]
    unfold b3_g_34; rw [getElem_setIfInBounds_ne _ (by decide) (by decide), getElem_setIfInBounds_ne _ (by decide) (by decide)]
    unfold b3_g_32; rw [getElem_setIfInBounds_ne _ (by decide) (by decide), getElem_setIfInBounds_ne _ (by decide) (by decide)]
    unfold b3_g_30; rw [getElem_setIfInBounds_eq _ (by decide)]
  · intro i hi hlo hhi
    unfold b3_g_39; rw [getElem_setIfInBounds_ne _ hi (by omega), getElem_setIfInBounds_ne _ hi (by omega)]
    unfold b3_g_37; rw [getElem_setIfInBounds_ne _ hi (by omega), getElem_setIfInBounds_ne _ hi (by omega)]
    unfold b3_g_34; rw [getElem_setIfInBounds_ne _ hi (by omega), getElem_setIfInBounds_ne _ hi (by omega)]
    unfold b3_g_32; rw [getElem_setIfInBounds_ne _ hi (by omega), getElem_setIfInBounds_ne _ hi (by omega)]
    unfold b3_g_30; rw [getElem_setIfInBounds_ne _ hi (by omega), getElem_setIfInBounds_ne _ hi (by omega)]
    unfold b3_g_29; rw [getElem_setIfInBounds_ne _ hi (by omega), getElem_setIfInBounds_ne _ hi (by omega)]
    unfold b3_g_28; rw [getElem_setIfInBounds_ne _ hi (by omega)]
    unfold b3_g_27; rw [getElem_setIfInBounds_ne _ hi (by omega), getElem_setIfInBounds_ne _ hi (by omega)]

private theorem ts_b3_mem (base sp : BitVec 64) (g : Vector (BitVec 64) 31)
    (fl : Option (BitVec 4)) (V : Bytes)
    (lo26 hi26 : BitVec 64)
    (d27 : BitVec (IsaWitness.Forms.Impl.LdstKit.dbytes (LoadStore.LdrImmU.dsz (⟨1, 9, 31, 11⟩)) * 8))
    (lo28 hi28 lo29 hi29 lo31 hi31 lo33 hi33 lo36 hi36 lo38 hi38 outPtr : BitVec 64)
    (hg19 : g[19] = outPtr) (hoLow : outPtr.toNat + 72 ≤ 2 ^ 55) :
    (∀ q, ¬ InRange outPtr 72 q → b3_V_31 base g sp fl V lo26 hi26 d27 lo28 hi28 lo29 hi29 lo31 hi31 lo33 hi33 lo36 hi36 lo38 hi38 q = V q) ∧
    (∀ q, ¬ InRange outPtr 72 q → b3_V_33 base g sp fl V lo26 hi26 d27 lo28 hi28 lo29 hi29 lo31 hi31 lo33 hi33 lo36 hi36 lo38 hi38 q = V q) ∧
    (∀ q, ¬ InRange outPtr 72 q → b3_V_36 base g sp fl V lo26 hi26 d27 lo28 hi28 lo29 hi29 lo31 hi31 lo33 hi33 lo36 hi36 lo38 hi38 q = V q) ∧
    (∀ q, ¬ InRange outPtr 72 q → b3_V_38 base g sp fl V lo26 hi26 d27 lo28 hi28 lo29 hi29 lo31 hi31 lo33 hi33 lo36 hi36 lo38 hi38 q = V q) ∧
    (∀ j < 16, b3_V_38 base g sp fl V lo26 hi26 d27 lo28 hi28 lo29 hi29 lo31 hi31 lo33 hi33 lo36 hi36 lo38 hi38 (outPtr + BitVec.ofNat 64 j) =
      some ((IsaWitness.Release.Export.SvebM1b.pair16 lo33 hi33).extractLsb' (8 * j) 8)) ∧
    (∀ j < 16, b3_V_38 base g sp fl V lo26 hi26 d27 lo28 hi28 lo29 hi29 lo31 hi31 lo33 hi33 lo36 hi36 lo38 hi38 (outPtr + 16#64 + BitVec.ofNat 64 j) =
      some ((IsaWitness.Release.Export.SvebM1b.pair16 lo36 hi36).extractLsb' (8 * j) 8)) ∧
    (∀ j < 16, b3_V_38 base g sp fl V lo26 hi26 d27 lo28 hi28 lo29 hi29 lo31 hi31 lo33 hi33 lo36 hi36 lo38 hi38 (outPtr + 32#64 + BitVec.ofNat 64 j) =
      some ((IsaWitness.Release.Export.SvebM1b.pair16 lo26 hi26).extractLsb' (8 * j) 8)) ∧
    (∀ j < 8, b3_V_38 base g sp fl V lo26 hi26 d27 lo28 hi28 lo29 hi29 lo31 hi31 lo33 hi33 lo36 hi36 lo38 hi38 (outPtr + 48#64 + BitVec.ofNat 64 j) =
      some (lo31.extractLsb' (8 * j) 8)) ∧
    (∀ j < 16, b3_V_38 base g sp fl V lo26 hi26 d27 lo28 hi28 lo29 hi29 lo31 hi31 lo33 hi33 lo36 hi36 lo38 hi38 (outPtr + 56#64 + BitVec.ofNat 64 j) =
      some ((IsaWitness.Release.Export.SvebM1b.pair16 hi31 (d27.cast (by decide))).extractLsb' (8 * j) 8)) := by
  have hr := ts_b3_regs base sp g fl V lo26 hi26 d27 lo28 hi28 lo29 hi29 lo31 hi31 lo33 hi33 lo36 hi36 lo38 hi38 outPtr hg19
  generalize hg30 : b3_g_30 base g sp fl V lo26 hi26 d27 lo28 hi28 lo29 hi29 lo31 hi31 lo33 hi33 lo36 hi36 lo38 hi38 = g30
  generalize hg32 : b3_g_32 base g sp fl V lo26 hi26 d27 lo28 hi28 lo29 hi29 lo31 hi31 lo33 hi33 lo36 hi36 lo38 hi38 = g32
  generalize hg34 : b3_g_34 base g sp fl V lo26 hi26 d27 lo28 hi28 lo29 hi29 lo31 hi31 lo33 hi33 lo36 hi36 lo38 hi38 = g34
  generalize hg37 : b3_g_37 base g sp fl V lo26 hi26 d27 lo28 hi28 lo29 hi29 lo31 hi31 lo33 hi33 lo36 hi36 lo38 hi38 = g37
  rw [hg30, hg32, hg34, hg37] at hr
  have hb30 : baseOf g30 sp 19#5 = outPtr := by rw [baseOf_gpr _ _ 19#5 (by decide)]; exact hr.1
  have hb32 : baseOf g32 sp 19#5 = outPtr := by rw [baseOf_gpr _ _ 19#5 (by decide)]; exact hr.2.2.2.1
  have hb34 : baseOf g34 sp 19#5 = outPtr := by rw [baseOf_gpr _ _ 19#5 (by decide)]; exact hr.2.2.2.2.2.1
  have hb37 : baseOf g37 sp 19#5 = outPtr := by rw [baseOf_gpr _ _ 19#5 (by decide)]; exact hr.2.2.2.2.2.2.2.2.2.2.1
  have hsub : ∀ {o l : Nat}, o + l ≤ 72 → ∀ q, InRange (outPtr + BitVec.ofNat 64 o) l q → InRange outPtr 72 q :=
    fun ho _ h => inRange_sub ho h
  have hD : ∀ {o1 l1 o2 l2 : Nat}, o1 + l1 ≤ 72 → o2 + l2 ≤ 72 → (o1 + l1 ≤ o2 ∨ o2 + l2 ≤ o1) →
      DisjointRange (outPtr + BitVec.ofNat 64 o1) l1 (outPtr + BitVec.ofNat 64 o2) l2 :=
    fun h1 h2 hsep => range_sub_disj hoLow h1 h2 hsep
  have h31_out : ∀ q, ¬ InRange outPtr 72 q → b3_V_31 base g sp fl V lo26 hi26 d27 lo28 hi28 lo29 hi29 lo31 hi31 lo33 hi33 lo36 hi36 lo38 hi38 q = V q := by
    intro q hq; unfold b3_V_31; rw [hg30, hb30, ts_b3_stp30]; exact patch_outside (fun h => hq (hsub (o := 32) (l := 16) (by omega) q h))
  have h33_out : ∀ q, ¬ InRange outPtr 72 q → b3_V_33 base g sp fl V lo26 hi26 d27 lo28 hi28 lo29 hi29 lo31 hi31 lo33 hi33 lo36 hi36 lo38 hi38 q = V q := by
    intro q hq; unfold b3_V_33; rw [hg32, hb32, ts_b3_str32, ts_b3_db32, patch_outside (fun h => hq (hsub (o := 48) (l := 8) (by omega) q h))]; exact h31_out q hq
  have h35_out : ∀ q, ¬ InRange outPtr 72 q → b3_V_35 base g sp fl V lo26 hi26 d27 lo28 hi28 lo29 hi29 lo31 hi31 lo33 hi33 lo36 hi36 lo38 hi38 q = V q := by
    intro q hq; unfold b3_V_35; rw [hg34, hb34, ts_b3_stp34, patch_outside (fun h => hq (hsub (o := 56) (l := 16) (by omega) q h))]; exact h33_out q hq
  have h36_out : ∀ q, ¬ InRange outPtr 72 q → b3_V_36 base g sp fl V lo26 hi26 d27 lo28 hi28 lo29 hi29 lo31 hi31 lo33 hi33 lo36 hi36 lo38 hi38 q = V q := by
    intro q hq; unfold b3_V_36; rw [hg34, hb34, ts_b3_stp35, patch_outside (fun h => hq (hsub (o := 0) (l := 16) (by omega) q h))]; exact h35_out q hq
  have h38_out : ∀ q, ¬ InRange outPtr 72 q → b3_V_38 base g sp fl V lo26 hi26 d27 lo28 hi28 lo29 hi29 lo31 hi31 lo33 hi33 lo36 hi36 lo38 hi38 q = V q := by
    intro q hq; unfold b3_V_38; rw [hg37, hb37, ts_b3_stp37, patch_outside (fun h => hq (hsub (o := 16) (l := 16) (by omega) q h))]; exact h36_out q hq
  have h38 : ∀ q, b3_V_38 base g sp fl V lo26 hi26 d27 lo28 hi28 lo29 hi29 lo31 hi31 lo33 hi33 lo36 hi36 lo38 hi38 q =
      patch (patch (patch (patch (patch V
        (outPtr + 32#64) 16 (fun j => (IsaWitness.Release.Export.SvebM1b.pair16 lo26 hi26).extractLsb' (8 * j) 8))
        (outPtr + 48#64)  8 (fun j => lo31.extractLsb' (8 * j) 8))
        (outPtr + 56#64) 16 (fun j => (IsaWitness.Release.Export.SvebM1b.pair16 hi31 (d27.cast (by decide))).extractLsb' (8 * j) 8))
        (outPtr + 0#64)  16 (fun j => (IsaWitness.Release.Export.SvebM1b.pair16 lo33 hi33).extractLsb' (8 * j) 8))
        (outPtr + 16#64) 16 (fun j => (IsaWitness.Release.Export.SvebM1b.pair16 lo36 hi36).extractLsb' (8 * j) 8) q := by
    intro q
    unfold b3_V_38 b3_V_36 b3_V_35 b3_V_33 b3_V_31
    have hstr32 : ∀ j, (Sail.BitVec.castWidth (m := IsaWitness.Forms.Impl.LdstKit.dbytes (LoadStore.StrImmU.dsz (⟨1, 6, 19, 8⟩)) * 8)
        (IsaWitness.Forms.Impl.LdstKit.storeData (LoadStore.StrImmU.dsz (⟨1, 6, 19, 8⟩)) 8#5 (IsaWitness.Release.Export.KitL1.onGpr g32))).extractLsb' (8 * j) 8 =
        lo31.extractLsb' (8 * j) 8 := by
      intro j; rw [strU64_byte ⟨1, 6, 19, 8⟩ (by decide) 8#5 g32 (by decide) j]
      have e32_8 : g32[(8#5).toNat] = lo31 := hr.2.2.2.2.1; rw [e32_8]
    simp only [hg37, hg34, hg32, hg30, hb37, hb34, hb32, hb30,
               ts_b3_stp37, ts_b3_stp35, ts_b3_stp34, ts_b3_str32, ts_b3_db32, hstr32, ts_b3_stp30,
               fun g => storeData_64_onGpr g 8#5 (by decide),
               fun g => storeData_64_onGpr g 9#5 (by decide),
               fun g => storeData_64_onGpr g 10#5 (by decide),
               fun g => storeData_64_onGpr g 11#5 (by decide), stpLE_eq_pair16]
    have e30_9  : g30[(9#5).toNat]  = lo26 := hr.2.1
    have e30_10 : g30[(10#5).toNat] = hi26 := hr.2.2.1
    have e34_9  : g34[(9#5).toNat]  = hi31 := hr.2.2.2.2.2.2.1
    have e34_11 : g34[(11#5).toNat] = d27.cast (by decide) := hr.2.2.2.2.2.2.2.1
    have e34_10 : g34[(10#5).toNat] = lo33 := hr.2.2.2.2.2.2.2.2.1
    have e34_8  : g34[(8#5).toNat]  = hi33 := hr.2.2.2.2.2.2.2.2.2.1
    have e37_9  : g37[(9#5).toNat]  = lo36 := hr.2.2.2.2.2.2.2.2.2.2.2.1
    have e37_8  : g37[(8#5).toNat]  = hi36 := hr.2.2.2.2.2.2.2.2.2.2.2.2.1
    simp only [e30_9, e30_10, e34_9, e34_11, e34_10, e34_8, e37_9, e37_8]; rfl
  refine ⟨h31_out, h33_out, h36_out, h38_out, ?_, ?_, ?_, ?_, ?_⟩
  · intro j hj; rw [h38]
    have hin : InRange (outPtr + BitVec.ofNat 64 0) 16 (outPtr + BitVec.ofNat 64 j) := ⟨j, hj, by rw [BitVec.add_zero]⟩
    rw [patch_outside (fun h => hD (o1 := 16) (l1 := 16) (o2 := 0) (l2 := 16) (by omega) (by omega) (by omega) _ h hin),
        BitVec.add_zero, patch_inside hj (by decide)]
  · intro j hj; rw [h38, patch_inside hj (by decide)]
  · intro j hj; rw [h38]
    have hin : InRange (outPtr + BitVec.ofNat 64 32) 16 (outPtr + 32#64 + BitVec.ofNat 64 j) := ⟨j, hj, rfl⟩
    rw [patch_outside (fun h => hD (o1 := 16) (l1 := 16) (o2 := 32) (l2 := 16) (by omega) (by omega) (by omega) _ h hin),
        patch_outside (fun h => hD (o1 := 0) (l1 := 16) (o2 := 32) (l2 := 16) (by omega) (by omega) (by omega) _ h hin),
        patch_outside (fun h => hD (o1 := 56) (l1 := 16) (o2 := 32) (l2 := 16) (by omega) (by omega) (by omega) _ h hin),
        patch_outside (fun h => hD (o1 := 48) (l1 := 8) (o2 := 32) (l2 := 16) (by omega) (by omega) (by omega) _ h hin),
        patch_inside hj (by decide)]
  · intro j hj; rw [h38]
    have hin : InRange (outPtr + BitVec.ofNat 64 48) 8 (outPtr + 48#64 + BitVec.ofNat 64 j) := ⟨j, hj, rfl⟩
    rw [patch_outside (fun h => hD (o1 := 16) (l1 := 16) (o2 := 48) (l2 := 8) (by omega) (by omega) (by omega) _ h hin),
        patch_outside (fun h => hD (o1 := 0) (l1 := 16) (o2 := 48) (l2 := 8) (by omega) (by omega) (by omega) _ h hin),
        patch_outside (fun h => hD (o1 := 56) (l1 := 16) (o2 := 48) (l2 := 8) (by omega) (by omega) (by omega) _ h hin),
        patch_inside hj (by decide)]
  · intro j hj; rw [h38]
    have hin : InRange (outPtr + BitVec.ofNat 64 56) 16 (outPtr + 56#64 + BitVec.ofNat 64 j) := ⟨j, hj, rfl⟩
    rw [patch_outside (fun h => hD (o1 := 16) (l1 := 16) (o2 := 56) (l2 := 16) (by omega) (by omega) (by omega) _ h hin),
        patch_outside (fun h => hD (o1 := 0) (l1 := 16) (o2 := 56) (l2 := 16) (by omega) (by omega) (by omega) _ h hin),
        patch_inside hj (by decide)]

set_option maxHeartbeats 2500000 in
private theorem ts_b3_ret_summary {E : Env} (good : E.Safe) (det : CodeDet E.code)
    {base tblPtr outPtr idx retPC : BitVec 64} {tbl : Nat → GeVal}
    {geCmovStack : Nat} {geCmovPre : BitVec 64 → BitVec 64 → State → Prop}
    (hCode : CodeAt E base) (hRetCode : E.code (pcAt base 40) 0xd65f03c0#32) (s₀ s : State) (res : GeVal)
    (hPre : TableSelectPre E base tblPtr tbl geCmovStack geCmovPre outPtr s₀)
    (hg30 : gprAt s₀ 30 = retPC)
    (hSt : TsState s₀ tblPtr outPtr idx tbl 15 s)
    (hRes : GeMemAt s (s₀.regs.SP_EL0 - 120#64) res) :
    Contract E (pcAt base 26) retPC (fun s' => s' = s)
      (fun t =>
        GeMemAt t outPtr res ∧
        CalleeSavedEq s₀ t ∧
        MemAgreeOn (fun q => Untagged q ∧ ¬ InRange outPtr 72 q) s t) := by
  intro s' hAt heq; subst s'
  let g0 := s₀.regs.gpr; let sp0 := s₀.regs.SP_EL0
  let g := s.regs.gpr; let V := el0ReadByte? (seeReset s)
  have hS : atState s₀ g (sp0 - 128#64) none V s := by rw [← hSt.sp]; exact atState_of_walk hSt.walk
  have hg19 : g[19] = outPtr := by rw [← gprAt_eq_getElem (by decide)]; exact hSt.x19
  have hspGe : 128 ≤ sp0.toNat := hPre.spGe128
  have hspLow : sp0.toNat ≤ 2 ^ 55 := hPre.spLow
  have hsub128 : (sp0 - 128#64).toNat = sp0.toNat - 128 := sp_sub_toNat hspGe
  let dInf : BitVec (IsaWitness.Forms.Impl.LdstKit.dbytes (LoadStore.LdrImmU.dsz (⟨1, 9, 31, 11⟩)) * 8) :=
    res.inf.cast (by decide)
  have hr := ts_b3_regs base (sp0 - 128#64) g none V
    res.y.d0 res.y.d1 dInf g0[22] g0[21] g0[29] g0[30] res.y.d2 res.y.d3 res.x.d0 res.x.d1 res.x.d2 res.x.d3 g0[20] g0[19] outPtr hg19
  have hm := ts_b3_mem base (sp0 - 128#64) g none V
    res.y.d0 res.y.d1 dInf g0[22] g0[21] g0[29] g0[30] res.y.d2 res.y.d3 res.x.d0 res.x.d1 res.x.d2 res.x.d3 g0[20] g0[19] outPtr hg19 hPre.outLow
  have hb30 : baseOf (b3_g_30 base g (sp0 - 128#64) none V res.y.d0 res.y.d1 dInf g0[22] g0[21] g0[29] g0[30] res.y.d2 res.y.d3 res.x.d0 res.x.d1 res.x.d2 res.x.d3 g0[20] g0[19]) (sp0 - 128#64) 19#5 = outPtr := by
    rw [baseOf_gpr _ _ 19#5 (by decide)]; exact hr.1
  have hb32 : baseOf (b3_g_32 base g (sp0 - 128#64) none V res.y.d0 res.y.d1 dInf g0[22] g0[21] g0[29] g0[30] res.y.d2 res.y.d3 res.x.d0 res.x.d1 res.x.d2 res.x.d3 g0[20] g0[19]) (sp0 - 128#64) 19#5 = outPtr := by
    rw [baseOf_gpr _ _ 19#5 (by decide)]; exact hr.2.2.2.1
  have hb34 : baseOf (b3_g_34 base g (sp0 - 128#64) none V res.y.d0 res.y.d1 dInf g0[22] g0[21] g0[29] g0[30] res.y.d2 res.y.d3 res.x.d0 res.x.d1 res.x.d2 res.x.d3 g0[20] g0[19]) (sp0 - 128#64) 19#5 = outPtr := by
    rw [baseOf_gpr _ _ 19#5 (by decide)]; exact hr.2.2.2.2.2.1
  have hb37 : baseOf (b3_g_37 base g (sp0 - 128#64) none V res.y.d0 res.y.d1 dInf g0[22] g0[21] g0[29] g0[30] res.y.d2 res.y.d3 res.x.d0 res.x.d1 res.x.d2 res.x.d3 g0[20] g0[19]) (sp0 - 128#64) 19#5 = outPtr := by
    rw [baseOf_gpr _ _ 19#5 (by decide)]; exact hr.2.2.2.2.2.2.2.2.2.2.1
  have hxP := pair16_of_feMemAt hRes.1
  have hyP := pair16_of_feMemAt hRes.2.1
  have hNormAt : ∀ (off len : Nat), off + len ≤ 128 → ∀ j < len,
      IsaWitness.Release.Export.ReadReadyView.NormalLeaf (seeReset s₀) (sp0 - 128#64 + BitVec.ofNat 64 off + BitVec.ofNat 64 j) := by
    intro off len ho j hj; rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact hPre.frameNormal (off + j) (by omega)
  have hLowAt : ∀ (off len : Nat), off + len ≤ 128 → (sp0 - 128#64 + BitVec.ofNat 64 off).toNat + len ≤ 2 ^ 55 := by
    intro off len ho; rw [BitVec.toNat_add, BitVec.toNat_ofNat, hsub128, Nat.mod_eq_of_lt (by omega)]; omega
  have hNotO : ∀ (off len : Nat), off + len ≤ 128 → ∀ j < len,
      ¬ InRange outPtr 72 (sp0 - 128#64 + BitVec.ofNat 64 off + BitVec.ofNat 64 j) := by
    intro off len ho j hj hr'
    exact hPre.outDisjFrame _ hr' ⟨off + j, by omega, by rw [BitVec.add_assoc, BitVec.ofNat_add]⟩
  have hsp_al : stackOK (sp0 - 128#64) 31#5 := fun _ => hPre.sp128Align
  have hOk3 : Block3Ok E s₀ base g (sp0 - 128#64) none V
      res.y.d0 res.y.d1 dInf g0[22] g0[21] g0[29] g0[30] res.y.d2 res.y.d3 res.x.d0 res.x.d1 res.x.d2 res.x.d3 g0[20] g0[19] := by
    refine ⟨?_, hsp_al, ?_, ?_, hsp_al, ?_, hsp_al, ?_, hsp_al, ?_, ?_, ?_, hsp_al, ?_, ?_, ?_, hsp_al, ?_, ?_, ?_, ?_, ?_, hsp_al, ?_, ?_, ?_, hsp_al⟩
    · rw [baseOf_sp, ts_b3_ldp26]
      refine ⟨fun j hj => ?_, hNormAt 40 16 (by omega), hLowAt 40 16 (by omega)⟩
      dsimp only [V]; rw [el0ReadByte_seeReset, ← ts_acc_32]; exact hyP.1 j hj
    · rw [baseOf_sp, ts_b3_ldr27]
      refine ⟨fun j hj => ?_, hNormAt 72 8 (by omega), hLowAt 72 8 (by omega)⟩
      dsimp only [V]; rw [el0ReadByte_seeReset, ← ts_acc_64]; exact hRes.2.2 j hj
    · rw [baseOf_sp, ts_b3_ldr27, ts_b3_db27]; exact hPre.wrInf.2
    · rw [baseOf_sp, ts_b3_ldp28]
      refine ⟨fun j hj => ?_, hNormAt 96 16 (by omega), hLowAt 96 16 (by omega)⟩
      dsimp only [V]; rw [el0ReadByte_seeReset, ts_sp_add96]
      have h := hSt.frame.2.1 j hj; rw [gprAt_eq_getElem (by decide), gprAt_eq_getElem (by decide)] at h; exact h
    · rw [baseOf_sp, ts_b3_ldp29]
      refine ⟨fun j hj => ?_, hNormAt 80 16 (by omega), hLowAt 80 16 (by omega)⟩
      dsimp only [V]; rw [el0ReadByte_seeReset, ts_sp_add80]
      have h := hSt.frame.1 j hj; rw [gprAt_eq_getElem (by decide), gprAt_eq_getElem (by decide)] at h; exact h
    · rw [hb30, ts_b3_stp30]; exact (hPre.outWr16 32 (by decide)).1
    · rw [hb30, ts_b3_stp30]; exact (hPre.outWr16 32 (by decide)).2
    · rw [baseOf_sp, ts_b3_ldp31]
      refine ⟨fun j hj => ?_, hNormAt 56 16 (by omega), hLowAt 56 16 (by omega)⟩
      rw [hm.1 _ (hNotO 56 16 (by omega) j hj)]; dsimp only [V]; rw [el0ReadByte_seeReset, ← ts_acc_48, ← ts_out_32_16]; exact hyP.2 j hj
    · rw [hb32, ts_b3_str32, ts_b3_db32]; exact hPre.outWr8.1
    · rw [hb32, ts_b3_str32, ts_b3_db32]; exact hPre.outWr8.2
    · rw [baseOf_sp, ts_b3_ldp33]
      refine ⟨fun j hj => ?_, hNormAt 8 16 (by omega), hLowAt 8 16 (by omega)⟩
      rw [hm.2.1 _ (hNotO 8 16 (by omega) j hj)]; dsimp only [V]; rw [el0ReadByte_seeReset, ← ts_acc_0]; exact hxP.1 j hj
    · rw [hb34, ts_b3_stp34]; exact (hPre.outWr16 56 (by decide)).1
    · rw [hb34, ts_b3_stp34]; exact (hPre.outWr16 56 (by decide)).2
    · rw [hb34, ts_b3_stp35]; exact (hPre.outWr16 0 (by decide)).1
    · rw [hb34, ts_b3_stp35]; exact (hPre.outWr16 0 (by decide)).2
    · rw [baseOf_sp, ts_b3_ldp36]
      refine ⟨fun j hj => ?_, hNormAt 24 16 (by omega), hLowAt 24 16 (by omega)⟩
      rw [hm.2.2.1 _ (hNotO 24 16 (by omega) j hj)]; dsimp only [V]; rw [el0ReadByte_seeReset, ← ts_acc_16]; exact hxP.2 j hj
    · rw [hb37, ts_b3_stp37]; exact (hPre.outWr16 16 (by decide)).1
    · rw [hb37, ts_b3_stp37]; exact (hPre.outWr16 16 (by decide)).2
    · rw [baseOf_sp, ts_b3_ldp38]
      refine ⟨fun j hj => ?_, hNormAt 112 16 (by omega), hLowAt 112 16 (by omega)⟩
      rw [hm.2.2.2.1 _ (hNotO 112 16 (by omega) j hj)]; dsimp only [V]; rw [el0ReadByte_seeReset, ts_sp_add112]
      have h := hSt.frame.2.2 j hj; rw [gprAt_eq_getElem (by decide), gprAt_eq_getElem (by decide)] at h; exact h
  obtain ⟨n3, s1, r3, hAt1, hSt1⟩ :=
    block3 E good det s₀ base g (sp0 - 128#64) none V
      res.y.d0 res.y.d1 dInf g0[22] g0[21] g0[29] g0[30] res.y.d2 res.y.d3 res.x.d0 res.x.d1 res.x.d2 res.x.d3 g0[20] g0[19] hCode hOk3 s hAt hS
  dsimp only [atSnap, block3_out] at hSt1
  obtain ⟨retW, hRetMem⟩ := hPre.retMapped
  rw [hg30] at hRetMem
  have hlr : (b3_g_39 base g (sp0 - 128#64) none V res.y.d0 res.y.d1 dInf g0[22] g0[21] g0[29] g0[30] res.y.d2 res.y.d3 res.x.d0 res.x.d1 res.x.d2 res.x.d3 g0[20] g0[19])[30] = retPC := by
    rw [hr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, ← gprAt_eq_getElem (by decide)]; exact hg30
  have cRet := stepRetSnap good det hRetCode hRetMem hlr
    (s₀ := s₀)
    (g := b3_g_39 base g (sp0 - 128#64) none V res.y.d0 res.y.d1 dInf g0[22] g0[21] g0[29] g0[30] res.y.d2 res.y.d3 res.x.d0 res.x.d1 res.x.d2 res.x.d3 g0[20] g0[19])
    (sp := b3_sp_40 base g (sp0 - 128#64) none V res.y.d0 res.y.d1 dInf g0[22] g0[21] g0[29] g0[30] res.y.d2 res.y.d3 res.x.d0 res.x.d1 res.x.d2 res.x.d3 g0[20] g0[19])
    (fl := none)
    (V := b3_V_38 base g (sp0 - 128#64) none V res.y.d0 res.y.d1 dInf g0[22] g0[21] g0[29] g0[30] res.y.d2 res.y.d3 res.x.d0 res.x.d1 res.x.d2 res.x.d3 g0[20] g0[19])
  obtain ⟨nret, t, rret, hAtRet, hStRet⟩ := cRet s1 hAt1 hSt1
  have hUntO : ∀ {off len : Nat}, off + len ≤ 72 → ∀ j < len, Untagged (outPtr + BitVec.ofNat 64 off + BitVec.ofNat 64 j) :=
    fun {off len} ho j hj => untagged_of_inRange hPre.outLow ⟨off + j, by omega, by rw [BitVec.add_assoc, BitVec.ofNat_add]⟩
  refine ⟨n3 + nret, t, r3.append rret, hAtRet, ⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩
  · refine feMemAt_of_pair16 (fun j hj => ?_) (fun j hj => ?_)
    · have hu := hUntO (off := 0) (len := 16) (by omega) j hj; rw [BitVec.add_zero] at hu
      rw [el0ReadByte_of_atState hStRet hu]; exact hm.2.2.2.2.1 j hj
    · rw [el0ReadByte_of_atState hStRet (hUntO (off := 16) (len := 16) (by omega) j hj)]; exact hm.2.2.2.2.2.1 j hj
  · refine ⟨?_, ?_, ?_, ?_⟩
    · intro j hj
      rw [el0ReadByte_of_atState hStRet (hUntO (off := 32) (len := 16) (by omega) j (by omega)),
          hm.2.2.2.2.2.2.1 j (by omega), pair16_extract_lo _ _ hj]
    · intro j hj
      have hu : Untagged (outPtr + 32#64 + 8#64 + BitVec.ofNat 64 j) := by
        rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact hUntO (off := 32) (len := 16) (by omega) (8 + j) (by omega)
      rw [el0ReadByte_of_atState hStRet hu, BitVec.add_assoc, ← BitVec.ofNat_add,
          hm.2.2.2.2.2.2.1 (8 + j) (by omega), pair16_extract_hi _ _ hj]
    · intro j hj
      rw [ts_out_32_16, el0ReadByte_of_atState hStRet (hUntO (off := 48) (len := 8) (by omega) j hj)]
      exact hm.2.2.2.2.2.2.2.1 j hj
    · intro j hj
      rw [ts_out_32_24, el0ReadByte_of_atState hStRet (hUntO (off := 56) (len := 16) (by omega) j (by omega)),
          hm.2.2.2.2.2.2.2.2 j (by omega), pair16_extract_lo _ _ hj]
  · intro j hj
    have hu : Untagged (outPtr + 64#64 + BitVec.ofNat 64 j) := by
      rw [← ts_out_56_8, BitVec.add_assoc, ← BitVec.ofNat_add]; exact hUntO (off := 56) (len := 16) (by omega) (8 + j) (by omega)
    rw [el0ReadByte_of_atState hStRet hu, ← ts_out_56_8, BitVec.add_assoc, ← BitVec.ofNat_add,
        hm.2.2.2.2.2.2.2.2 (8 + j) (by omega), pair16_extract_hi _ _ hj]
    rfl
  · intro i hlo hhi; have hi : i < 31 := by omega
    rw [gprAt_of_atState hStRet hi, gprAt_eq_getElem hi]
    by_cases h19 : i = 19; · subst h19; exact hr.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    by_cases h20 : i = 20; · subst h20; exact hr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    by_cases h21 : i = 21; · subst h21; exact hr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    by_cases h22 : i = 22; · subst h22; exact hr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    by_cases h29 : i = 29; · subst h29; exact hr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    by_cases h30 : i = 30; · subst h30; exact hr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    rw [hr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 i hi (by omega) (by omega), ← gprAt_eq_getElem hi]
    exact (hSt.cs i (by omega) (by omega)).trans (gprAt_eq_getElem hi)
  · rw [hStRet.2.2.1]; unfold b3_sp_40
    rw [addImm_sp_val (pcAt base 39) (sp0 - 128#64) _ 31 128, ts_sp_add128]
  · intro q ⟨hu, hq⟩; rw [el0ReadByte_of_atState hStRet hu, hm.2.2.2.1 q hq, el0ReadByte_of_atState hS hu]

/-! ## Main Theorem: `ct_table_select_contract` -/

/-- Binary→math functional correctness of `ct_table_select` (41 words):
selects `tbl idx.toNat` in constant time for any `idx.toNat < 16`, preserving all
callee-saved registers and all untagged memory outside `outPtr` (72B) and
`128 + geCmovStack` stack scratch. -/
theorem ct_table_select_contract {E : Env} (good : E.Safe) (det : CodeDet E.code)
    {base tblPtr geCmovPC : BitVec 64} {tbl : Nat → GeVal}
    {geCmovStack : Nat} {geCmovPre : BitVec 64 → BitVec 64 → State → Prop}
    (hCode : CodeAt E base) (hRetCode : E.code (pcAt base 40) 0xd65f03c0#32)
    (bl21 : BlSite E (pcAt base 21) geCmovPC)
    (hCmov : GeCmovCalleeContract E geCmovPC geCmovStack geCmovPre) :
    ∀ (s₀ : State) (retPC outPtr idx : BitVec 64) (P : BitVec 64 → Prop),
      idx.toNat < 16 →
      (∀ va, P va → Untagged va) →
      (∀ va, P va → ¬ InRange outPtr 72 va) →
      (∀ va, P va → ¬ InStackScratch s₀.regs.SP_EL0 (128 + geCmovStack) va) →
      Contract E (pcAt base 0) retPC
        (fun s =>
          s = s₀ ∧
          TableSelectPre E base tblPtr tbl geCmovStack geCmovPre outPtr s ∧
          gprAt s 0 = outPtr ∧ gprAt s 1 = idx ∧ gprAt s 30 = retPC)
        (fun t =>
          GeMemAt t outPtr (tbl idx.toNat) ∧
          CalleeSavedEq s₀ t ∧
          MemAgreeOn P s₀ t) := by
  intro s₀ retPC outPtr idx P hidx hP_unt hP_out hP_scr s hAt ⟨heq, hPre, hg0, hg1, hg30⟩
  subst s
  obtain ⟨n0, s1, r0, hAt1, hSt1, hAg0⟩ := ts_b0_summary good det hCode s₀ hPre hg0 hg1 s₀ hAt rfl
  obtain ⟨nl, s2, rl, hAt2, hSt2, hAgL⟩ :=
    ts_loop_run good det hCode bl21 hCmov s₀ hidx hPre 15 0 rfl (by omega) s1 hSt1 s1 hAt1 rfl
  have hRes2 : GeMemAt s2 (s₀.regs.SP_EL0 - 120#64) (tbl idx.toNat) := by
    have hle : idx.toNat ≤ 15 := by omega
    simpa [hle] using hSt2.acc
  obtain ⟨n3, t, r3, hAtRet, hGeOut, hCS, hAg3⟩ :=
    ts_b3_ret_summary good det hCode hRetCode s₀ s2 (tbl idx.toNat) hPre hg30 hSt2 hRes2 s2 hAt2 rfl
  refine ⟨n0 + nl + n3, t, (r0.append rl).append r3, hAtRet, hGeOut, hCS, ?_⟩
  intro q hq
  have hu := hP_unt q hq
  have hns := hP_scr q hq
  exact (hAg3 q ⟨hu, hP_out q hq⟩).trans
    ((hAgL q ⟨hu, hns⟩).trans (hAg0 q ⟨hu, fun h => hns (hPre.stackSplit q h)⟩))

end CertiFFI.Programs.Signer.Function.CTKernel.EC
end
