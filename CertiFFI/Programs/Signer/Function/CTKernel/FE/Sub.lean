/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.CTKernel.FE.Spec
public import CertiFFI.Programs.Signer.Function.CTKernel.FE.ClangBridge
public import CertiFFI.Programs.Signer.Function.CTKernel.FE.Step
public import CertiFFI.Programs.Signer.Function.CTKernel.Gen.CtFeSubBlocks

/-! Binary-to-math functional correctness contract for `ct_fe_sub` (40w straight-line,
1 `bl` call to `ct_fe_norm`, 16B stack frame `[sp1, sp1 + 16)`). Joins generated
`CtFeSubBlocks.{block0, block1}` with `FE.ClangBridge.sub_clang_eq` and `FE.Spec.feSub`
via an abstract `ct_fe_norm` callee contract (`SubNormCalleeContract`). -/

open IsaWitness.Release.Export.SvebM1b (pair16)
open IsaWitness.Release.Export.Walk.Site (el0ReadByte_seeReset)
open IsaWitness.Release.Export.KitMem (InFoot Untagged)
@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Function.CTKernel.FE
open CertiFFI.Math.Limbs4
open CertiFFI.Math.PseudoMersenne256
open CertiFFI.Card.Walk
open CertiFFI.Card.Walk.Region
open CertiFFI.Card.Walk.OpStep
open CertiFFI.Card.Rules.Release.Export
open CertiFFI.Card.Rules.Release.Export.KitMem
open CertiFFI.Card.Rules.Release.Export.SvebM1b
open IsaWitness.Release.Export.Walk.Site (el0ReadByte_seeReset)
open CertiFFI.Programs.Signer.Function.CTKernel.Gen.CtFeSub
open CertiFFI.Programs.Signer.Function.CTKernel.Gen.CtFeSubBlocks
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Translate IsaWitness.Std.UserView
open IsaWitness.Forms.Impl
open IsaWitness.Forms.Impl.Forms
open IsaWitness.Forms.Impl.Forms.LoadStore
open IsaWitness.Release.Export.ReadReadyView (NormalLeaf)
open Sail ArmFull ArmFull.Functions
set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 4000000
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.step_StepFacts

/-! ### 1. Pure `patch` / `ReadOK` / `WriteNormalOK` helpers -/

private theorem sub_patch_hit {V : Bytes} {a : BitVec 64} {n j : Nat} {f : Nat → BitVec 8}
    (hj : j < n) (hn : n < 2 ^ 64) :
    patch V a n f (a + BitVec.ofNat 64 j) = some (f j) := by
  unfold patch
  have hsub : (a + BitVec.ofNat 64 j - a).toNat = j := by
    have heq : a + BitVec.ofNat 64 j - a = BitVec.ofNat 64 j := by bv_omega
    rw [heq, BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (by omega)
  simp [hsub, hj]

private theorem sub_patch_miss {V : Bytes} {a q : BitVec 64} {n : Nat} {f : Nat → BitVec 8}
    (hnot : ¬ InFoot a n q) :
    patch V a n f q = V q := by
  unfold patch
  split
  · rename_i hlt
    exfalso
    apply hnot
    refine ⟨(q - a).toNat, hlt, ?_⟩
    have hq : a + BitVec.ofNat 64 (q - a).toNat = q := by
      rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
      bv_omega
    rw [hq]; rfl
  · rfl

private theorem sub_pair16_extract_lo (lo hi : BitVec 64) {j : Nat} (hj : j < 8) :
    (pair16 lo hi).extractLsb' (8 * j) 8 = lo.extractLsb' (8 * j) 8 :=
  stpLE_extractLsb_lo lo hi hj

private theorem sub_pair16_extract_hi (lo hi : BitVec 64) {j : Nat} (hj : 8 ≤ j) (hj16 : j < 16) :
    (pair16 lo hi).extractLsb' (8 * j) 8 = hi.extractLsb' (8 * (j - 8)) 8 := by
  have h1 := stpLE_extractLsb_hi lo hi (j := j - 8) (by omega)
  have h2 : 8 * (8 + (j - 8)) = 8 * j := by omega
  rw [← h2]; exact h1

private theorem sub_readOK_pair {s₀ : State} {V : Bytes} {b lo hi : BitVec 64}
    (hlo : ∀ j < 8, V (b + BitVec.ofNat 64 j) = some (lo.extractLsb' (8 * j) 8))
    (hhi : ∀ j < 8, V (b + 8#64 + BitVec.ofNat 64 j) = some (hi.extractLsb' (8 * j) 8))
    (hnorm : ∀ j < 16, NormalLeaf (seeReset s₀) (b + BitVec.ofNat 64 j))
    (hlow : b.toNat + 16 ≤ 2 ^ 55) :
    ReadOK s₀ V b 16 (pair16 lo hi) where
  bytes := fun j hj => by
    by_cases hj8 : j < 8
    · rw [sub_pair16_extract_lo lo hi hj8]
      exact hlo j hj8
    · rw [sub_pair16_extract_hi lo hi (by omega) hj]
      have haddr : b + BitVec.ofNat 64 j = b + 8#64 + BitVec.ofNat 64 (j - 8) := by
        rw [BitVec.add_assoc]; congr 1
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
      rw [haddr]
      exact hhi (j - 8) (by omega)
  normal := hnorm
  low := hlow

private theorem sub_stpPre_off (sp1 : BitVec 64) :
    sp1 + 16#64 + StpPre.offset ⟨1, 126, 30, 31, 29⟩ = sp1 := by
  rw [BitVec.add_assoc]
  have hz : (16#64 : BitVec 64) + StpPre.offset ⟨1, 126, 30, 31, 29⟩ = 0#64 := by decide
  rw [hz, BitVec.add_zero]

private theorem sub_ldpPost_off (sp1 : BitVec 64) :
    sp1 + LdpPost.offset ⟨1, 2, 30, 31, 29⟩ = sp1 + 16#64 := rfl

private theorem sub_off_add (p : BitVec 64) (off j : Nat) :
    p + BitVec.ofNat 64 off + BitVec.ofNat 64 j = p + BitVec.ofNat 64 (off + j) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

private theorem sub_off_add2 (p : BitVec 64) (a b j : Nat) :
    p + BitVec.ofNat 64 a + BitVec.ofNat 64 b + BitVec.ofNat 64 j =
      p + BitVec.ofNat 64 (a + b) + BitVec.ofNat 64 j := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

private theorem sub_pcAt_succ (base : BitVec 64) (i : Nat) :
    pcAt base i + 4#64 = pcAt base (i + 1) := by
  unfold pcAt
  rw [BitVec.add_assoc]; congr 1
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega

/-! ### 2. Pure algebraic evaluation of `CtFeSubBlocks.block0` -/

private abbrev subC64 : BitVec 64 := BitVec.ofNat 64 feC
private abbrev subNegC64 : BitVec 64 := BitVec.ofNat 64 (2 ^ 64 - feC)
private abbrev subAllOnes : BitVec 64 := BitVec.allOnes 64

private abbrev subMask (b : Nat) : BitVec 64 := if b = 0 then 0#64 else subAllOnes

private theorem sub_rd64G_lt (g : Vector (BitVec 64) 31) (r : BitVec 5) (i : Nat)
    (h : r.toNat = i) (hi : i < 31) :
    IsaWitness.Release.Export.KitL1.rd64G r g = g[i] := by
  subst h; simp [IsaWitness.Release.Export.KitL1.rd64G, Nat.ne_of_lt hi, hi]

private theorem sub_set_eq {g : Vector (BitVec 64) 31} {i : Nat} (hi : i < 31) (v : BitVec 64) :
    (g.setIfInBounds i v)[i] = v := by
  simp only [Vector.getElem_setIfInBounds, ↓reduceIte]

private theorem sub_set_ne {g : Vector (BitVec 64) 31} {d i : Nat} (hi : i < 31)
    (hne : i ≠ d) (v : BitVec 64) : (g.setIfInBounds d v)[i] = g[i] := by
  simp only [Vector.getElem_setIfInBounds, ite_eq_right (Ne.symm hne)]

private theorem sub_set_ne_of {g : Vector (BitVec 64) 31} {d i : Nat} (hi : i < 31)
    (hne : i ≠ d) {v w : BitVec 64} (h : g[i] = w) : (g.setIfInBounds d v)[i] = w := by
  rw [sub_set_ne hi hne]; exact h

private theorem sub_subsShift_eq (g : Vector (BitVec 64) 31) (rm rn rd : BitVec 5) :
    let res := AddSubShift.result true true ⟨1, 0, rm, 0, rn, rd⟩ (IsaWitness.Release.Export.KitL1.onGpr g)
    res.1 = (sbb64 (IsaWitness.Release.Export.KitL1.rd64G rn g) (IsaWitness.Release.Export.KitL1.rd64G rm g) 0).1 ∧
    Sail.BitVec.extractLsb res.2 1 1 = BitVec.ofNat 1 (1 - (sbb64 (IsaWitness.Release.Export.KitL1.rd64G rn g) (IsaWitness.Release.Export.KitL1.rd64G rm g) 0).2) := by
  dsimp only
  have hres : AddSubShift.result true true ⟨1, 0, rm, 0, rn, rd⟩ (IsaWitness.Release.Export.KitL1.onGpr g) =
      ArmFull.Functions.AddWithCarry (IsaWitness.Release.Export.KitL1.rd64G rn g) (~~~IsaWitness.Release.Export.KitL1.rd64G rm g) 1#1 := by
    change ArmFull.Functions.AddWithCarry (IsaWitness.Release.Export.KitL1.rd64G rn g)
      (AddSubImm.opnd2 true (IsaWitness.Release.Export.KitL1.rd64G rm g <<< (0 : Nat))) (AddSubImm.cin true) = _
    rw [BitVec.shiftLeft_zero]; rfl
  rw [hres]
  generalize IsaWitness.Release.Export.KitL1.rd64G rn g = x
  generalize IsaWitness.Release.Export.KitL1.rd64G rm g = y
  have h := addWithCarry64_eq_adc64 x (~~~y) 1#1
  have hnot : (~~~y).toNat = 2 ^ 64 - 1 - y.toNat := by
    simp [BitVec.toNat_not]
  have hx := x.isLt; have hy := y.isLt
  constructor
  · rw [h.1]; unfold adc64 sbb64; dsimp only
    apply BitVec.eq_of_toNat_eq
    split <;> (simp only [BitVec.toNat_ofNat, hnot]; omega)
  · rw [h.2]; unfold adc64 sbb64; dsimp only
    congr 1
    split <;> (simp only [BitVec.toNat_ofNat, hnot]; omega)

private theorem sub_sbc_xzr_eq (g : Vector (BitVec 64) 31) (rd : BitVec 5)
    {bw : Nat} (hbw : bw ≤ 1) :
    (carryVal true (AddSubCarry.Sbc.operands ⟨1, 31, 31, rd⟩) g (BitVec.ofNat 1 (1 - bw))).1 =
      subMask bw := by
  have hcv : carryVal true (AddSubCarry.Sbc.operands ⟨1, 31, 31, rd⟩) g (BitVec.ofNat 1 (1 - bw)) =
      ArmFull.Functions.AddWithCarry 0#64 (~~~0#64) (BitVec.ofNat 1 (1 - bw)) := by
    simp [carryVal, AddSubCarry.Sbc.operands, AddSubImm.opnd2, IsaWitness.Release.Export.KitL1.rd64G]
  rw [hcv]
  have hcases : bw = 0 ∨ bw = 1 := by omega
  rcases hcases with rfl | rfl <;> decide

private theorem sub_adc_eq (g : Vector (BitVec 64) 31) (rm rn rd : BitVec 5)
    {c : Nat} (hc : c ≤ 1) :
    (carryVal false (AddSubCarry.Adc.operands ⟨1, rm, rn, rd⟩) g (BitVec.ofNat 1 c)).1 =
      (adc64 (IsaWitness.Release.Export.KitL1.rd64G rn g) (IsaWitness.Release.Export.KitL1.rd64G rm g) c).1 := by
  have hcv : carryVal false (AddSubCarry.Adc.operands ⟨1, rm, rn, rd⟩) g (BitVec.ofNat 1 c) =
      ArmFull.Functions.AddWithCarry (IsaWitness.Release.Export.KitL1.rd64G rn g) (IsaWitness.Release.Export.KitL1.rd64G rm g) (BitVec.ofNat 1 c) := by
    simp [carryVal, AddSubCarry.Adc.operands, AddSubImm.opnd2]
  rw [hcv]
  have h := (addWithCarry64_eq_adc64 (IsaWitness.Release.Export.KitL1.rd64G rn g) (IsaWitness.Release.Export.KitL1.rd64G rm g) (BitVec.ofNat 1 c)).1
  have hcNat : (BitVec.ofNat 1 c).toNat = c := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  simpa only [hcNat] using h

private theorem sub_sbfm_asr63 {g : Vector (BitVec 64) 31} {b : Nat} (hb : b ≤ 1)
    (h9 : g[9] = subMask b) :
    IsaWitness.Release.Export.KitL1.bitfieldG true true (⟨1, 1, 63, 63, 9, 9⟩ : MaskImmediate.Fields)
      ((Bitfield.masks (⟨1, 1, 63, 63, 9, 9⟩ : MaskImmediate.Fields)).get (by decide +kernel)).1
      ((Bitfield.masks (⟨1, 1, 63, 63, 9, 9⟩ : MaskImmediate.Fields)).get (by decide +kernel)).2 g =
    subMask b := by
  have h9' : IsaWitness.Release.Export.KitL1.operandG (LogicalImm.width (⟨1, 1, 63, 63, 9, 9⟩ : MaskImmediate.Fields)) 9 g = subMask b := by
    change BitVec.setWidth 64 (IsaWitness.Release.Export.KitL1.rd64G 9 g) = subMask b
    rw [sub_rd64G_lt g 9 9 (by decide) (by decide), h9]; rfl
  unfold IsaWitness.Release.Export.KitL1.bitfieldG; dsimp only; rw [h9']
  have hcases : b = 0 ∨ b = 1 := by omega
  rcases hcases with rfl | rfl <;> decide +kernel

private theorem sub_movn_976 (g : Vector (BitVec 64) 31) :
    IsaWitness.Release.Export.KitL1.moveWideG .MoveWideOp_N ⟨1, 0, 976, 13⟩ g = ~~~976#64 := by
  change MoveWide.moveResult .MoveWideOp_N 0 976 (IsaWitness.Release.Export.KitL1.rd64G 13 g) = ~~~976#64
  unfold MoveWide.moveResult; dsimp only
  rw [ite_eq_right (by decide : ¬ (MoveWideOp.MoveWideOp_N == MoveWideOp.MoveWideOp_K) = true)]
  decide

private theorem sub_movk_negFeC {g : Vector (BitVec 64) 31} (h13 : g[13] = ~~~976#64) :
    IsaWitness.Release.Export.KitL1.moveWideG .MoveWideOp_K ⟨1, 2, 65534, 13⟩ g = subNegC64 := by
  change MoveWide.moveResult .MoveWideOp_K 2 65534 (IsaWitness.Release.Export.KitL1.rd64G 13 g) = subNegC64
  have hrd : IsaWitness.Release.Export.KitL1.rd64G 13 g = ~~~976#64 := by
    rw [sub_rd64G_lt g 13 13 (by decide) (by decide), h13]
  rw [hrd]; decide

private theorem sub_and_negFeC {g : Vector (BitVec 64) 31} {b : Nat} (hb : b ≤ 1)
    (h9 : g[9] = subMask b) (h13 : g[13] = subNegC64) :
    (LogicalShift.result .LogicalOp_AND false (LogicalShift.And.operands ⟨1, 0, 13, 0, 9, 13⟩)
      (IsaWitness.Release.Export.KitL1.onGpr g)).1 = if b = 0 then 0#64 else subNegC64 := by
  change LogicalShift.value .LogicalOp_AND false (IsaWitness.Release.Export.KitL1.rd64G 9 g) (IsaWitness.Release.Export.KitL1.rd64G 13 g)
    (AddSubShift.decShift 0#2) (0#6 : BitVec 6).toNat = _
  rw [sub_rd64G_lt g 9 9 (by decide) (by decide), h9,
      sub_rd64G_lt g 13 13 (by decide) (by decide), h13]
  have hcases : b = 0 ∨ b = 1 := by omega
  rcases hcases with rfl | rfl <;> decide

private theorem sub_csinc9_eq (pc : BitVec 64) (g : Vector (BitVec 64) 31) (sp : BitVec 64)
    (fl : BitVec 4) {v : BitVec 64} (h9 : g[9] = v) {c : Nat} (hc : c ≤ 1)
    (hfl : Sail.BitVec.extractLsb fl 1 1 = BitVec.ofNat 1 c) :
    IsaWitness.Release.Export.KitL1.selectU true false (Conditional.Csinc.operands ⟨1, 9, 3, 9, 9⟩) (snapRegs pc g sp fl) =
      if c = 0 then v else v + 1#64 := by
  rw [IsaWitness.Release.Export.KitL1.selectU_val]
  have hholds : IsaWitness.Release.Export.KitL1.holdsU (Conditional.Csinc.operands ⟨1, 9, 3, 9, 9⟩).condition (snapRegs pc g sp fl) =
      (BitVec.ofNat 1 c == 0#1) := by
    change IsaWitness.Release.Export.KitL1.holdsU 3 (snapRegs pc g sp fl) = _
    rw [holdsU_3]; exact congrArg (· == 0#1) hfl
  have hrd9 : IsaWitness.Release.Export.KitL1.rd64G 9 (IsaWitness.Release.Export.KitL1.gprVec (snapRegs pc g sp fl)) = v := by
    simp [IsaWitness.Release.Export.KitL1.rd64G, IsaWitness.Release.Export.KitL1.gprVec, snapRegs, h9]
  have hcases : c = 0 ∨ c = 1 := by omega
  rcases hcases with rfl | rfl
  · change (if true = true then if IsaWitness.Release.Export.KitL1.holdsU _ (snapRegs pc g sp fl) = true then
        IsaWitness.Release.Export.KitL1.rd64G 9 (IsaWitness.Release.Export.KitL1.gprVec (snapRegs pc g sp fl))
      else Conditional.alter true false (IsaWitness.Release.Export.KitL1.rd64G 9 (IsaWitness.Release.Export.KitL1.gprVec (snapRegs pc g sp fl))) else _) = _
    rw [hholds, hrd9]; rfl
  · change (if true = true then if IsaWitness.Release.Export.KitL1.holdsU _ (snapRegs pc g sp fl) = true then
        IsaWitness.Release.Export.KitL1.rd64G 9 (IsaWitness.Release.Export.KitL1.gprVec (snapRegs pc g sp fl))
      else Conditional.alter true false (IsaWitness.Release.Export.KitL1.rd64G 9 (IsaWitness.Release.Export.KitL1.gprVec (snapRegs pc g sp fl))) else _) = _
    rw [hholds, hrd9]; rfl

private theorem sub_addShift_asr63 {g : Vector (BitVec 64) 31} {d3 : BitVec 64} {k : Nat} (hk : k ≤ 1)
    (h12 : g[12] = d3) (h9 : g[9] = subMask k) :
    (AddSubShift.result false false ⟨1, 2, 9, 63, 12, 8⟩ (IsaWitness.Release.Export.KitL1.onGpr g)).1 =
      (sbb64 d3 0#64 k).1 := by
  change (ArmFull.Functions.AddWithCarry (IsaWitness.Release.Export.KitL1.rd64G 12 g)
    (AddSubImm.opnd2 false (AddSubShift.shiftV (AddSubShift.decShift 2#2) (IsaWitness.Release.Export.KitL1.rd64G 9 g) (63#6 : BitVec 6).toNat))
    (AddSubImm.cin false)).1 = _
  rw [sub_rd64G_lt g 12 12 (by decide) (by decide), h12,
      sub_rd64G_lt g 9 9 (by decide) (by decide), h9]
  have hcin : AddSubImm.cin false = 0#1 := rfl
  have hcases : k = 0 ∨ k = 1 := by omega
  rcases hcases with rfl | rfl
  · have hs : AddSubImm.opnd2 false (AddSubShift.shiftV (AddSubShift.decShift 2#2) (subMask 0) (63#6 : BitVec 6).toNat) = 0#64 := by decide
    rw [hs, hcin, (addWithCarry64_eq_adc64 d3 0#64 0#1).1]
    unfold adc64 sbb64; dsimp only
    apply BitVec.eq_of_toNat_eq
    split <;> (simp only [BitVec.toNat_ofNat]; have := d3.isLt; omega)
  · have hs : AddSubImm.opnd2 false (AddSubShift.shiftV (AddSubShift.decShift 2#2) (subMask 1) (63#6 : BitVec 6).toNat) = subAllOnes := by decide
    rw [hs, hcin, (addWithCarry64_eq_adc64 d3 subAllOnes 0#1).1]
    unfold adc64 sbb64; dsimp only
    apply BitVec.eq_of_toNat_eq
    have hall : subAllOnes.toNat = 2 ^ 64 - 1 := by decide
    split <;> (simp only [BitVec.toNat_ofNat, hall]; have := d3.isLt; omega)

private theorem sub_sbb64_bw_le (a b : BitVec 64) (bw : Nat) : (sbb64 a b bw).2 ≤ 1 := by
  unfold sbb64; split <;> omega

private theorem sub_adc64_cout_le (a b : BitVec 64) {c : Nat} (hc : c ≤ 1) : (adc64 a b c).2 ≤ 1 := by
  unfold adc64; dsimp only; have := a.isLt; have := b.isLt; omega

/-- Algebraic identity for a single borrow-propagating subtraction limb (steps 7..10, 13..16, 17..21). -/
private theorem sub_limb_step (a b : BitVec 64) {bwIn : Nat} (hbwIn : bwIn ≤ 1) :
    let d0 := (sbb64 a b 0).1
    let bwa := (sbb64 a b 0).2
    let mIn := subMask bwIn
    let mA := subMask bwa
    let sum := (adc64 d0 mIn 0).1
    let c := (adc64 d0 mIn 0).2
    sum = (sbb64 a b bwIn).1 ∧
    (adc64 mA mIn c).1 = subMask (sbb64 a b bwIn).2 ∧
    (adc64 mIn d0 0).1 = (sbb64 a b bwIn).1 ∧
    (adc64 mIn mA (adc64 mIn d0 0).2).1 = subMask (sbb64 a b bwIn).2 := by
  dsimp only
  have ha := a.isLt; have hb := b.isLt
  have h1 : (adc64 (subMask bwIn) (sbb64 a b 0).1 0).1 = (adc64 (sbb64 a b 0).1 (subMask bwIn) 0).1 := by
    unfold adc64; dsimp only; rw [Nat.add_comm (subMask bwIn).toNat]
  have h2 : (adc64 (subMask bwIn) (sbb64 a b 0).1 0).2 = (adc64 (sbb64 a b 0).1 (subMask bwIn) 0).2 := by
    unfold adc64; dsimp only; rw [Nat.add_comm (subMask bwIn).toNat]
  have h3 : (adc64 (subMask bwIn) (subMask (sbb64 a b 0).2) (adc64 (subMask bwIn) (sbb64 a b 0).1 0).2).1 =
      (adc64 (subMask (sbb64 a b 0).2) (subMask bwIn) (adc64 (sbb64 a b 0).1 (subMask bwIn) 0).2).1 := by
    rw [h2]; unfold adc64; dsimp only; rw [Nat.add_comm (subMask bwIn).toNat]
  rw [h1, h3]
  suffices hmain : (adc64 (sbb64 a b 0).1 (subMask bwIn) 0).1 = (sbb64 a b bwIn).1 ∧
      (adc64 (subMask (sbb64 a b 0).2) (subMask bwIn) (adc64 (sbb64 a b 0).1 (subMask bwIn) 0).2).1 =
        subMask (sbb64 a b bwIn).2 from ⟨hmain.1, hmain.2, hmain.1, hmain.2⟩
  have hm0 : subMask 0 = 0#64 := rfl
  have hm1 : subMask 1 = subAllOnes := rfl
  have hall : subAllOnes.toNat = 2 ^ 64 - 1 := by decide
  have hcases : bwIn = 0 ∨ bwIn = 1 := by omega
  rcases hcases with rfl | rfl
  · constructor
    · unfold adc64 sbb64; dsimp only; rw [hm0]
      apply BitVec.eq_of_toNat_eq
      split <;> (simp only [BitVec.toNat_ofNat]; omega)
    · unfold adc64 sbb64; dsimp only; rw [hm0]
      apply BitVec.eq_of_toNat_eq
      split <;> (simp only [hm0, hm1, BitVec.toNat_ofNat, hall]; omega)
  · constructor
    · unfold adc64 sbb64; dsimp only; rw [hm1]
      apply BitVec.eq_of_toNat_eq
      split <;> split <;> (simp only [BitVec.toNat_ofNat, hall]; omega)
    · unfold adc64 sbb64; dsimp only; rw [hm1]
      apply BitVec.eq_of_toNat_eq
      split <;> split <;> (simp only [hm0, hm1, BitVec.toNat_ofNat, hall]; omega)

/-- Algebraic identity for subtracting `cAdj := if bw = 0 then 0 else feC` at limb 0 (steps 26..27). -/
private theorem sub_cAdj_limb0 (d0 : BitVec 64) {bw : Nat} (hbw : bw ≤ 1) :
    let negC := if bw = 0 then 0#64 else subNegC64
    let cAdj := if bw = 0 then 0#64 else subC64
    let m := subMask bw
    let r := adc64 negC d0 0
    r.1 = (sbb64 d0 cAdj 0).1 ∧
    (if r.2 = 0 then m else m + 1#64) = subMask (sbb64 d0 cAdj 0).2 := by
  dsimp only
  have hd0 := d0.isLt
  have hfeC : subC64.toNat = feC := by decide
  have hnegC : subNegC64.toNat = 2 ^ 64 - feC := by decide
  have hfeC_lt : feC < 2 ^ 64 := by decide
  have hfeC_pos : 0 < feC := by decide
  have hm0 : subMask 0 = 0#64 := rfl
  have hm1 : subMask 1 = subAllOnes := rfl
  have hcases : bw = 0 ∨ bw = 1 := by omega
  rcases hcases with rfl | rfl
  · simp only [↓reduceIte]
    constructor
    · unfold adc64 sbb64; dsimp only
      apply BitVec.eq_of_toNat_eq
      split <;> (simp only [BitVec.toNat_ofNat]; omega)
    · unfold adc64 sbb64; dsimp only; rw [hm0]
      split <;> split
      · simp at *
      · rfl
      · simp at *
      · rename_i hne _; exfalso; apply hne; simp; omega
  · simp only [show (1 : Nat) ≠ 0 by decide, ↓reduceIte]
    constructor
    · unfold adc64 sbb64; dsimp only
      apply BitVec.eq_of_toNat_eq
      split <;> (simp only [BitVec.toNat_ofNat, hfeC, hnegC]; omega)
    · unfold adc64 sbb64; dsimp only; rw [hm1]
      have h1 : (subAllOnes + 1#64 : BitVec 64) = 0#64 := by decide
      split <;> split
      · rfl
      · rename_i hc0 hge; exfalso; rw [hnegC] at hc0; rw [hfeC] at hge; omega
      · rename_i hcne hlt; exfalso; apply hcne; rw [hnegC]; rw [hfeC] at hlt; omega
      · exact h1

/-- Algebraic identity for propagating borrow `k` through limbs 1..2 of `sub4C` (steps 29..30, 33..34). -/
private theorem sub_cAdj_limb (di : BitVec 64) {k : Nat} (hk : k ≤ 1) :
    let m := subMask k
    let r := adc64 m di 0
    r.1 = (sbb64 di 0#64 k).1 ∧
    (if r.2 = 0 then m else m + 1#64) = subMask (sbb64 di 0#64 k).2 := by
  dsimp only
  have hdi := di.isLt
  have hm0 : subMask 0 = 0#64 := rfl
  have hm1 : subMask 1 = subAllOnes := rfl
  have hall : subAllOnes.toNat = 2 ^ 64 - 1 := by decide
  have hcases : k = 0 ∨ k = 1 := by omega
  rcases hcases with rfl | rfl
  · constructor
    · unfold adc64 sbb64; dsimp only; rw [hm0]
      apply BitVec.eq_of_toNat_eq
      split <;> (simp only [BitVec.toNat_ofNat]; omega)
    · unfold adc64 sbb64; dsimp only; rw [hm0]
      split <;> split
      · simp at *
      · rfl
      · simp at *
      · rename_i hne _; exfalso; apply hne; simp; omega
  · constructor
    · unfold adc64 sbb64; dsimp only; rw [hm1]
      apply BitVec.eq_of_toNat_eq
      split <;> (simp only [BitVec.toNat_ofNat, hall]; omega)
    · unfold adc64 sbb64; dsimp only; rw [hm1]
      have h1 : (subAllOnes + 1#64 : BitVec 64) = 0#64 := by decide
      split <;> split
      · rfl
      · rename_i hc0 hge; exfalso; rw [hall] at hc0; simp at hge; omega
      · rename_i hcne hlt; exfalso; apply hcne; rw [hall]; simp at hlt; omega
      · exact h1

private theorem sub_ne_of_range {reg d : Nat} (hok : reg < 8 ∨ (15 ≤ reg ∧ reg < 29))
    (hd : (8 ≤ d ∧ d ≤ 14) ∨ d = 29) : reg ≠ d := by omega

private theorem sub_block0_pres31
    (base : BitVec 64) (g : Vector (BitVec 64) 31) (sp : BitVec 64)
    (fl : Option (BitVec 4)) (V : Bytes) (a b : Limbs4)
    (reg : Nat) (hr : reg < 31) (hok : reg < 8 ∨ (15 ≤ reg ∧ reg < 29)) :
    (b0_g_31 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3)[reg] = g[reg] :=
  sub_set_ne_of hr (sub_ne_of_range hok (by decide)) (
  sub_set_ne_of hr (sub_ne_of_range hok (by decide)) (
  sub_set_ne_of hr (sub_ne_of_range hok (by decide)) (
  sub_set_ne_of hr (sub_ne_of_range hok (by decide)) (
  sub_set_ne_of hr (sub_ne_of_range hok (by decide)) (
  sub_set_ne_of hr (sub_ne_of_range hok (by decide)) (
  sub_set_ne_of hr (sub_ne_of_range hok (by decide)) (
  sub_set_ne_of hr (sub_ne_of_range hok (by decide)) (
  sub_set_ne_of hr (sub_ne_of_range hok (by decide)) (
  sub_set_ne_of hr (sub_ne_of_range hok (by decide)) (
  sub_set_ne_of hr (sub_ne_of_range hok (by decide)) (
  sub_set_ne_of hr (sub_ne_of_range hok (by decide)) (
  sub_set_ne_of hr (sub_ne_of_range hok (by decide)) (
  sub_set_ne_of hr (sub_ne_of_range hok (by decide)) (
  sub_set_ne_of hr (sub_ne_of_range hok (by decide)) (
  sub_set_ne_of hr (sub_ne_of_range hok (by decide)) (
  sub_set_ne_of hr (sub_ne_of_range hok (by decide)) (
  sub_set_ne_of hr (sub_ne_of_range hok (by decide)) (
  sub_set_ne_of hr (sub_ne_of_range hok (by decide)) (
  sub_set_ne_of hr (sub_ne_of_range hok (by decide)) (
  sub_set_ne_of hr (sub_ne_of_range hok (by decide)) (
  sub_set_ne_of hr (sub_ne_of_range hok (by decide)) (
  sub_set_ne_of hr (sub_ne_of_range hok (by decide)) (
  sub_set_ne_of hr (sub_ne_of_range hok (by decide)) (
  sub_set_ne_of hr (sub_ne_of_range hok (by decide)) (
  sub_set_ne_of hr (sub_ne_of_range hok (by decide)) (
  sub_set_ne_of hr (sub_ne_of_range hok (by decide)) (
  sub_set_ne_of hr (sub_ne_of_range hok (by decide)) (
  sub_set_ne_of hr (sub_ne_of_range hok (by decide)) (
  sub_set_ne_of hr (sub_ne_of_range hok (by decide)) (
  sub_set_ne_of hr (sub_ne_of_range hok (by decide)) (
  sub_set_ne_of hr (sub_ne_of_range hok (by decide)) (
  sub_set_ne_of hr (sub_ne_of_range hok (by decide)) (
  sub_set_ne_of hr (sub_ne_of_range hok (by decide)) rfl)))))))))))))))))))))))))))))))))

private theorem sub_block0_pres36
    (base : BitVec 64) (g : Vector (BitVec 64) 31) (sp : BitVec 64)
    (fl : Option (BitVec 4)) (V : Bytes) (a b : Limbs4)
    (reg : Nat) (hr : reg < 31) (hok : reg < 8 ∨ (15 ≤ reg ∧ reg < 29)) :
    (b0_g_36 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3)[reg] = g[reg] :=
  sub_set_ne_of hr (sub_ne_of_range hok (by decide)) (
  sub_set_ne_of hr (sub_ne_of_range hok (by decide)) (
  sub_set_ne_of hr (sub_ne_of_range hok (by decide)) (
  sub_set_ne_of hr (sub_ne_of_range hok (by decide))
    (sub_block0_pres31 base g sp fl V a b reg hr hok))))

/-- Symbolic arithmetic output of `CtFeSubBlocks.block0`: the two `stp` pairs write
`u.1` where `d := sub4 a b`, `u := sub4C d.1 (if d.2 = 0 then 0 else feC)`, and
`x0` + callee-saved `x19..x28` are preserved. -/
private theorem sub_block0_alg
    (base : BitVec 64) (g : Vector (BitVec 64) 31) (sp : BitVec 64)
    (fl : Option (BitVec 4)) (V : Bytes) (a b : Limbs4) :
    let d := sub4 a b
    let u := sub4C d.1 (if d.2 = 0 then 0#64 else subC64)
    let g31 := b0_g_31 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3
    let g36 := b0_g_36 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3
    g31[0] = g[0] ∧ g31[8] = u.1.d0 ∧ g31[10] = u.1.d1 ∧
    g36[0] = g[0] ∧ g36[11] = u.1.d2 ∧ g36[8] = u.1.d3 ∧
    (∀ reg (hr : reg < 31), 19 ≤ reg → reg < 29 → g36[reg] = g[reg]) := by
  dsimp only
  -- Limb 0..3 borrow chain of sub4 a b (abstract variables so whnf never unfolds sbb64!)
  generalize hd0_eq : (sbb64 a.d0 b.d0 0).1 = d0
  generalize hbw0_eq : (sbb64 a.d0 b.d0 0).2 = bw0
  have hbw0 : bw0 ≤ 1 := hbw0_eq ▸ sub_sbb64_bw_le a.d0 b.d0 0
  generalize hd1_eq : (sbb64 a.d1 b.d1 bw0).1 = d1
  generalize hbw1_eq : (sbb64 a.d1 b.d1 bw0).2 = bw1
  have hbw1 : bw1 ≤ 1 := hbw1_eq ▸ sub_sbb64_bw_le a.d1 b.d1 bw0
  generalize hd2_eq : (sbb64 a.d2 b.d2 bw1).1 = d2
  generalize hbw2_eq : (sbb64 a.d2 b.d2 bw1).2 = bw2
  have hbw2 : bw2 ≤ 1 := hbw2_eq ▸ sub_sbb64_bw_le a.d2 b.d2 bw1
  generalize hd3_eq : (sbb64 a.d3 b.d3 bw2).1 = d3
  generalize hbw3_eq : (sbb64 a.d3 b.d3 bw2).2 = bw3
  have hbw3 : bw3 ≤ 1 := hbw3_eq ▸ sub_sbb64_bw_le a.d3 b.d3 bw2
  have hsub4_eq : sub4 a b = (⟨d0, d1, d2, d3⟩, bw3) := by
    unfold sub4; dsimp only
    rw [hd0_eq, hbw0_eq, hd1_eq, hbw1_eq, hd2_eq, hbw2_eq, hd3_eq, hbw3_eq]
  rw [hsub4_eq]; dsimp only
  generalize hcAdj_eq : (if bw3 = 0 then 0#64 else subC64) = cAdj
  generalize hu0_eq : (sbb64 d0 cAdj 0).1 = u0
  generalize hk0_eq : (sbb64 d0 cAdj 0).2 = k0
  have hk0 : k0 ≤ 1 := hk0_eq ▸ sub_sbb64_bw_le d0 cAdj 0
  generalize hu1_eq : (sbb64 d1 0#64 k0).1 = u1
  generalize hk1_eq : (sbb64 d1 0#64 k0).2 = k1
  have hk1 : k1 ≤ 1 := hk1_eq ▸ sub_sbb64_bw_le d1 0#64 k0
  generalize hu2_eq : (sbb64 d2 0#64 k1).1 = u2
  generalize hk2_eq : (sbb64 d2 0#64 k1).2 = k2
  have hk2 : k2 ≤ 1 := hk2_eq ▸ sub_sbb64_bw_le d2 0#64 k1
  generalize hu3_eq : (sbb64 d3 0#64 k2).1 = u3
  have hsub4C_eq : (sub4C ⟨d0, d1, d2, d3⟩ cAdj).1 = ⟨u0, u1, u2, u3⟩ := by
    unfold sub4C sub4; dsimp only
    rw [hu0_eq, hk0_eq, hu1_eq, hk1_eq, hu2_eq, hk2_eq, hu3_eq]
  rw [hsub4C_eq]; dsimp only
  -- Step 2..5: loads into x8=b.d0, x11=b.d1, x9=a.d0, x10=a.d1, x12=b.d2, x14=b.d3
  have hg2_8 : (b0_g_2 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3)[8] = b.d0 :=
    sub_set_ne_of (by decide) (by decide) (sub_set_eq (by decide) _)
  have hg2_11 : (b0_g_2 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3)[11] = b.d1 :=
    sub_set_eq (by decide) _
  have hg5_8 : (b0_g_5 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3)[8] = b.d0 :=
    sub_set_ne_of (by decide) (by decide) (sub_set_ne_of (by decide) (by decide)
      (sub_set_ne_of (by decide) (by decide) (sub_set_ne_of (by decide) (by decide)
        (sub_set_ne_of (by decide) (by decide) hg2_8))))
  have hg5_11 : (b0_g_5 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3)[11] = b.d1 :=
    sub_set_ne_of (by decide) (by decide) (sub_set_ne_of (by decide) (by decide)
      (sub_set_ne_of (by decide) (by decide) (sub_set_ne_of (by decide) (by decide)
        (sub_set_ne_of (by decide) (by decide) hg2_11))))
  have hg5_9 : (b0_g_5 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3)[9] = a.d0 :=
    sub_set_ne_of (by decide) (by decide) (sub_set_ne_of (by decide) (by decide)
      (sub_set_ne_of (by decide) (by decide) (sub_set_eq (by decide) _)))
  have hg5_10 : (b0_g_5 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3)[10] = a.d1 :=
    sub_set_ne_of (by decide) (by decide) (sub_set_ne_of (by decide) (by decide)
      (sub_set_eq (by decide) _))
  have hg5_12 : (b0_g_5 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3)[12] = b.d2 :=
    sub_set_ne_of (by decide) (by decide) (sub_set_eq (by decide) _)
  have hg5_14 : (b0_g_5 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3)[14] = b.d3 :=
    sub_set_eq (by decide) _
  -- Step 6: subs x8, x9, x8 -> x8 = d0, fl6.c = 1 - bw0
  have hs6 := sub_subsShift_eq (b0_g_5 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3) 8 9 8
  rw [sub_rd64G_lt _ 9 9 (by decide) (by decide), hg5_9,
      sub_rd64G_lt _ 8 8 (by decide) (by decide), hg5_8] at hs6
  have hg6_8 : (b0_g_6 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3)[8] = d0 := by
    rw [b0_g_6, sub_set_eq (by decide), hs6.1, hd0_eq]
  have hfl6 : Sail.BitVec.extractLsb (b0_fl_6 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3) 1 1 =
      BitVec.ofNat 1 (1 - bw0) := by rw [b0_fl_6, hs6.2, hbw0_eq]
  -- Step 7: sbc x9, xzr, xzr -> x9 = subMask bw0
  have hg7_9 : (b0_g_7 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3)[9] = subMask bw0 := by
    rw [b0_g_7, sub_set_eq (by decide), hfl6]; exact sub_sbc_xzr_eq _ 9 hbw0
  -- Step 8: subs x10, x10, x11 -> x10 = (sbb64 a.d1 b.d1 0).1, fl8.c = 1 - (sbb64 a.d1 b.d1 0).2
  have hg7_10 : (b0_g_7 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3)[10] = a.d1 :=
    sub_set_ne_of (by decide) (by decide) (sub_set_ne_of (by decide) (by decide) hg5_10)
  have hg7_11 : (b0_g_7 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3)[11] = b.d1 :=
    sub_set_ne_of (by decide) (by decide) (sub_set_ne_of (by decide) (by decide) hg5_11)
  have hs8 := sub_subsShift_eq (b0_g_7 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3) 11 10 10
  rw [sub_rd64G_lt _ 10 10 (by decide) (by decide), hg7_10,
      sub_rd64G_lt _ 11 11 (by decide) (by decide), hg7_11] at hs8
  have hg8_10 : (b0_g_8 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3)[10] = (sbb64 a.d1 b.d1 0).1 := by
    rw [b0_g_8, sub_set_eq (by decide)]; exact hs8.1
  have hfl8 : Sail.BitVec.extractLsb (b0_fl_8 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3) 1 1 =
      BitVec.ofNat 1 (1 - (sbb64 a.d1 b.d1 0).2) := hs8.2
  -- Step 9: sbc x11, xzr, xzr -> x11 = subMask (sbb64 a.d1 b.d1 0).2
  have hg9_11 : (b0_g_9 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3)[11] =
      subMask (sbb64 a.d1 b.d1 0).2 := by
    rw [b0_g_9, sub_set_eq (by decide), hfl8]; exact sub_sbc_xzr_eq _ 11 (sub_sbb64_bw_le _ _ 0)
  -- Step 10: adds x10, x10, x9 -> x10 = d1, fl10.c = c10
  have hg9_10 : (b0_g_9 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3)[10] = (sbb64 a.d1 b.d1 0).1 :=
    sub_set_ne_of (by decide) (by decide) hg8_10
  have hg9_9 : (b0_g_9 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3)[9] = subMask bw0 :=
    sub_set_ne_of (by decide) (by decide) (sub_set_ne_of (by decide) (by decide) hg7_9)
  have hs10 := addsShift_eq (b0_g_9 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3) 9 10 10
  rw [sub_rd64G_lt _ 10 10 (by decide) (by decide), hg9_10,
      sub_rd64G_lt _ 9 9 (by decide) (by decide), hg9_9] at hs10
  have hlimb1 := sub_limb_step a.d1 b.d1 hbw0
  have hg10_10 : (b0_g_10 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3)[10] = d1 := by
    rw [b0_g_10, sub_set_eq (by decide), hs10.1, hlimb1.1, hd1_eq]
  have hfl10 : Sail.BitVec.extractLsb (b0_fl_10 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3) 1 1 =
      BitVec.ofNat 1 (adc64 (sbb64 a.d1 b.d1 0).1 (subMask bw0) 0).2 := hs10.2
  -- Step 11: adc x9, x11, x9 -> x9 = subMask bw1
  have hg10_11 : (b0_g_10 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3)[11] = subMask (sbb64 a.d1 b.d1 0).2 :=
    sub_set_ne_of (by decide) (by decide) hg9_11
  have hg10_9 : (b0_g_10 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3)[9] = subMask bw0 :=
    sub_set_ne_of (by decide) (by decide) hg9_9
  have hg11_9 : (b0_g_11 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3)[9] = subMask bw1 := by
    rw [b0_g_11, sub_set_eq (by decide), hfl10, sub_adc_eq _ 9 11 9 (sub_adc64_cout_le _ _ (Nat.zero_le 1)),
        sub_rd64G_lt _ 11 11 (by decide) (by decide), hg10_11,
        sub_rd64G_lt _ 9 9 (by decide) (by decide), hg10_9, hlimb1.2.1, hbw1_eq]
  -- Step 12: ldp x11, x13, [x1, #16] -> x11 = a.d2, x13 = a.d3
  have hg12_11 : (b0_g_12 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3)[11] = a.d2 :=
    sub_set_ne_of (by decide) (by decide) (sub_set_eq (by decide) _)
  have hg12_13 : (b0_g_12 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3)[13] = a.d3 :=
    sub_set_eq (by decide) _
  have hg12_9 : (b0_g_12 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3)[9] = subMask bw1 :=
    sub_set_ne_of (by decide) (by decide) (sub_set_ne_of (by decide) (by decide) hg11_9)
  -- Step 13: sbfm x9, x9, #63, #63 -> x9 = subMask bw1
  have hg13_9 : (b0_g_13 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3)[9] = subMask bw1 := by
    rw [b0_g_13, sub_set_eq (by decide)]; exact sub_sbfm_asr63 hbw1 hg12_9
  have hg13_11 : (b0_g_13 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3)[11] = a.d2 :=
    sub_set_ne_of (by decide) (by decide) hg12_11
  have hg13_12 : (b0_g_13 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3)[12] = b.d2 :=
    sub_set_ne_of (by decide) (by decide) (sub_set_ne_of (by decide) (by decide)
      (sub_set_ne_of (by decide) (by decide) (sub_set_ne_of (by decide) (by decide)
        (sub_set_ne_of (by decide) (by decide) (sub_set_ne_of (by decide) (by decide)
          (sub_set_ne_of (by decide) (by decide) (sub_set_ne_of (by decide) (by decide)
            (sub_set_ne_of (by decide) (by decide) hg5_12))))))))
  -- Step 14..17: limb 2 (a.d2 - b.d2 - bw1) -> x11 = d2, x9 = subMask bw2
  have hs14 := sub_subsShift_eq (b0_g_13 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3) 12 11 11
  rw [sub_rd64G_lt _ 11 11 (by decide) (by decide), hg13_11,
      sub_rd64G_lt _ 12 12 (by decide) (by decide), hg13_12] at hs14
  have hg14_11 : (b0_g_14 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3)[11] = (sbb64 a.d2 b.d2 0).1 := by
    rw [b0_g_14, sub_set_eq (by decide)]; exact hs14.1
  have hfl14 : Sail.BitVec.extractLsb (b0_fl_14 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3) 1 1 =
      BitVec.ofNat 1 (1 - (sbb64 a.d2 b.d2 0).2) := hs14.2
  have hg15_12 : (b0_g_15 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3)[12] =
      subMask (sbb64 a.d2 b.d2 0).2 := by
    rw [b0_g_15, sub_set_eq (by decide), hfl14]; exact sub_sbc_xzr_eq _ 12 (sub_sbb64_bw_le _ _ 0)
  have hg15_11 : (b0_g_15 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3)[11] = (sbb64 a.d2 b.d2 0).1 :=
    sub_set_ne_of (by decide) (by decide) hg14_11
  have hg15_9 : (b0_g_15 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3)[9] = subMask bw1 :=
    sub_set_ne_of (by decide) (by decide) (sub_set_ne_of (by decide) (by decide) hg13_9)
  have hs16 := addsShift_eq (b0_g_15 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3) 11 9 11
  rw [sub_rd64G_lt _ 9 9 (by decide) (by decide), hg15_9,
      sub_rd64G_lt _ 11 11 (by decide) (by decide), hg15_11] at hs16
  have hlimb2 := sub_limb_step a.d2 b.d2 hbw1
  have hg16_11 : (b0_g_16 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3)[11] = d2 := by
    rw [b0_g_16, sub_set_eq (by decide), hs16.1, hlimb2.2.2.1, hd2_eq]
  have hfl16 : Sail.BitVec.extractLsb (b0_fl_16 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3) 1 1 =
      BitVec.ofNat 1 (adc64 (subMask bw1) (sbb64 a.d2 b.d2 0).1 0).2 := hs16.2
  have hg16_9 : (b0_g_16 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3)[9] = subMask bw1 :=
    sub_set_ne_of (by decide) (by decide) hg15_9
  have hg16_12 : (b0_g_16 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3)[12] = subMask (sbb64 a.d2 b.d2 0).2 :=
    sub_set_ne_of (by decide) (by decide) hg15_12
  have hg17_9 : (b0_g_17 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3)[9] = subMask bw2 := by
    rw [b0_g_17, sub_set_eq (by decide), hfl16, sub_adc_eq _ 12 9 9 (sub_adc64_cout_le _ _ (Nat.zero_le 1)),
        sub_rd64G_lt _ 9 9 (by decide) (by decide), hg16_9,
        sub_rd64G_lt _ 12 12 (by decide) (by decide), hg16_12, hlimb2.2.2.2, hbw2_eq]
  -- Step 18..22: limb 3 (a.d3 - b.d3 - bw2) -> x12 = d3, x9 = subMask bw3
  have hg17_13 : (b0_g_17 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3)[13] = a.d3 :=
    sub_set_ne_of (by decide) (by decide) (sub_set_ne_of (by decide) (by decide)
      (sub_set_ne_of (by decide) (by decide) (sub_set_ne_of (by decide) (by decide)
        (sub_set_ne_of (by decide) (by decide) hg12_13))))
  have hg17_14 : (b0_g_17 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3)[14] = b.d3 :=
    sub_set_ne_of (by decide) (by decide) (sub_set_ne_of (by decide) (by decide)
      (sub_set_ne_of (by decide) (by decide) (sub_set_ne_of (by decide) (by decide)
        (sub_set_ne_of (by decide) (by decide) (sub_set_ne_of (by decide) (by decide)
          (sub_set_ne_of (by decide) (by decide) (sub_set_ne_of (by decide) (by decide)
            (sub_set_ne_of (by decide) (by decide) (sub_set_ne_of (by decide) (by decide)
              (sub_set_ne_of (by decide) (by decide) (sub_set_ne_of (by decide) (by decide)
                (sub_set_ne_of (by decide) (by decide) hg5_14))))))))))))
  have hs18 := sub_subsShift_eq (b0_g_17 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3) 14 13 12
  rw [sub_rd64G_lt _ 13 13 (by decide) (by decide), hg17_13,
      sub_rd64G_lt _ 14 14 (by decide) (by decide), hg17_14] at hs18
  have hg18_12 : (b0_g_18 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3)[12] = (sbb64 a.d3 b.d3 0).1 := by
    rw [b0_g_18, sub_set_eq (by decide)]; exact hs18.1
  have hfl18 : Sail.BitVec.extractLsb (b0_fl_18 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3) 1 1 =
      BitVec.ofNat 1 (1 - (sbb64 a.d3 b.d3 0).2) := hs18.2
  have hg18_9 : (b0_g_18 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3)[9] = subMask bw2 :=
    sub_set_ne_of (by decide) (by decide) hg17_9
  have hg19_9 : (b0_g_19 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3)[9] = subMask bw2 := by
    rw [b0_g_19, sub_set_eq (by decide)]; exact sub_sbfm_asr63 hbw2 hg18_9
  have hg20_13 : (b0_g_20 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3)[13] =
      subMask (sbb64 a.d3 b.d3 0).2 := by
    rw [b0_g_20, sub_set_eq (by decide), hfl18]; exact sub_sbc_xzr_eq _ 13 (sub_sbb64_bw_le _ _ 0)
  have hg20_12 : (b0_g_20 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3)[12] = (sbb64 a.d3 b.d3 0).1 :=
    sub_set_ne_of (by decide) (by decide) (sub_set_ne_of (by decide) (by decide) hg18_12)
  have hg20_9 : (b0_g_20 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3)[9] = subMask bw2 :=
    sub_set_ne_of (by decide) (by decide) hg19_9
  have hs21 := addsShift_eq (b0_g_20 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3) 12 9 12
  rw [sub_rd64G_lt _ 9 9 (by decide) (by decide), hg20_9,
      sub_rd64G_lt _ 12 12 (by decide) (by decide), hg20_12] at hs21
  have hlimb3 := sub_limb_step a.d3 b.d3 hbw2
  have hg21_12 : (b0_g_21 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3)[12] = d3 := by
    rw [b0_g_21, sub_set_eq (by decide), hs21.1, hlimb3.2.2.1, hd3_eq]
  have hfl21 : Sail.BitVec.extractLsb (b0_fl_21 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3) 1 1 =
      BitVec.ofNat 1 (adc64 (subMask bw2) (sbb64 a.d3 b.d3 0).1 0).2 := hs21.2
  have hg21_9 : (b0_g_21 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3)[9] = subMask bw2 :=
    sub_set_ne_of (by decide) (by decide) hg20_9
  have hg21_13 : (b0_g_21 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3)[13] = subMask (sbb64 a.d3 b.d3 0).2 :=
    sub_set_ne_of (by decide) (by decide) hg20_13
  have hg22_9 : (b0_g_22 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3)[9] = subMask bw3 := by
    rw [b0_g_22, sub_set_eq (by decide), hfl21, sub_adc_eq _ 13 9 9 (sub_adc64_cout_le _ _ (Nat.zero_le 1)),
        sub_rd64G_lt _ 9 9 (by decide) (by decide), hg21_9,
        sub_rd64G_lt _ 13 13 (by decide) (by decide), hg21_13, hlimb3.2.2.2, hbw3_eq]
  -- Step 23..26: build -feC masked by bw3 in x13
  have hg23_13 : (b0_g_23 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3)[13] = ~~~976#64 := by
    rw [b0_g_23, sub_set_eq (by decide)]; exact sub_movn_976 _
  have hg23_9 : (b0_g_23 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3)[9] = subMask bw3 :=
    sub_set_ne_of (by decide) (by decide) hg22_9
  have hg24_9 : (b0_g_24 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3)[9] = subMask bw3 := by
    rw [b0_g_24, sub_set_eq (by decide)]; exact sub_sbfm_asr63 hbw3 hg23_9
  have hg24_13 : (b0_g_24 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3)[13] = ~~~976#64 :=
    sub_set_ne_of (by decide) (by decide) hg23_13
  have hg25_13 : (b0_g_25 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3)[13] = subNegC64 := by
    rw [b0_g_25, sub_set_eq (by decide)]; exact sub_movk_negFeC hg24_13
  have hg25_9 : (b0_g_25 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3)[9] = subMask bw3 :=
    sub_set_ne_of (by decide) (by decide) hg24_9
  have hg26_13 : (b0_g_26 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3)[13] =
      if bw3 = 0 then 0#64 else subNegC64 := by
    rw [b0_g_26, show (LogicalShift.And.operands ⟨1, 0, 13, 0, 9, 13⟩).Rd.toNat = 13 by decide,
        sub_set_eq (by decide)]
    exact sub_and_negFeC hbw3 hg25_9 hg25_13
  have hg26_9 : (b0_g_26 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3)[9] = subMask bw3 := by
    rw [b0_g_26, show (LogicalShift.And.operands ⟨1, 0, 13, 0, 9, 13⟩).Rd.toNat = 13 by decide]
    exact sub_set_ne_of (by decide) (by decide) hg25_9
  -- Carry d0 in x8 from step 6 to step 26 (x8 untouched in steps 7..26)
  have hg26_8 : (b0_g_26 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3)[8] = d0 := by
    rw [b0_g_26, show (LogicalShift.And.operands ⟨1, 0, 13, 0, 9, 13⟩).Rd.toNat = 13 by decide]
    exact sub_set_ne_of (by decide) (by decide) (sub_set_ne_of (by decide) (by decide)
      (sub_set_ne_of (by decide) (by decide) (sub_set_ne_of (by decide) (by decide)
        (sub_set_ne_of (by decide) (by decide) (sub_set_ne_of (by decide) (by decide)
          (sub_set_ne_of (by decide) (by decide) (sub_set_ne_of (by decide) (by decide)
            (sub_set_ne_of (by decide) (by decide) (sub_set_ne_of (by decide) (by decide)
              (sub_set_ne_of (by decide) (by decide) (sub_set_ne_of (by decide) (by decide)
                (sub_set_ne_of (by decide) (by decide) (sub_set_ne_of (by decide) (by decide)
                  (sub_set_ne_of (by decide) (by decide) (sub_set_ne_of (by decide) (by decide)
                    (sub_set_ne_of (by decide) (by decide) (sub_set_ne_of (by decide) (by decide)
                      (sub_set_ne_of (by decide) (by decide) (sub_set_ne_of (by decide) (by decide)
                        (sub_set_ne_of (by decide) (by decide) hg6_8))))))))))))))))))))
  -- Step 27..28: adds x8, x13, x8 + csinc x9, x9, x9, lo -> x8 = u0, x9 = subMask k0
  have hs27 := addsShift_eq (b0_g_26 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3) 8 13 8
  rw [sub_rd64G_lt _ 13 13 (by decide) (by decide), hg26_13,
      sub_rd64G_lt _ 8 8 (by decide) (by decide), hg26_8] at hs27
  have hc0 := sub_cAdj_limb0 d0 hbw3
  have hg27_8 : (b0_g_27 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3)[8] = u0 := by
    rw [b0_g_27, sub_set_eq (by decide), hs27.1, hc0.1, hcAdj_eq, hu0_eq]
  have hfl27 : Sail.BitVec.extractLsb (b0_fl_27 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3) 1 1 =
      BitVec.ofNat 1 (adc64 (if bw3 = 0 then 0#64 else subNegC64) d0 0).2 := hs27.2
  have hg27_9 : (b0_g_27 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3)[9] = subMask bw3 :=
    sub_set_ne_of (by decide) (by decide) hg26_9
  have hg28_9 : (b0_g_28 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3)[9] = subMask k0 := by
    rw [b0_g_28, show (Conditional.Csinc.operands ⟨1, 9, 3, 9, 9⟩).Rd.toNat = 9 by decide,
        sub_set_eq (by decide),
        sub_csinc9_eq _ _ _ _ hg27_9 (sub_adc64_cout_le _ _ (Nat.zero_le 1)) hfl27, hc0.2, hcAdj_eq, hk0_eq]
  -- Step 29..31: sbfm x9 + adds x10, x9, x10 + csinc x9 -> x10 = u1, x9 = subMask k1
  have hg29_9 : (b0_g_29 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3)[9] = subMask k0 := by
    rw [b0_g_29, sub_set_eq (by decide)]; exact sub_sbfm_asr63 hk0 hg28_9
  have hg29_10 : (b0_g_29 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3)[10] = d1 :=
    sub_set_ne_of (by decide) (by decide) (sub_set_ne_of (by decide) (by decide)
      (sub_set_ne_of (by decide) (by decide) (sub_set_ne_of (by decide) (by decide)
        (sub_set_ne_of (by decide) (by decide) (sub_set_ne_of (by decide) (by decide)
          (sub_set_ne_of (by decide) (by decide) (sub_set_ne_of (by decide) (by decide)
            (sub_set_ne_of (by decide) (by decide) (sub_set_ne_of (by decide) (by decide)
              (sub_set_ne_of (by decide) (by decide) (sub_set_ne_of (by decide) (by decide)
                (sub_set_ne_of (by decide) (by decide) (sub_set_ne_of (by decide) (by decide)
                  (sub_set_ne_of (by decide) (by decide) (sub_set_ne_of (by decide) (by decide)
                    (sub_set_ne_of (by decide) (by decide) (sub_set_ne_of (by decide) (by decide)
                      (sub_set_ne_of (by decide) (by decide) (sub_set_ne_of (by decide) (by decide)
                        hg10_10)))))))))))))))))))
  have hs30 := addsShift_eq (b0_g_29 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3) 10 9 10
  rw [sub_rd64G_lt _ 9 9 (by decide) (by decide), hg29_9,
      sub_rd64G_lt _ 10 10 (by decide) (by decide), hg29_10] at hs30
  have hc1 := sub_cAdj_limb d1 hk0
  have hg30_10 : (b0_g_30 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3)[10] = u1 := by
    rw [b0_g_30, sub_set_eq (by decide), hs30.1, hc1.1, hu1_eq]
  have hfl30 : Sail.BitVec.extractLsb (b0_fl_30 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3) 1 1 =
      BitVec.ofNat 1 (adc64 (subMask k0) d1 0).2 := hs30.2
  have hg30_9 : (b0_g_30 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3)[9] = subMask k0 :=
    sub_set_ne_of (by decide) (by decide) hg29_9
  have hg31_9 : (b0_g_31 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3)[9] = subMask k1 := by
    rw [b0_g_31, show (Conditional.Csinc.operands ⟨1, 9, 3, 9, 9⟩).Rd.toNat = 9 by decide,
        sub_set_eq (by decide),
        sub_csinc9_eq _ _ _ _ hg30_9 (sub_adc64_cout_le _ _ (Nat.zero_le 1)) hfl30, hc1.2, hk1_eq]
  have hg31_8 : (b0_g_31 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3)[8] = u0 :=
    sub_set_ne_of (by decide) (by decide) (sub_set_ne_of (by decide) (by decide)
      (sub_set_ne_of (by decide) (by decide) (sub_set_ne_of (by decide) (by decide) hg27_8)))
  have hg31_10 : (b0_g_31 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3)[10] = u1 :=
    sub_set_ne_of (by decide) (by decide) hg30_10
  -- Step 33..36: sbfm x9 + adds x11, x9, x11 + csinc x9 + add x8, x12, x9, asr #63 -> x11 = u2, x8 = u3
  have hg33_9 : (b0_g_33 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3)[9] = subMask k1 := by
    rw [b0_g_33, sub_set_eq (by decide)]; exact sub_sbfm_asr63 hk1 hg31_9
  have hg33_11 : (b0_g_33 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3)[11] = d2 :=
    sub_set_ne_of (by decide) (by decide) (sub_set_ne_of (by decide) (by decide)
      (sub_set_ne_of (by decide) (by decide) (sub_set_ne_of (by decide) (by decide)
        (sub_set_ne_of (by decide) (by decide) (sub_set_ne_of (by decide) (by decide)
          (sub_set_ne_of (by decide) (by decide) (sub_set_ne_of (by decide) (by decide)
            (sub_set_ne_of (by decide) (by decide) (sub_set_ne_of (by decide) (by decide)
              (sub_set_ne_of (by decide) (by decide) (sub_set_ne_of (by decide) (by decide)
                (sub_set_ne_of (by decide) (by decide) (sub_set_ne_of (by decide) (by decide)
                  (sub_set_ne_of (by decide) (by decide) (sub_set_ne_of (by decide) (by decide)
                    hg16_11)))))))))))))))
  have hs34 := addsShift_eq (b0_g_33 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3) 11 9 11
  rw [sub_rd64G_lt _ 9 9 (by decide) (by decide), hg33_9,
      sub_rd64G_lt _ 11 11 (by decide) (by decide), hg33_11] at hs34
  have hc2 := sub_cAdj_limb d2 hk1
  have hg34_11 : (b0_g_34 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3)[11] = u2 := by
    rw [b0_g_34, sub_set_eq (by decide), hs34.1, hc2.1, hu2_eq]
  have hfl34 : Sail.BitVec.extractLsb (b0_fl_34 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3) 1 1 =
      BitVec.ofNat 1 (adc64 (subMask k1) d2 0).2 := hs34.2
  have hg34_9 : (b0_g_34 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3)[9] = subMask k1 :=
    sub_set_ne_of (by decide) (by decide) hg33_9
  have hg35_9 : (b0_g_35 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3)[9] = subMask k2 := by
    rw [b0_g_35, show (Conditional.Csinc.operands ⟨1, 9, 3, 9, 9⟩).Rd.toNat = 9 by decide,
        sub_set_eq (by decide),
        sub_csinc9_eq _ _ _ _ hg34_9 (sub_adc64_cout_le _ _ (Nat.zero_le 1)) hfl34, hc2.2, hk2_eq]
  have hg35_12 : (b0_g_35 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3)[12] = d3 :=
    sub_set_ne_of (by decide) (by decide) (sub_set_ne_of (by decide) (by decide)
      (sub_set_ne_of (by decide) (by decide) (sub_set_ne_of (by decide) (by decide)
        (sub_set_ne_of (by decide) (by decide) (sub_set_ne_of (by decide) (by decide)
          (sub_set_ne_of (by decide) (by decide) (sub_set_ne_of (by decide) (by decide)
            (sub_set_ne_of (by decide) (by decide) (sub_set_ne_of (by decide) (by decide)
              (sub_set_ne_of (by decide) (by decide) (sub_set_ne_of (by decide) (by decide)
                (sub_set_ne_of (by decide) (by decide) hg21_12))))))))))))
  have hg36_8 : (b0_g_36 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3)[8] = u3 := by
    rw [b0_g_36, sub_set_eq (by decide), sub_addShift_asr63 hk2 hg35_12 hg35_9, hu3_eq]
  have hg36_11 : (b0_g_36 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3)[11] = u2 :=
    sub_set_ne_of (by decide) (by decide) (sub_set_ne_of (by decide) (by decide) hg34_11)
  exact ⟨sub_block0_pres31 base g sp fl V a b 0 (by decide) (Or.inl (by decide)), hg31_8, hg31_10,
         sub_block0_pres36 base g sp fl V a b 0 (by decide) (Or.inl (by decide)), hg36_11, hg36_8,
         fun reg hr h19 h29 => sub_block0_pres36 base g sp fl V a b reg hr (Or.inr ⟨Nat.le_trans (by decide) h19, h29⟩)⟩

/-! ### 3. Public contract for `ct_fe_sub` (`pcAt base 0 → pcAt base 39`) -/

private theorem sub_low_add0 {p : BitVec 64} {n : Nat}
    (h : p.toNat + n ≤ 2 ^ 55) (hn : 8 ≤ n) :
    p.toNat + 8 ≤ 2 ^ 55 := by omega

private theorem sub_low_add8 {p : BitVec 64} {n off : Nat}
    (h : p.toNat + n ≤ 2 ^ 55) (hoff : off + 8 ≤ n) :
    (p + BitVec.ofNat 64 off).toNat + 8 ≤ 2 ^ 55 := by
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega

private theorem sub_ne_30_of_lt29 {reg : Nat} (h : reg < 29) : reg ≠ 30 := by omega

/-- Entry precondition for `ct_fe_sub(r, a, b)` at `pcAt base 0` (`SP = sp1 + 16#64`). -/
structure SubEntry (E : Env) (rPtr aPtr bPtr sp1 : BitVec 64) (a b : Limbs4)
    (s₀ s : State) : Prop where
  eq : s = s₀
  x0 : s.regs.gpr[0] = rPtr
  x1 : s.regs.gpr[1] = aPtr
  x2 : s.regs.gpr[2] = bPtr
  sp : s.regs.SP_EL0 = sp1 + 16#64
  ha : FeMemAt s aPtr a
  hb : FeMemAt s bPtr b
  haCan : FeCanonical a
  hbCan : FeCanonical b
  aRead : FeReadAccess s aPtr
  bRead : FeReadAccess s bPtr
  rRead : FeReadAccess s rPtr
  rWrite : FeWriteAccess E s rPtr
  stk : CalleeFrame.StackBudget E s sp1 16
  disjSA : ∀ j < 32, ¬ InFoot sp1 16 (aPtr + BitVec.ofNat 64 j)
  disjSB : ∀ j < 32, ¬ InFoot sp1 16 (bPtr + BitVec.ofNat 64 j)
  disjRS : ∀ j < 16, ¬ InFoot rPtr 32 (sp1 + BitVec.ofNat 64 j)

/-- Abstract callee contract for `ct_fe_norm(r)` invoked from `ct_fe_sub` at `pcAt base 37`,
stated as a genuine `Region.Contract` from `normTarget` to `retPC` (through `ret`). -/
def SubNormCalleeContract (E : Env) (normTarget retPC rPtr sp1 : BitVec 64)
    (u : Limbs4) (s₀ : State) : Prop :=
  Contract E normTarget retPC
    (fun s =>
      s.regs.gpr[0] = rPtr ∧ s.regs.gpr[30] = retPC ∧ s.regs.SP_EL0 = sp1 ∧
      (∀ reg (hr : reg < 31), 19 ≤ reg → reg < 29 → s.regs.gpr[reg] = s₀.regs.gpr[reg]) ∧
      Word64At s sp1 s₀.regs.gpr[29] ∧ Word64At s (sp1 + 8#64) s₀.regs.gpr[30] ∧
      CalleeFrame.StackBudget E s sp1 16 ∧ FeReadAccess s rPtr ∧ FeWriteAccess E s rPtr ∧
      FeMemAt s rPtr u ∧
      (∀ q : BitVec 64, Untagged q → ¬ InFoot rPtr 32 q → ¬ InFoot sp1 16 q →
        el0ReadByte? s q = el0ReadByte? s₀ q))
    (fun t =>
      t.regs.SP_EL0 = sp1 ∧
      (∀ reg (hr : reg < 31), 19 ≤ reg → reg < 29 → t.regs.gpr[reg] = s₀.regs.gpr[reg]) ∧
      Word64At t sp1 s₀.regs.gpr[29] ∧ Word64At t (sp1 + 8#64) s₀.regs.gpr[30] ∧
      CalleeFrame.StackBudget E t sp1 16 ∧ FeReadAccess t rPtr ∧ FeWriteAccess E t rPtr ∧
      FeMemAt t rPtr (feNorm u) ∧
      (∀ q : BitVec 64, Untagged q → ¬ InFoot rPtr 32 q → ¬ InFoot sp1 16 q →
        el0ReadByte? t q = el0ReadByte? s₀ q))

/-- Exit postcondition for `ct_fe_sub(r, a, b)` at `pcAt base 39` (`ret`). -/
structure SubExit (E : Env) (rPtr sp1 : BitVec 64) (a b : Limbs4) (s₀ t : State) : Prop where
  sp : t.regs.SP_EL0 = sp1 + 16#64
  callee : ∀ reg (hr : reg < 31), 19 ≤ reg → t.regs.gpr[reg] = s₀.regs.gpr[reg]
  stk : CalleeFrame.StackBudget E t sp1 16
  rRead : FeReadAccess t rPtr
  rWrite : FeWriteAccess E t rPtr
  res : FeMemAt t rPtr (feSub a b)
  memFrame : ∀ q : BitVec 64, Untagged q → ¬ InFoot rPtr 32 q → ¬ InFoot sp1 16 q →
    el0ReadByte? t q = el0ReadByte? s₀ q

/-- Full functional correctness contract for `ct_fe_sub`: from `pcAt base 0` to `pcAt base 39`
(`ret`), storing `feSub a b` at `rPtr` (requiring `FeCanonical a` and `FeCanonical b`),
restoring `sp` and `x19..x30`, and framing memory outside `rPtr[0..32)` and stack `[sp1, sp1+16)`. -/
theorem ct_fe_sub_contract (E : Env) (good : E.Safe) (hdet : FE.CodeDet E)
    (base normTarget rPtr aPtr bPtr sp1 : BitVec 64) (a b : Limbs4)
    (blWord : BitVec 32) (blImm : BitVec 26) (s₀ : State)
    (hcode : CodeAt E base)
    (hbl : CalleeFrame.BlSite E (pcAt base 37) normTarget blWord blImm)
    (hnorm : let d := sub4 a b
             let u := sub4C d.1 (if d.2 = 0 then 0#64 else BitVec.ofNat 64 feC)
             SubNormCalleeContract E normTarget (pcAt base 38) rPtr sp1 u.1 s₀) :
    Contract E (pcAt base 0) (pcAt base (count - 1))
      (SubEntry E rPtr aPtr bPtr sp1 a b s₀)
      (SubExit E rPtr sp1 a b s₀) := by
  intro s hAt hEnt
  rcases hEnt.eq.symm with rfl
  let g := s₀.regs.gpr
  let V₀ : Bytes := fun q => el0ReadByte? (seeReset s₀) q
  have halg := sub_block0_alg base g (sp1 + 16#64) none V₀ a b
  dsimp only at halg hnorm
  generalize huVal_eq : (sub4C (sub4 a b).1 (if (sub4 a b).2 = 0 then 0#64 else BitVec.ofNat 64 feC)).1 = uVal at halg hnorm
  have hsp1 : b0_sp_1 base g (sp1 + 16#64) none V₀ b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3 = sp1 :=
    sub_stpPre_off sp1
  have hg31_0 : (b0_g_31 base g (sp1 + 16#64) none V₀ b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3)[0] = rPtr :=
    halg.1.trans hEnt.x0
  have hg36_0 : (b0_g_36 base g (sp1 + 16#64) none V₀ b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3)[0] = rPtr :=
    halg.2.2.2.1.trans hEnt.x0
  -- 1. Build Block0Ok and run CtFeSubBlocks.block0 (0 .. 37)
  have hg3_1 : (b0_g_3 base g (sp1 + 16#64) none V₀ b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3)[1] = aPtr := by
    rw [b0_g_3, sub_set_ne (by decide) (by decide : 1 ≠ 29),
      b0_g_2, sub_set_ne (by decide) (by decide : 1 ≠ 11), sub_set_ne (by decide) (by decide : 1 ≠ 8)]
    exact hEnt.x1
  have hg4_2 : (b0_g_4 base g (sp1 + 16#64) none V₀ b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3)[2] = bPtr := by
    rw [b0_g_4, sub_set_ne (by decide) (by decide : 2 ≠ 10), sub_set_ne (by decide) (by decide : 2 ≠ 9),
      b0_g_3, sub_set_ne (by decide) (by decide : 2 ≠ 29),
      b0_g_2, sub_set_ne (by decide) (by decide : 2 ≠ 11), sub_set_ne (by decide) (by decide : 2 ≠ 8)]
    exact hEnt.x2
  have hg11_1 : (b0_g_11 base g (sp1 + 16#64) none V₀ b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3)[1] = aPtr := by
    rw [b0_g_11, sub_set_ne (by decide) (by decide : 1 ≠ 9),
      b0_g_10, sub_set_ne (by decide) (by decide : 1 ≠ 10),
      b0_g_9, sub_set_ne (by decide) (by decide : 1 ≠ 11),
      b0_g_8, sub_set_ne (by decide) (by decide : 1 ≠ 10),
      b0_g_7, sub_set_ne (by decide) (by decide : 1 ≠ 9),
      b0_g_6, sub_set_ne (by decide) (by decide : 1 ≠ 8),
      b0_g_5, sub_set_ne (by decide) (by decide : 1 ≠ 14), sub_set_ne (by decide) (by decide : 1 ≠ 12),
      b0_g_4, sub_set_ne (by decide) (by decide : 1 ≠ 10), sub_set_ne (by decide) (by decide : 1 ≠ 9)]
    exact hg3_1
  have hV1_a : ∀ j < 32,
      b0_V_1 base g (sp1 + 16#64) none V₀ b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3 (aPtr + BitVec.ofNat 64 j) =
      V₀ (aPtr + BitVec.ofNat 64 j) := fun j hj => by
    unfold b0_V_1; rw [sub_stpPre_off]
    exact sub_patch_miss (hEnt.disjSA j hj)
  have hV1_b : ∀ j < 32,
      b0_V_1 base g (sp1 + 16#64) none V₀ b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3 (bPtr + BitVec.ofNat 64 j) =
      V₀ (bPtr + BitVec.ofNat 64 j) := fun j hj => by
    unfold b0_V_1; rw [sub_stpPre_off]
    exact sub_patch_miss (hEnt.disjSB j hj)
  have hOk0 : Block0Ok E s₀ base g (sp1 + 16#64) none V₀ b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3 := {
    hSp_0 := hEnt.stk.alignBits 1 (by decide)
    hWr_0 := by rw [sub_stpPre_off]; exact by simpa using hEnt.stk.write16 (k := 0) (by decide)
    hAl_0 := by rw [sub_stpPre_off]; exact hEnt.stk.alignBot
    hRead_1 := by
      have haddr : baseOf g (b0_sp_1 base g (sp1 + 16#64) none V₀ b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3) 2#5 +
          LdpOffset.offset ⟨1, 0, 11, 2, 8⟩ = bPtr := by
        rw [baseOf, ite_eq_right (by decide), sub_rd64G_lt _ 2#5 2 (by decide) (by decide), hEnt.x2,
          show LdpOffset.offset ⟨1, 0, 11, 2, 8⟩ = 0#64 by decide, BitVec.add_zero]
      rw [haddr]
      exact sub_readOK_pair
        (fun j hj => by rw [hV1_b j (by omega)]; change el0ReadByte? (seeReset s₀) _ = _; rw [el0ReadByte_seeReset]; exact hEnt.hb.1 j hj)
        (fun j hj => by
          have ha8 := sub_off_add bPtr 8 j
          rw [ha8, hV1_b (8 + j) (by omega), ← ha8]
          change el0ReadByte? (seeReset s₀) _ = _; rw [el0ReadByte_seeReset]; exact hEnt.hb.2.1 j hj)
        (fun j hj => hEnt.bRead.normal j (by omega))
        (by have := hEnt.bRead.low; omega)
    hRead_3 := by
      have haddr : baseOf (b0_g_3 base g (sp1 + 16#64) none V₀ b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3)
          (b0_sp_1 base g (sp1 + 16#64) none V₀ b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3) 1#5 +
          LdpOffset.offset ⟨1, 0, 10, 1, 9⟩ = aPtr := by
        rw [baseOf, ite_eq_right (by decide), sub_rd64G_lt _ 1#5 1 (by decide) (by decide), hg3_1,
          show LdpOffset.offset ⟨1, 0, 10, 1, 9⟩ = 0#64 by decide, BitVec.add_zero]
      rw [haddr]
      exact sub_readOK_pair
        (fun j hj => by rw [hV1_a j (by omega)]; change el0ReadByte? (seeReset s₀) _ = _; rw [el0ReadByte_seeReset]; exact hEnt.ha.1 j hj)
        (fun j hj => by
          have ha8 := sub_off_add aPtr 8 j
          rw [ha8, hV1_a (8 + j) (by omega), ← ha8]
          change el0ReadByte? (seeReset s₀) _ = _; rw [el0ReadByte_seeReset]; exact hEnt.ha.2.1 j hj)
        (fun j hj => hEnt.aRead.normal j (by omega))
        (by have := hEnt.aRead.low; omega)
    hRead_4 := by
      have haddr : baseOf (b0_g_4 base g (sp1 + 16#64) none V₀ b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3)
          (b0_sp_1 base g (sp1 + 16#64) none V₀ b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3) 2#5 +
          LdpOffset.offset ⟨1, 2, 14, 2, 12⟩ = bPtr + 16#64 := by
        rw [baseOf, ite_eq_right (by decide), sub_rd64G_lt _ 2#5 2 (by decide) (by decide), hg4_2,
          show LdpOffset.offset ⟨1, 2, 14, 2, 12⟩ = 16#64 by decide]
      rw [haddr]
      exact sub_readOK_pair
        (fun j hj => by
          have ha16 := sub_off_add bPtr 16 j
          rw [ha16, hV1_b (16 + j) (by omega), ← ha16]
          change el0ReadByte? (seeReset s₀) _ = _; rw [el0ReadByte_seeReset]; exact hEnt.hb.2.2.1 j hj)
        (fun j hj => by
          have ha24 := sub_off_add2 bPtr 16 8 j
          have ha24' := sub_off_add bPtr 24 j
          rw [ha24, ha24', hV1_b (24 + j) (by omega), ← ha24']
          change el0ReadByte? (seeReset s₀) _ = _; rw [el0ReadByte_seeReset]; exact hEnt.hb.2.2.2 j hj)
        (fun j hj => by rw [sub_off_add bPtr 16 j]; exact hEnt.bRead.normal (16 + j) (by omega))
        (by have := hEnt.bRead.low; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
    hRead_11 := by
      have haddr : baseOf (b0_g_11 base g (sp1 + 16#64) none V₀ b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3)
          (b0_sp_1 base g (sp1 + 16#64) none V₀ b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3) 1#5 +
          LdpOffset.offset ⟨1, 2, 13, 1, 11⟩ = aPtr + 16#64 := by
        rw [baseOf, ite_eq_right (by decide), sub_rd64G_lt _ 1#5 1 (by decide) (by decide), hg11_1,
          show LdpOffset.offset ⟨1, 2, 13, 1, 11⟩ = 16#64 by decide]
      rw [haddr]
      exact sub_readOK_pair
        (fun j hj => by
          have ha16 := sub_off_add aPtr 16 j
          rw [ha16, hV1_a (16 + j) (by omega), ← ha16]
          change el0ReadByte? (seeReset s₀) _ = _; rw [el0ReadByte_seeReset]; exact hEnt.ha.2.2.1 j hj)
        (fun j hj => by
          have ha24 := sub_off_add2 aPtr 16 8 j
          have ha24' := sub_off_add aPtr 24 j
          rw [ha24, ha24', hV1_a (24 + j) (by omega), ← ha24']
          change el0ReadByte? (seeReset s₀) _ = _; rw [el0ReadByte_seeReset]; exact hEnt.ha.2.2.2 j hj)
        (fun j hj => by rw [sub_off_add aPtr 16 j]; exact hEnt.aRead.normal (16 + j) (by omega))
        (by have := hEnt.aRead.low; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
    hWr_31 := by
      have haddr : baseOf (b0_g_31 base g (sp1 + 16#64) none V₀ b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3)
          (b0_sp_1 base g (sp1 + 16#64) none V₀ b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3) 0#5 +
          StpOffset.offset ⟨1, 0, 10, 0, 8⟩ = rPtr := by
        rw [baseOf, ite_eq_right (by decide), sub_rd64G_lt _ 0#5 0 (by decide) (by decide), hg31_0,
          show StpOffset.offset ⟨1, 0, 10, 0, 8⟩ = 0#64 by decide, BitVec.add_zero]
      rw [haddr]
      exact ⟨⟨by simpa using hEnt.rWrite.w16 0 (by decide),
              fun q hq => hEnt.rWrite.inW16 (k := 0) (by decide) (by simpa using hq)⟩,
             fun j hj => hEnt.rRead.normal j (by omega)⟩
    hAl_31 := by
      have haddr : baseOf (b0_g_31 base g (sp1 + 16#64) none V₀ b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3)
          (b0_sp_1 base g (sp1 + 16#64) none V₀ b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3) 0#5 +
          StpOffset.offset ⟨1, 0, 10, 0, 8⟩ = rPtr := by
        rw [baseOf, ite_eq_right (by decide), sub_rd64G_lt _ 0#5 0 (by decide) (by decide), hg31_0,
          show StpOffset.offset ⟨1, 0, 10, 0, 8⟩ = 0#64 by decide, BitVec.add_zero]
      rw [haddr]; exact hEnt.rWrite.align
    hWr_36 := by
      have haddr : baseOf (b0_g_36 base g (sp1 + 16#64) none V₀ b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3)
          (b0_sp_1 base g (sp1 + 16#64) none V₀ b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3) 0#5 +
          StpOffset.offset ⟨1, 2, 8, 0, 11⟩ = rPtr + 16#64 := by
        rw [baseOf, ite_eq_right (by decide), sub_rd64G_lt _ 0#5 0 (by decide) (by decide), hg36_0,
          show StpOffset.offset ⟨1, 2, 8, 0, 11⟩ = 16#64 by decide]
      rw [haddr]
      exact ⟨⟨by simpa using hEnt.rWrite.w16 1 (by decide),
              fun q hq => hEnt.rWrite.inW16 (k := 1) (by decide) (by simpa using hq)⟩,
             fun j hj => by rw [sub_off_add rPtr 16 j]; exact hEnt.rRead.normal (16 + j) (by omega)⟩
    hAl_36 := by
      have haddr : baseOf (b0_g_36 base g (sp1 + 16#64) none V₀ b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3)
          (b0_sp_1 base g (sp1 + 16#64) none V₀ b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3) 0#5 +
          StpOffset.offset ⟨1, 2, 8, 0, 11⟩ = rPtr + 16#64 := by
        rw [baseOf, ite_eq_right (by decide), sub_rd64G_lt _ 0#5 0 (by decide) (by decide), hg36_0,
          show StpOffset.offset ⟨1, 2, 8, 0, 11⟩ = 16#64 by decide]
      rw [haddr]; exact isAligned8_add16 hEnt.rWrite.align 1
  }
  have hStart : atState s₀ g (sp1 + 16#64) none V₀ s₀ :=
    ⟨.refl _, rfl, hEnt.sp, trivial, fun _ _ => rfl⟩
  obtain ⟨n0, s37, hRun0, hAt37, hSt37⟩ :=
    block0 E good hdet s₀ base g (sp1 + 16#64) none V₀ b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3
      hcode hOk0 s₀ hAt hStart
  -- Extract post-block0 facts from hSt37
  have ⟨hWalk37, hGpr37, hSp37, _, hView37⟩ := hSt37
  have hSp37' : s37.regs.SP_EL0 = sp1 := hSp37.trans hsp1
  have haddr31 : baseOf (b0_g_31 base g (sp1 + 16#64) none V₀ b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3)
      (b0_sp_1 base g (sp1 + 16#64) none V₀ b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3) 0#5 +
      StpOffset.offset ⟨1, 0, 10, 0, 8⟩ = rPtr := by
    rw [baseOf, ite_eq_right (by decide), sub_rd64G_lt _ 0#5 0 (by decide) (by decide), hg31_0,
      show StpOffset.offset ⟨1, 0, 10, 0, 8⟩ = 0#64 by decide, BitVec.add_zero]
  have haddr36 : baseOf (b0_g_36 base g (sp1 + 16#64) none V₀ b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3)
      (b0_sp_1 base g (sp1 + 16#64) none V₀ b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3) 0#5 +
      StpOffset.offset ⟨1, 2, 8, 0, 11⟩ = rPtr + 16#64 := by
    rw [baseOf, ite_eq_right (by decide), sub_rd64G_lt _ 0#5 0 (by decide) (by decide), hg36_0,
      show StpOffset.offset ⟨1, 2, 8, 0, 11⟩ = 16#64 by decide]
  have hsd : ∀ (gv : Vector (BitVec 64) 31) (r : BitVec 5) (i : Nat) (h : r.toNat = i) (hi : i < 31),
      IsaWitness.Forms.Impl.LdstKit.storeData 64 r (IsaWitness.Release.Export.KitL1.onGpr gv) = gv[i] := by
    intro gv r i h hi
    change (if r.toNat = 31 then 0#64 else gv[r.toNat]?.getD 0) = gv[i]
    subst h; simp [Nat.ne_of_lt hi, hi]
  -- rPtr limbs at s37
  have hR_disj : ∀ j < 16, ¬ InFoot (rPtr + 16#64) 16 (rPtr + BitVec.ofNat 64 j) := by
    intro j hj ⟨i, hi, heq⟩
    have ha : (rPtr + BitVec.ofNat 64 j).toNat < 2 ^ 55 := by
      have := hEnt.rWrite.low; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    have hb : (rPtr + 16#64 + BitVec.ofNat 64 i).toNat < 2 ^ 55 := by
      have := hEnt.rWrite.low; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    have hn := tagEq_low_toNat ha hb heq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at hn; omega
  have hfe37 : FeMemAt s37 rPtr uVal := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro j hj
      rw [← el0ReadByte_seeReset, hView37 _ (CertiFFI.Card.Rules.Release.Export.KitMem.Untagged.of_lt (by have := hEnt.rWrite.low; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))]
      unfold block0_out; dsimp only; unfold b0_V_37; rw [haddr36]
      rw [sub_patch_miss (hR_disj j (by omega))]
      unfold b0_V_32; rw [haddr31, sub_patch_hit (by omega) (by decide)]
      rw [hsd _ 8#5 8 (by decide) (by decide), hsd _ 10#5 10 (by decide) (by decide), halg.2.1, halg.2.2.1, stpLE_extractLsb_lo _ _ hj]
    · intro j hj
      have ha8 := sub_off_add rPtr 8 j
      rw [← el0ReadByte_seeReset, hView37 _ (CertiFFI.Card.Rules.Release.Export.KitMem.Untagged.of_lt (by rw [ha8]; have := hEnt.rWrite.low; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))]
      unfold block0_out; dsimp only; unfold b0_V_37; rw [haddr36, ha8]
      rw [sub_patch_miss (hR_disj (8 + j) (by omega))]
      unfold b0_V_32; rw [haddr31, sub_patch_hit (by omega) (by decide)]
      rw [hsd _ 8#5 8 (by decide) (by decide), hsd _ 10#5 10 (by decide) (by decide), halg.2.1, halg.2.2.1, stpLE_extractLsb_hi _ _ hj]
    · intro j hj
      rw [← el0ReadByte_seeReset, hView37 _ (CertiFFI.Card.Rules.Release.Export.KitMem.Untagged.of_lt (by have := hEnt.rWrite.low; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))]
      unfold block0_out; dsimp only; unfold b0_V_37; rw [haddr36, sub_patch_hit (by omega) (by decide)]
      rw [hsd _ 11#5 11 (by decide) (by decide), hsd _ 8#5 8 (by decide) (by decide), halg.2.2.2.2.1, halg.2.2.2.2.2.1, stpLE_extractLsb_lo _ _ hj]
    · intro j hj
      have ha24 : rPtr + 24#64 + BitVec.ofNat 64 j = rPtr + 16#64 + BitVec.ofNat 64 (8 + j) := by
        rw [sub_off_add rPtr 24 j, sub_off_add rPtr 16 (8 + j), show 16 + (8 + j) = 24 + j by omega]
      rw [← el0ReadByte_seeReset, hView37 _ (CertiFFI.Card.Rules.Release.Export.KitMem.Untagged.of_lt (by have := hEnt.rWrite.low; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))]
      unfold block0_out; dsimp only; unfold b0_V_37; rw [haddr36, ha24, sub_patch_hit (by omega) (by decide)]
      rw [hsd _ 11#5 11 (by decide) (by decide), hsd _ 8#5 8 (by decide) (by decide), halg.2.2.2.2.1, halg.2.2.2.2.2.1, stpLE_extractLsb_hi _ _ hj]
  -- Saved x29, x30 on stack at s37
  have hS_not_r16 : ∀ j < 16, ¬ InFoot (rPtr + 16#64) 16 (sp1 + BitVec.ofNat 64 j) := fun j hj h =>
    hEnt.disjRS j hj (inFoot_sub (by omega : 16 + 16 ≤ 32) h)
  have hS_not_r0 : ∀ j < 16, ¬ InFoot rPtr 16 (sp1 + BitVec.ofNat 64 j) := fun j hj h =>
    hEnt.disjRS j hj (by rcases h with ⟨i, hi, heq⟩; exact ⟨i, by omega, heq⟩)
  have hw29_37 : Word64At s37 sp1 s₀.regs.gpr[29] := by
    intro j hj
    rw [← el0ReadByte_seeReset, hView37 _ (CertiFFI.Card.Rules.Release.Export.KitMem.Untagged.of_lt (by have := hEnt.stk.low; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))]
    unfold block0_out; dsimp only; unfold b0_V_37; rw [haddr36, sub_patch_miss (hS_not_r16 j (by omega))]
    unfold b0_V_32; rw [haddr31, sub_patch_miss (hS_not_r0 j (by omega))]
    unfold b0_V_1; rw [sub_stpPre_off, sub_patch_hit (by omega) (by decide)]
    rw [hsd _ 29#5 29 (by decide) (by decide), hsd _ 30#5 30 (by decide) (by decide), stpLE_extractLsb_lo _ _ hj]
  have hw30_37 : Word64At s37 (sp1 + 8#64) s₀.regs.gpr[30] := by
    intro j hj
    have ha8 := sub_off_add sp1 8 j
    rw [← el0ReadByte_seeReset, hView37 _ (CertiFFI.Card.Rules.Release.Export.KitMem.Untagged.of_lt (by rw [ha8]; have := hEnt.stk.low; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))]
    unfold block0_out; dsimp only; unfold b0_V_37; rw [haddr36, ha8, sub_patch_miss (hS_not_r16 (8 + j) (by omega))]
    unfold b0_V_32; rw [haddr31, sub_patch_miss (hS_not_r0 (8 + j) (by omega))]
    unfold b0_V_1; rw [sub_stpPre_off, sub_patch_hit (by omega) (by decide)]
    rw [hsd _ 29#5 29 (by decide) (by decide), hsd _ 30#5 30 (by decide) (by decide), stpLE_extractLsb_hi _ _ hj]
  -- Memory frame at s37
  have hFrame37 : ∀ q : BitVec 64, Untagged q → ¬ InFoot rPtr 32 q → ¬ InFoot sp1 16 q →
      el0ReadByte? s37 q = el0ReadByte? s₀ q := by
    intro q hlo hnotR hnotS
    rw [← el0ReadByte_seeReset, hView37 q hlo]
    unfold block0_out; dsimp only; unfold b0_V_37; rw [haddr36]
    rw [sub_patch_miss (fun h => hnotR (inFoot_sub (by omega : 16 + 16 ≤ 32) h))]
    unfold b0_V_32; rw [haddr31]
    rw [sub_patch_miss (fun ⟨i, hi, heq⟩ => hnotR ⟨i, by omega, heq⟩)]
    unfold b0_V_1; rw [sub_stpPre_off, sub_patch_miss hnotS]
    exact el0ReadByte_seeReset _ _
  -- 2. Step bl ct_fe_norm (37 -> 38) via CalleeFrame.compose_bl_call + hnorm
  have hBlContract : Contract E (pcAt base 37) (pcAt base 38)
      (fun u => u = s37)
      (fun t =>
        t.regs.SP_EL0 = sp1 ∧
        (∀ reg (hr : reg < 31), 19 ≤ reg → reg < 29 → t.regs.gpr[reg] = s₀.regs.gpr[reg]) ∧
        Word64At t sp1 s₀.regs.gpr[29] ∧ Word64At t (sp1 + 8#64) s₀.regs.gpr[30] ∧
        CalleeFrame.StackBudget E t sp1 16 ∧ FeReadAccess t rPtr ∧ FeWriteAccess E t rPtr ∧
        FeMemAt t rPtr (feNorm uVal) ∧
        (∀ q : BitVec 64, Untagged q → ¬ InFoot rPtr 32 q → ¬ InFoot sp1 16 q →
          el0ReadByte? t q = el0ReadByte? s₀ q)) := by
    rw [← sub_pcAt_succ base 37]
    refine CalleeFrame.compose_bl_call good hdet hbl ?_ (sub_pcAt_succ base 37 ▸ hnorm) (fun t ht => ht)
    intro u v hpcU hu rv hw _
    rcases hu.symm with rfl
    have hframe : ∀ q : BitVec 64, q.getLsbD 55 = false → el0ReadByte? v q = el0ReadByte? (seeReset s37) q :=
      fun q _ => rv.frame q
    have hlow16 := hEnt.stk.low
    have hlowR := hEnt.rWrite.low
    refine ⟨
      by rw [rv.gpr, Vector.getElem_set]; change s37.regs.gpr[0] = rPtr; rw [hGpr37]; exact hg36_0,
      by rw [rv.gpr, Vector.getElem_set]; simp only [↓reduceIte, hpcU],
      rv.sp.trans hSp37',
      fun reg hreg h19 h29 => by
        rw [rv.gpr, Vector.getElem_set, ite_eq_right (Ne.symm (sub_ne_30_of_lt29 h29)), hGpr37]
        exact halg.2.2.2.2.2.2 reg hreg h19 h29,
      word64At_frame_of_noWrite hframe (sub_low_add0 hlow16 (by decide)) hw29_37,
      word64At_frame_of_noWrite hframe (sub_low_add8 (off := 8) hlow16 (by decide)) hw30_37,
      (hEnt.stk.carry hWalk37).carry hw,
      (hEnt.rRead.carry hWalk37).carry hw,
      (hEnt.rWrite.carry hWalk37).carry hw,
      ⟨word64At_frame_of_noWrite hframe (sub_low_add0 hlowR (by decide)) hfe37.1,
       word64At_frame_of_noWrite hframe (sub_low_add8 (off := 8) hlowR (by decide)) hfe37.2.1,
       word64At_frame_of_noWrite hframe (sub_low_add8 (off := 16) hlowR (by decide)) hfe37.2.2.1,
       word64At_frame_of_noWrite hframe (sub_low_add8 (off := 24) hlowR (by decide)) hfe37.2.2.2⟩,
      fun q hlo hnotR hnotS => by rw [rv.frame q, el0ReadByte_seeReset, hFrame37 q hlo hnotR hnotS]⟩
  obtain ⟨n1, s38, hRun1, hAt38, hSp38, hCal38, hw29_38, hw30_38, hStk38, hRRead38, hRWrite38, hFe38, hFrame38⟩ :=
    hBlContract s37 hAt37 rfl
  -- 3. Run CtFeSubBlocks.block1 (38 .. 39) from s38
  let V₃₈ : Bytes := fun q => el0ReadByte? (seeReset s38) q
  have hOk1 : Block1Ok E s38 base s38.regs.gpr sp1 none V₃₈ s₀.regs.gpr[29] s₀.regs.gpr[30] := {
    hSp_38 := by simpa using hStk38.alignBits 0 (by decide)
    hRead_38 := sub_readOK_pair
      (fun j hj => by change el0ReadByte? (seeReset s38) _ = _; rw [el0ReadByte_seeReset]; exact hw29_38 j hj)
      (fun j hj => by change el0ReadByte? (seeReset s38) _ = _; rw [el0ReadByte_seeReset]; exact hw30_38 j hj)
      hStk38.normal hStk38.low
  }
  have hStart38 : atState s38 s38.regs.gpr sp1 none V₃₈ s38 :=
    ⟨.refl _, rfl, hSp38, trivial, fun _ _ => rfl⟩
  obtain ⟨n2, s39, hRun2, hAt39, hWalk39, hGpr39, hSp39, _, hView39⟩ :=
    block1 E good hdet s38 base s38.regs.gpr sp1 none V₃₈ s₀.regs.gpr[29] s₀.regs.gpr[30]
      hcode hOk1 s38 hAt38 hStart38
  -- 4. Compose runs & conclude SubExit using sub_clang_eq
  refine ⟨n0 + n1 + n2, s39, (hRun0.append hRun1).append hRun2, hAt39, ?_⟩
  have hfeNorm_eq : feNorm uVal = feSub a b := by
    rw [← huVal_eq]; exact sub_clang_eq hEnt.haCan hEnt.hbCan
  have hFe38' : FeMemAt s38 rPtr (feSub a b) := hfeNorm_eq ▸ hFe38
  have hViewEq : ∀ q : BitVec 64, Untagged q → el0ReadByte? s39 q = el0ReadByte? s38 q := by
    intro q hlo
    rw [← el0ReadByte_seeReset, hView39 q hlo]
    exact el0ReadByte_seeReset _ _
  have hlowR := hEnt.rWrite.low
  refine {
    sp := hSp39.trans (sub_ldpPost_off sp1)
    callee := fun reg hreg h19 => by
      rw [hGpr39]; unfold block1_out b1_g_39; dsimp only
      by_cases h30 : reg = 30
      · subst h30; rw [sub_set_eq (by decide : 30 < 31)]
      · rw [sub_set_ne hreg h30]
        by_cases h29 : reg = 29
        · subst h29; rw [sub_set_eq (by decide : 29 < 31)]
        · rw [sub_set_ne hreg h29]
          exact hCal38 reg hreg h19 (by omega)
    stk := hStk38.carry hWalk39
    rRead := hRRead38.carry hWalk39
    rWrite := hRWrite38.carry hWalk39
    res := ⟨
      fun j hj => by rw [hViewEq _ (CertiFFI.Card.Rules.Release.Export.KitMem.Untagged.of_lt (by simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))]; exact hFe38'.1 j hj,
      fun j hj => by rw [hViewEq _ (CertiFFI.Card.Rules.Release.Export.KitMem.Untagged.of_lt (by simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))]; exact hFe38'.2.1 j hj,
      fun j hj => by rw [hViewEq _ (CertiFFI.Card.Rules.Release.Export.KitMem.Untagged.of_lt (by simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))]; exact hFe38'.2.2.1 j hj,
      fun j hj => by rw [hViewEq _ (CertiFFI.Card.Rules.Release.Export.KitMem.Untagged.of_lt (by simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))]; exact hFe38'.2.2.2 j hj⟩
    memFrame := fun q hlo hnotR hnotS => by
      rw [hViewEq q hlo, hFrame38 q hlo hnotR hnotS]
  }

end CertiFFI.Programs.Signer.Function.CTKernel.FE
end
