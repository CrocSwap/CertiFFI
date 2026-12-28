/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.CTKernel.FE.Spec
public import CertiFFI.Programs.Signer.Function.CTKernel.FE.ClangBridge
public import CertiFFI.Programs.Signer.Function.CTKernel.FE.Step
public import CertiFFI.Programs.Signer.Function.CTKernel.Gen.CtFeAddBlocks

/-! Binary-to-math functional correctness contract for `ct_fe_add` (24w straight-line,
1 `bl` call to `ct_fe_norm`, 16B stack frame `[sp1, sp1 + 16)`). Joins generated
`CtFeAddBlocks.{block0, block1}` with `FE.ClangBridge.add_clang_eq` and `FE.Spec.feAdd`
via an abstract `ct_fe_norm` callee contract (`AddNormCalleeContract`). -/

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
open CertiFFI.Programs.Signer.Function.CTKernel.Gen.CtFeAdd
open CertiFFI.Programs.Signer.Function.CTKernel.Gen.CtFeAddBlocks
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

/-! ### 1. Pure `patch` / `ReadOK` / `WriteOK` helpers -/

private theorem add_patch_hit {V : Bytes} {a : BitVec 64} {n j : Nat} {f : Nat → BitVec 8}
    (hj : j < n) (hn : n < 2 ^ 64) :
    patch V a n f (a + BitVec.ofNat 64 j) = some (f j) := by
  unfold patch
  have hsub : (a + BitVec.ofNat 64 j - a).toNat = j := by
    have heq : a + BitVec.ofNat 64 j - a = BitVec.ofNat 64 j := by bv_omega
    rw [heq, BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (by omega)
  simp [hsub, hj]

private theorem add_patch_miss {V : Bytes} {a q : BitVec 64} {n : Nat} {f : Nat → BitVec 8}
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

private theorem pair16_extract_lo (lo hi : BitVec 64) {j : Nat} (hj : j < 8) :
    (pair16 lo hi).extractLsb' (8 * j) 8 = lo.extractLsb' (8 * j) 8 :=
  stpLE_extractLsb_lo lo hi hj

private theorem pair16_extract_hi (lo hi : BitVec 64) {j : Nat} (hj : 8 ≤ j) (hj16 : j < 16) :
    (pair16 lo hi).extractLsb' (8 * j) 8 = hi.extractLsb' (8 * (j - 8)) 8 := by
  have h1 := stpLE_extractLsb_hi lo hi (j := j - 8) (by omega)
  have h2 : 8 * (8 + (j - 8)) = 8 * j := by omega
  rw [← h2]; exact h1

private theorem add_readOK_pair {s₀ : State} {V : Bytes} {b lo hi : BitVec 64}
    (hlo : ∀ j < 8, V (b + BitVec.ofNat 64 j) = some (lo.extractLsb' (8 * j) 8))
    (hhi : ∀ j < 8, V (b + 8#64 + BitVec.ofNat 64 j) = some (hi.extractLsb' (8 * j) 8))
    (hnorm : ∀ j < 16, NormalLeaf (seeReset s₀) (b + BitVec.ofNat 64 j))
    (hlow : b.toNat + 16 ≤ 2 ^ 55) :
    ReadOK s₀ V b 16 (pair16 lo hi) where
  bytes := fun j hj => by
    by_cases hj8 : j < 8
    · rw [pair16_extract_lo lo hi hj8]
      exact hlo j hj8
    · rw [pair16_extract_hi lo hi (by omega) hj]
      have haddr : b + BitVec.ofNat 64 j = b + 8#64 + BitVec.ofNat 64 (j - 8) := by
        rw [BitVec.add_assoc]; congr 1
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
      rw [haddr]
      exact hhi (j - 8) (by omega)
  normal := hnorm
  low := hlow

private theorem add_stpPre_off (sp1 : BitVec 64) :
    sp1 + 16#64 + StpPre.offset ⟨1, 126, 30, 31, 29⟩ = sp1 := by
  rw [BitVec.add_assoc]
  have hz : (16#64 : BitVec 64) + StpPre.offset ⟨1, 126, 30, 31, 29⟩ = 0#64 := by decide
  rw [hz, BitVec.add_zero]

private theorem add_ldpPost_off (sp1 : BitVec 64) :
    sp1 + LdpPost.offset ⟨1, 2, 30, 31, 29⟩ = sp1 + 16#64 := rfl

private theorem add_off_add (p : BitVec 64) (off j : Nat) :
    p + BitVec.ofNat 64 off + BitVec.ofNat 64 j = p + BitVec.ofNat 64 (off + j) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

private theorem add_off_add2 (p : BitVec 64) (a b j : Nat) :
    p + BitVec.ofNat 64 a + BitVec.ofNat 64 b + BitVec.ofNat 64 j =
      p + BitVec.ofNat 64 (a + b) + BitVec.ofNat 64 j := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

private theorem add_pcAt_succ (base : BitVec 64) (i : Nat) :
    pcAt base i + 4#64 = pcAt base (i + 1) := by
  unfold pcAt
  rw [BitVec.add_assoc]; congr 1
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega

/-! ### 2. Pure algebraic evaluation of `CtFeAddBlocks.block0` -/

private abbrev addC64 : BitVec 64 := BitVec.ofNat 64 feC

private theorem add_movz_977 (g : Vector (BitVec 64) 31) :
    IsaWitness.Release.Export.KitL1.moveWideG .MoveWideOp_Z ⟨1, 0, 977, 14⟩ g = 977#64 := by
  change MoveWide.moveResult .MoveWideOp_Z 0 977 (IsaWitness.Release.Export.KitL1.rd64G 14 g) = 977#64
  unfold MoveWide.moveResult; dsimp only
  rw [ite_eq_right (by decide : ¬ (MoveWideOp.MoveWideOp_Z == MoveWideOp.MoveWideOp_K) = true)]
  decide

private theorem add_movk_feC {g : Vector (BitVec 64) 31} (h14 : g[14] = 977#64) :
    IsaWitness.Release.Export.KitL1.moveWideG .MoveWideOp_K ⟨1, 2, 1, 14⟩ g = addC64 := by
  change MoveWide.moveResult .MoveWideOp_K 2 1 (IsaWitness.Release.Export.KitL1.rd64G 14 g) = addC64
  have hrd : IsaWitness.Release.Export.KitL1.rd64G 14 g = 977#64 := by
    simp only [IsaWitness.Release.Export.KitL1.rd64G, ite_eq_right (by decide : (14 : BitVec 5).toNat ≠ 31),
      Vector.getElem?_eq_getElem (by decide : (14 : BitVec 5).toNat < 31), Option.getD_some]
    exact h14
  rw [hrd]; decide

private theorem add_rd64G_lt (g : Vector (BitVec 64) 31) (r : BitVec 5) (i : Nat)
    (h : r.toNat = i) (hi : i < 31) :
    IsaWitness.Release.Export.KitL1.rd64G r g = g[i] := by
  subst h; simp [IsaWitness.Release.Export.KitL1.rd64G, Nat.ne_of_lt hi, hi]

private theorem add_rd64G_31 (g : Vector (BitVec 64) 31) :
    IsaWitness.Release.Export.KitL1.rd64G 31 g = 0#64 := by
  simp [IsaWitness.Release.Export.KitL1.rd64G]

private theorem add_addShift_eq (g : Vector (BitVec 64) 31) (rm rn rd : BitVec 5) :
    (AddSubShift.result false false ⟨1, 0, rm, 0, rn, rd⟩ (IsaWitness.Release.Export.KitL1.onGpr g)).1 =
      IsaWitness.Release.Export.KitL1.rd64G rn g + IsaWitness.Release.Export.KitL1.rd64G rm g := by
  have h := (addsShift_eq g rm rn rd).1
  have heq : (AddSubShift.result false false ⟨1, 0, rm, 0, rn, rd⟩ (IsaWitness.Release.Export.KitL1.onGpr g)).1 =
      (AddSubShift.result true false ⟨1, 0, rm, 0, rn, rd⟩ (IsaWitness.Release.Export.KitL1.onGpr g)).1 := rfl
  rw [heq, h]
  unfold adc64
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ofNat, BitVec.toNat_add]; omega

private theorem add_carryVal_eq (g : Vector (BitVec 64) 31) (rm rn rd : BitVec 5)
    {c : Nat} (hc : c ≤ 1) :
    let res := carryVal false (AddSubCarry.Adcs.operands ⟨1, rm, rn, rd⟩) g (BitVec.ofNat 1 c)
    res.1 = (adc64 (IsaWitness.Release.Export.KitL1.rd64G rn g) (IsaWitness.Release.Export.KitL1.rd64G rm g) c).1 ∧
    Sail.BitVec.extractLsb res.2 1 1 = BitVec.ofNat 1 (adc64 (IsaWitness.Release.Export.KitL1.rd64G rn g) (IsaWitness.Release.Export.KitL1.rd64G rm g) c).2 := by
  dsimp only
  have hcv : carryVal false (AddSubCarry.Adcs.operands ⟨1, rm, rn, rd⟩) g (BitVec.ofNat 1 c) =
      ArmFull.Functions.AddWithCarry (IsaWitness.Release.Export.KitL1.rd64G rn g) (IsaWitness.Release.Export.KitL1.rd64G rm g) (BitVec.ofNat 1 c) := by
    simp [carryVal, AddSubCarry.Adcs.operands, AddSubImm.opnd2]
  rw [hcv]
  have h := addWithCarry64_eq_adc64 (IsaWitness.Release.Export.KitL1.rd64G rn g) (IsaWitness.Release.Export.KitL1.rd64G rm g) (BitVec.ofNat 1 c)
  have hcNat : (BitVec.ofNat 1 c).toNat = c := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  simpa only [hcNat] using h

private theorem add_csinc_c2 (pc : BitVec 64) (g : Vector (BitVec 64) 31) (sp : BitVec 64)
    (fl : BitVec 4) {c : Nat} (hc : c ≤ 1) (hfl : Sail.BitVec.extractLsb fl 1 1 = BitVec.ofNat 1 c) :
    IsaWitness.Release.Export.KitL1.selectU true false (Conditional.Csinc.operands ⟨0, 31, 3, 31, 12⟩) (snapRegs pc g sp fl) =
      BitVec.ofNat 64 c := by
  rw [IsaWitness.Release.Export.KitL1.selectU_val]
  have hholds : IsaWitness.Release.Export.KitL1.holdsU (Conditional.Csinc.operands ⟨0, 31, 3, 31, 12⟩).condition (snapRegs pc g sp fl) =
      (BitVec.ofNat 1 c == 0#1) := by
    change IsaWitness.Release.Export.KitL1.holdsU 3 (snapRegs pc g sp fl) = _
    rw [holdsU_3]; exact congrArg (· == 0#1) hfl
  have hcases : c = 0 ∨ c = 1 := by omega
  rcases hcases with rfl | rfl
  · rw [hholds]; rfl
  · rw [hholds]; rfl

private theorem add_csel_feC (pc : BitVec 64) (g : Vector (BitVec 64) 31) (sp : BitVec 64)
    (fl : BitVec 4) (h14 : g[14] = addC64)
    {c : Nat} (hc : c ≤ 1) (hfl : Sail.BitVec.extractLsb fl 1 1 = BitVec.ofNat 1 c) :
    IsaWitness.Release.Export.KitL1.selectU false false (Conditional.Csel.operands ⟨1, 14, 3, 31, 14⟩) (snapRegs pc g sp fl) =
      if c = 0 then 0#64 else addC64 := by
  rw [IsaWitness.Release.Export.KitL1.selectU_val]
  have hholds : IsaWitness.Release.Export.KitL1.holdsU (Conditional.Csel.operands ⟨1, 14, 3, 31, 14⟩).condition (snapRegs pc g sp fl) =
      (BitVec.ofNat 1 c == 0#1) := by
    change IsaWitness.Release.Export.KitL1.holdsU 3 (snapRegs pc g sp fl) = _
    rw [holdsU_3]; exact congrArg (· == 0#1) hfl
  have hrd14 : IsaWitness.Release.Export.KitL1.rd64G 14 (IsaWitness.Release.Export.KitL1.gprVec (snapRegs pc g sp fl)) = addC64 := by
    simp [IsaWitness.Release.Export.KitL1.rd64G, IsaWitness.Release.Export.KitL1.gprVec, snapRegs, h14]
  have hrd31 : IsaWitness.Release.Export.KitL1.rd64G 31 (IsaWitness.Release.Export.KitL1.gprVec (snapRegs pc g sp fl)) = 0#64 := by
    simp [IsaWitness.Release.Export.KitL1.rd64G]
  have hcases : c = 0 ∨ c = 1 := by omega
  rcases hcases with rfl | rfl
  · change (if true = true then if IsaWitness.Release.Export.KitL1.holdsU _ (snapRegs pc g sp fl) = true then
        IsaWitness.Release.Export.KitL1.rd64G 31 (IsaWitness.Release.Export.KitL1.gprVec (snapRegs pc g sp fl))
      else Conditional.alter false false (IsaWitness.Release.Export.KitL1.rd64G 14 (IsaWitness.Release.Export.KitL1.gprVec (snapRegs pc g sp fl))) else _) = _
    rw [hholds, hrd31]; rfl
  · change (if true = true then if IsaWitness.Release.Export.KitL1.holdsU _ (snapRegs pc g sp fl) = true then
        IsaWitness.Release.Export.KitL1.rd64G 31 (IsaWitness.Release.Export.KitL1.gprVec (snapRegs pc g sp fl))
      else Conditional.alter false false (IsaWitness.Release.Export.KitL1.rd64G 14 (IsaWitness.Release.Export.KitL1.gprVec (snapRegs pc g sp fl))) else _) = _
    rw [hholds, hrd14]; rfl

private theorem add_adc_u3_eq (x y : BitVec 64) {c2 k2 : Nat} (hc2 : c2 ≤ 1) :
    (adc64 (x + y) (BitVec.ofNat 64 c2) k2).1 = (adc64 (adc64 x y c2).1 0#64 k2).1 := by
  unfold adc64
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ofNat, BitVec.toNat_add]
  have hx := x.isLt; have hy := y.isLt
  have h1 : c2 % 2 ^ 64 = c2 := Nat.mod_eq_of_lt (by omega)
  rw [h1]
  omega

private theorem add_set_eq {g : Vector (BitVec 64) 31} {i : Nat} (hi : i < 31) (v : BitVec 64) :
    (g.setIfInBounds i v)[i] = v := by
  simp only [Vector.getElem_setIfInBounds, ↓reduceIte]

private theorem add_set_ne {g : Vector (BitVec 64) 31} {d i : Nat} (hi : i < 31)
    (hne : i ≠ d) (v : BitVec 64) : (g.setIfInBounds d v)[i] = g[i] := by
  simp only [Vector.getElem_setIfInBounds, ite_eq_right (Ne.symm hne)]

private theorem add_feAdd_comm (a b : Limbs4) : feAdd b a = feAdd a b := by
  unfold feAdd addMod
  rw [Nat.add_comm]

/-- Symbolic arithmetic output of `CtFeAddBlocks.block0`: the two `stp` pairs write
`u.1` where `u := add4C (add4 b a).1 (if (add4 b a).2 = 0 then 0 else feC)`, and
`x0` + callee-saved `x19..x28` are preserved. -/
private theorem add_block0_alg
    (base : BitVec 64) (g : Vector (BitVec 64) 31) (sp : BitVec 64)
    (fl : Option (BitVec 4)) (V : Bytes) (a b : Limbs4) :
    let s := add4 b a
    let u := add4C s.1 (if s.2 = 0 then 0#64 else addC64)
    let g16 := b0_g_16 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3
    let g20 := b0_g_20 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3
    g16[0] = g[0] ∧ g16[8] = u.1.d0 ∧ g16[10] = u.1.d1 ∧
    g20[0] = g[0] ∧ g20[9] = u.1.d2 ∧ g20[8] = u.1.d3 ∧
    (∀ reg (hr : reg < 31), 19 ≤ reg → reg < 29 → g20[reg] = g[reg]) := by
  dsimp only
  -- Track key registers step by step through b0_g_2 .. b0_g_20
  let s0 := (adc64 b.d0 a.d0 0).1; let c0 := (adc64 b.d0 a.d0 0).2
  let s1 := (adc64 b.d1 a.d1 c0).1; let c1 := (adc64 b.d1 a.d1 c0).2
  let s2 := (adc64 b.d2 a.d2 c1).1; let c2 := (adc64 b.d2 a.d2 c1).2
  let s3 := (adc64 b.d3 a.d3 c2).1; let c3 := (adc64 b.d3 a.d3 c2).2
  have hc0 : c0 ≤ 1 := by unfold c0 adc64; dsimp only; have := b.d0.isLt; have := a.d0.isLt; omega
  have hc1 : c1 ≤ 1 := by unfold c1 adc64; dsimp only; have := b.d1.isLt; have := a.d1.isLt; omega
  have hc2 : c2 ≤ 1 := by unfold c2 adc64; dsimp only; have := b.d2.isLt; have := a.d2.isLt; omega
  have hc3 : c3 ≤ 1 := by unfold c3 adc64; dsimp only; have := b.d3.isLt; have := a.d3.isLt; omega
  let cAdj : BitVec 64 := if c3 = 0 then 0#64 else addC64
  let u0 := (adc64 cAdj s0 0).1; let k0 := (adc64 cAdj s0 0).2
  let u1 := (adc64 s1 0#64 k0).1; let k1 := (adc64 s1 0#64 k0).2
  let u2 := (adc64 s2 0#64 k1).1; let k2 := (adc64 s2 0#64 k1).2
  let u3 := (adc64 s3 0#64 k2).1
  have hk0 : k0 ≤ 1 := by unfold k0 adc64; dsimp only; have := cAdj.isLt; have := s0.isLt; omega
  have hk1 : k1 ≤ 1 := by unfold k1 adc64; dsimp only; have := s1.isLt; omega
  have hk2 : k2 ≤ 1 := by unfold k2 adc64; dsimp only; have := s2.isLt; omega
  -- Commute cAdj + s0 = s0 + cAdj in u0, k0
  have hu0_comm : u0 = (adc64 s0 cAdj 0).1 := by
    unfold u0 adc64; dsimp only; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_ofNat]; omega
  have hk0_comm : k0 = (adc64 s0 cAdj 0).2 := by
    unfold k0 adc64; dsimp only; omega
  -- Helper: evaluate g7
  have hg7_0 : (b0_g_7 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3)[0] = g[0] := by
    simp [b0_g_7, b0_g_6, b0_g_5, b0_g_4, b0_g_3, b0_g_2]
  have hg7_8 : (b0_g_7 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3)[8] = b.d0 := by
    simp [b0_g_7, b0_g_6, b0_g_5, b0_g_4, b0_g_3, b0_g_2]
  have hg7_9 : (b0_g_7 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3)[9] = a.d0 := by
    simp [b0_g_7, b0_g_6, b0_g_5, b0_g_4, b0_g_3, b0_g_2]
  have hg7_10 : (b0_g_7 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3)[10] = a.d1 := by
    simp [b0_g_7, b0_g_6, b0_g_5, b0_g_4, b0_g_3, b0_g_2]
  have hg7_11 : (b0_g_7 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3)[11] = b.d1 := by
    simp [b0_g_7, b0_g_6, b0_g_5, b0_g_4, b0_g_3, b0_g_2]
  have hg7_12 : (b0_g_7 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3)[12] = b.d2 := by
    simp [b0_g_7, b0_g_6, b0_g_5, b0_g_4, b0_g_3, b0_g_2]
  have hg7_13 : (b0_g_7 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3)[13] = b.d3 := by
    simp [b0_g_7, b0_g_6, b0_g_5, b0_g_4, b0_g_3, b0_g_2]
  have hg4_14 : (b0_g_4 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3)[14] = 977#64 := by
    unfold b0_g_4 b0_g_3
    rw [add_set_ne (by decide) (by decide : 14 ≠ 10), add_set_ne (by decide) (by decide : 14 ≠ 9),
      add_set_eq (by decide)]
    exact add_movz_977 _
  have hg7_14 : (b0_g_7 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3)[14] = addC64 := by
    unfold b0_g_7 b0_g_6 b0_g_5
    rw [add_set_ne (by decide) (by decide : 14 ≠ 29), add_set_ne (by decide) (by decide : 14 ≠ 13),
      add_set_ne (by decide) (by decide : 14 ≠ 12), add_set_eq (by decide)]
    exact add_movk_feC hg4_14
  -- Step 7: adds x8, x8, x9 -> x8 = s0, C = c0
  have h8 := addsShift_eq (b0_g_7 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3) 9 8 8
  rw [add_rd64G_lt _ 8 8 (by decide) (by decide), add_rd64G_lt _ 9 9 (by decide) (by decide), hg7_8, hg7_9] at h8
  have hg8_8 : (b0_g_8 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3)[8] = s0 := by
    simp only [b0_g_8, add_set_eq (by decide : 8 < 31)]; exact h8.1
  have hfl8 : Sail.BitVec.extractLsb (b0_fl_8 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3) 1 1 =
      BitVec.ofNat 1 c0 := h8.2
  -- Step 8: adcs x10, x11, x10 -> x10 = s1, C = c1
  have h9 := add_carryVal_eq (b0_g_8 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3) 10 11 10 hc0
  rw [add_rd64G_lt _ 11 11 (by decide) (by decide), add_rd64G_lt _ 10 10 (by decide) (by decide)] at h9
  have hg8_11 : (b0_g_8 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3)[11] = b.d1 := by
    simp [b0_g_8, hg7_11]
  have hg8_10 : (b0_g_8 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3)[10] = a.d1 := by
    simp [b0_g_8, hg7_10]
  rw [hg8_11, hg8_10] at h9
  have hg9_10 : (b0_g_9 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3)[10] = s1 := by
    simp only [b0_g_9, hfl8, add_set_eq (by decide : 10 < 31)]; exact h9.1
  have hfl9 : Sail.BitVec.extractLsb (b0_fl_9 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3) 1 1 =
      BitVec.ofNat 1 c1 := by
    simp only [b0_fl_9, hfl8]; exact h9.2
  -- Step 9: ldp x9, x11, [x1, #16] -> x9 = a.d2, x11 = a.d3
  have hg10_9 : (b0_g_10 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3)[9] = a.d2 := by
    simp [b0_g_10]
  have hg10_11 : (b0_g_10 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3)[11] = a.d3 := by
    simp [b0_g_10]
  have hg10_12 : (b0_g_10 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3)[12] = b.d2 := by
    simp [b0_g_10, b0_g_9, b0_g_8, hg7_12]
  -- Step 10: adcs x9, x12, x9 -> x9 = s2, C = c2
  have h11 := add_carryVal_eq (b0_g_10 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3) 9 12 9 hc1
  rw [add_rd64G_lt _ 12 12 (by decide) (by decide), add_rd64G_lt _ 9 9 (by decide) (by decide), hg10_12, hg10_9] at h11
  have hg11_9 : (b0_g_11 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3)[9] = s2 := by
    simp only [b0_g_11, hfl9, add_set_eq (by decide : 9 < 31)]; exact h11.1
  have hfl11 : Sail.BitVec.extractLsb (b0_fl_11 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3) 1 1 =
      BitVec.ofNat 1 c2 := by
    simp only [b0_fl_11, hfl9]; exact h11.2
  -- Step 11: csinc w12, wzr, wzr, lo -> x12 = c2
  have hg12_12 : (b0_g_12 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3)[12] = BitVec.ofNat 64 c2 := by
    rw [b0_g_12, show (Conditional.Csinc.operands ⟨0, 31, 3, 31, 12⟩).Rd.toNat = 12 by decide,
      add_set_eq (by decide : 12 < 31)]
    exact add_csinc_c2 _ _ _ _ hc2 hfl11
  have hg12_13 : (b0_g_12 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3)[13] = b.d3 := by
    rw [b0_g_12, show (Conditional.Csinc.operands ⟨0, 31, 3, 31, 12⟩).Rd.toNat = 12 by decide,
      add_set_ne (by decide) (by decide : 13 ≠ 12),
      b0_g_11, add_set_ne (by decide) (by decide : 13 ≠ 9),
      b0_g_10, add_set_ne (by decide) (by decide : 13 ≠ 11), add_set_ne (by decide) (by decide : 13 ≠ 9),
      b0_g_9, add_set_ne (by decide) (by decide : 13 ≠ 10),
      b0_g_8, add_set_ne (by decide) (by decide : 13 ≠ 8)]
    exact hg7_13
  have hg12_11 : (b0_g_12 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3)[11] = a.d3 := by
    rw [b0_g_12, show (Conditional.Csinc.operands ⟨0, 31, 3, 31, 12⟩).Rd.toNat = 12 by decide,
      add_set_ne (by decide) (by decide : 11 ≠ 12),
      b0_g_11, add_set_ne (by decide) (by decide : 11 ≠ 9)]
    exact hg10_11
  -- Step 12: adcs xzr, x13, x11 -> C = c3
  have h13 := add_carryVal_eq (b0_g_12 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3) 11 13 31 hc2
  rw [add_rd64G_lt _ 13 13 (by decide) (by decide), add_rd64G_lt _ 11 11 (by decide) (by decide), hg12_13, hg12_11] at h13
  have hfl13 : Sail.BitVec.extractLsb (b0_fl_13 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3) 1 1 =
      BitVec.ofNat 1 c3 := by
    simp only [b0_fl_13, hfl11]; exact h13.2
  have hg13_14 : (b0_g_13 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3)[14] = addC64 := by
    rw [b0_g_13, add_set_ne (by decide) (by decide : 14 ≠ 31),
      b0_g_12, show (Conditional.Csinc.operands ⟨0, 31, 3, 31, 12⟩).Rd.toNat = 12 by decide,
      add_set_ne (by decide) (by decide : 14 ≠ 12),
      b0_g_11, add_set_ne (by decide) (by decide : 14 ≠ 9),
      b0_g_10, add_set_ne (by decide) (by decide : 14 ≠ 11), add_set_ne (by decide) (by decide : 14 ≠ 9),
      b0_g_9, add_set_ne (by decide) (by decide : 14 ≠ 10),
      b0_g_8, add_set_ne (by decide) (by decide : 14 ≠ 8)]
    exact hg7_14
  -- Step 13: csel x14, xzr, x14, lo -> x14 = cAdj
  have hg14_14 : (b0_g_14 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3)[14] = cAdj := by
    rw [b0_g_14, show (Conditional.Csel.operands ⟨1, 14, 3, 31, 14⟩).Rd.toNat = 14 by decide,
      add_set_eq (by decide : 14 < 31)]
    exact add_csel_feC _ _ _ _ hg13_14 hc3 hfl13
  have hg14_8 : (b0_g_14 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3)[8] = s0 := by
    rw [b0_g_14, show (Conditional.Csel.operands ⟨1, 14, 3, 31, 14⟩).Rd.toNat = 14 by decide,
      add_set_ne (by decide) (by decide : 8 ≠ 14),
      b0_g_13, add_set_ne (by decide) (by decide : 8 ≠ 31),
      b0_g_12, show (Conditional.Csinc.operands ⟨0, 31, 3, 31, 12⟩).Rd.toNat = 12 by decide,
      add_set_ne (by decide) (by decide : 8 ≠ 12),
      b0_g_11, add_set_ne (by decide) (by decide : 8 ≠ 9),
      b0_g_10, add_set_ne (by decide) (by decide : 8 ≠ 11), add_set_ne (by decide) (by decide : 8 ≠ 9),
      b0_g_9, add_set_ne (by decide) (by decide : 8 ≠ 10)]
    exact hg8_8
  -- Step 14: adds x8, x14, x8 -> x8 = u0, C = k0
  have h15 := addsShift_eq (b0_g_14 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3) 8 14 8
  rw [add_rd64G_lt _ 14 14 (by decide) (by decide), add_rd64G_lt _ 8 8 (by decide) (by decide), hg14_14, hg14_8] at h15
  have hg15_8 : (b0_g_15 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3)[8] = u0 := by
    simp only [b0_g_15, add_set_eq (by decide : 8 < 31)]; exact h15.1
  have hfl15 : Sail.BitVec.extractLsb (b0_fl_15 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3) 1 1 =
      BitVec.ofNat 1 k0 := h15.2
  have hg15_10 : (b0_g_15 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3)[10] = s1 := by
    simp [b0_g_15, b0_g_14, b0_g_13, b0_g_12, b0_g_11, b0_g_10,
      Conditional.Csel.operands, Conditional.Csinc.operands, hg9_10]
  -- Step 15: adcs x10, x10, xzr -> x10 = u1, C = k1
  have h16 := add_carryVal_eq (b0_g_15 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3) 31 10 10 hk0
  rw [add_rd64G_lt _ 10 10 (by decide) (by decide), add_rd64G_31, hg15_10] at h16
  have hg16_10 : (b0_g_16 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3)[10] = u1 := by
    simp only [b0_g_16, hfl15, add_set_eq (by decide : 10 < 31)]; exact h16.1
  have hg16_8 : (b0_g_16 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3)[8] = u0 := by
    simp [b0_g_16, hg15_8]
  have hfl16 : Sail.BitVec.extractLsb (b0_fl_16 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3) 1 1 =
      BitVec.ofNat 1 k1 := by
    simp only [b0_fl_16, hfl15]; exact h16.2
  -- Step 17: add x8, x13, x11 -> x8 = b.d3 + a.d3
  have hg16_13 : (b0_g_16 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3)[13] = b.d3 := by
    simp [b0_g_16, b0_g_15, b0_g_14, b0_g_13, Conditional.Csel.operands, hg12_13]
  have hg16_11 : (b0_g_16 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3)[11] = a.d3 := by
    simp [b0_g_16, b0_g_15, b0_g_14, b0_g_13, Conditional.Csel.operands, hg12_11]
  have hg18_8 : (b0_g_18 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3)[8] = b.d3 + a.d3 := by
    simp only [b0_g_18, add_set_eq (by decide : 8 < 31)]
    rw [add_addShift_eq, add_rd64G_lt _ 13 13 (by decide) (by decide), add_rd64G_lt _ 11 11 (by decide) (by decide), hg16_13, hg16_11]
  have hg18_9 : (b0_g_18 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3)[9] = s2 := by
    simp [b0_g_18, b0_g_16, b0_g_15, b0_g_14, b0_g_13, b0_g_12,
      Conditional.Csel.operands, Conditional.Csinc.operands, hg11_9]
  -- Step 18: adcs x9, x9, xzr -> x9 = u2, C = k2
  have h19 := add_carryVal_eq (b0_g_18 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3) 31 9 9 hk1
  rw [add_rd64G_lt _ 9 9 (by decide) (by decide), add_rd64G_31, hg18_9] at h19
  have hg19_9 : (b0_g_19 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3)[9] = u2 := by
    simp only [b0_g_19, hfl16, add_set_eq (by decide : 9 < 31)]; exact h19.1
  have hfl19 : Sail.BitVec.extractLsb (b0_fl_19 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3) 1 1 =
      BitVec.ofNat 1 k2 := by
    simp only [b0_fl_19, hfl16]; exact h19.2
  have hg19_8 : (b0_g_19 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3)[8] = b.d3 + a.d3 := by
    simp [b0_g_19, hg18_8]
  have hg19_12 : (b0_g_19 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3)[12] = BitVec.ofNat 64 c2 := by
    simp [b0_g_19, b0_g_18, b0_g_16, b0_g_15, b0_g_14, b0_g_13, Conditional.Csel.operands, hg12_12]
  -- Step 19: adc x8, x8, x12 -> x8 = u3
  have h20 := add_carryVal_eq (b0_g_19 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3) 12 8 8 hk2
  rw [add_rd64G_lt _ 8 8 (by decide) (by decide), add_rd64G_lt _ 12 12 (by decide) (by decide), hg19_8, hg19_12] at h20
  have hg20_8 : (b0_g_20 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3)[8] = u3 := by
    simp only [b0_g_20, hfl19, add_set_eq (by decide : 8 < 31)]
    have hcv : carryVal false (AddSubCarry.Adc.operands ⟨1, 12, 8, 8⟩) =
        carryVal false (AddSubCarry.Adcs.operands ⟨1, 12, 8, 8⟩) := rfl
    rw [hcv, h20.1]
    exact add_adc_u3_eq b.d3 a.d3 hc2
  have hg20_9 : (b0_g_20 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3)[9] = u2 := by
    simp [b0_g_20, hg19_9]
  -- Preservation of x0 and callee-saved x19..x28
  have hg16_0 : (b0_g_16 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3)[0] = g[0] := by
    rw [b0_g_16, add_set_ne (by decide) (by decide : 0 ≠ 10),
      b0_g_15, add_set_ne (by decide) (by decide : 0 ≠ 8),
      b0_g_14, show (Conditional.Csel.operands ⟨1, 14, 3, 31, 14⟩).Rd.toNat = 14 by decide,
      add_set_ne (by decide) (by decide : 0 ≠ 14),
      b0_g_13, add_set_ne (by decide) (by decide : 0 ≠ 31),
      b0_g_12, show (Conditional.Csinc.operands ⟨0, 31, 3, 31, 12⟩).Rd.toNat = 12 by decide,
      add_set_ne (by decide) (by decide : 0 ≠ 12),
      b0_g_11, add_set_ne (by decide) (by decide : 0 ≠ 9),
      b0_g_10, add_set_ne (by decide) (by decide : 0 ≠ 11), add_set_ne (by decide) (by decide : 0 ≠ 9),
      b0_g_9, add_set_ne (by decide) (by decide : 0 ≠ 10),
      b0_g_8, add_set_ne (by decide) (by decide : 0 ≠ 8)]
    exact hg7_0
  have hg20_0 : (b0_g_20 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3)[0] = g[0] := by
    rw [b0_g_20, add_set_ne (by decide) (by decide : 0 ≠ 8),
      b0_g_19, add_set_ne (by decide) (by decide : 0 ≠ 9),
      b0_g_18, add_set_ne (by decide) (by decide : 0 ≠ 8)]
    exact hg16_0
  have hg20_cal : ∀ reg (hr : reg < 31), 19 ≤ reg → reg < 29 →
      (b0_g_20 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3)[reg] = g[reg] := by
    intro reg hr h19 h29
    have hne : ∀ d : Nat, d < 19 ∨ d ≥ 29 → reg ≠ d := fun d hd => by omega
    rw [b0_g_20, add_set_ne hr (hne 8 (by omega)),
      b0_g_19, add_set_ne hr (hne 9 (by omega)),
      b0_g_18, add_set_ne hr (hne 8 (by omega)),
      b0_g_16, add_set_ne hr (hne 10 (by omega)),
      b0_g_15, add_set_ne hr (hne 8 (by omega)),
      b0_g_14, show (Conditional.Csel.operands ⟨1, 14, 3, 31, 14⟩).Rd.toNat = 14 by decide,
      add_set_ne hr (hne 14 (by omega)),
      b0_g_13, add_set_ne hr (hne 31 (by omega)),
      b0_g_12, show (Conditional.Csinc.operands ⟨0, 31, 3, 31, 12⟩).Rd.toNat = 12 by decide,
      add_set_ne hr (hne 12 (by omega)),
      b0_g_11, add_set_ne hr (hne 9 (by omega)),
      b0_g_10, add_set_ne hr (hne 11 (by omega)), add_set_ne hr (hne 9 (by omega)),
      b0_g_9, add_set_ne hr (hne 10 (by omega)),
      b0_g_8, add_set_ne hr (hne 8 (by omega)),
      b0_g_7, add_set_ne hr (hne 29 (by omega)),
      b0_g_6, add_set_ne hr (hne 13 (by omega)), add_set_ne hr (hne 12 (by omega)),
      b0_g_5, add_set_ne hr (hne 14 (by omega)),
      b0_g_4, add_set_ne hr (hne 10 (by omega)), add_set_ne hr (hne 9 (by omega)),
      b0_g_3, add_set_ne hr (hne 14 (by omega)),
      b0_g_2, add_set_ne hr (hne 11 (by omega)), add_set_ne hr (hne 8 (by omega))]
  -- Match (u0, u1, u2, u3) to (add4C (add4 b a).1 cAdj).1
  refine ⟨hg16_0, ?_, ?_, hg20_0, ?_, ?_, hg20_cal⟩
  · rw [hg16_8]; exact hu0_comm
  · rw [hg16_10]; change (adc64 s1 0#64 k0).1 = (adc64 s1 0#64 (adc64 s0 cAdj 0).2).1; rw [hk0_comm]
  · rw [hg20_9]; change (adc64 s2 0#64 (adc64 s1 0#64 k0).2).1 = (adc64 s2 0#64 (adc64 s1 0#64 (adc64 s0 cAdj 0).2).2).1; rw [hk0_comm]
  · rw [hg20_8]; change (adc64 s3 0#64 (adc64 s2 0#64 (adc64 s1 0#64 k0).2).2).1 =
      (adc64 s3 0#64 (adc64 s2 0#64 (adc64 s1 0#64 (adc64 s0 cAdj 0).2).2).2).1; rw [hk0_comm]

/-! ### 3. Main contract for `ct_fe_add` -/

/-- Entry precondition for `ct_fe_add(r, a, b)` at `pcAt base 0` (`SP = sp1 + 16#64`). -/
structure AddEntry (E : Env) (rPtr aPtr bPtr sp1 : BitVec 64) (a b : Limbs4)
    (s₀ s : State) : Prop where
  eq : s = s₀
  x0 : s.regs.gpr[0] = rPtr
  x1 : s.regs.gpr[1] = aPtr
  x2 : s.regs.gpr[2] = bPtr
  sp : s.regs.SP_EL0 = sp1 + 16#64
  stk : CalleeFrame.StackBudget E s sp1 16
  aRead : FeReadAccess s aPtr
  bRead : FeReadAccess s bPtr
  rRead : FeReadAccess s rPtr
  rWrite : FeWriteAccess E s rPtr
  ha : FeMemAt s aPtr a
  hb : FeMemAt s bPtr b
  disjSA : ∀ j < 32, ¬ InFoot sp1 16 (aPtr + BitVec.ofNat 64 j)
  disjSB : ∀ j < 32, ¬ InFoot sp1 16 (bPtr + BitVec.ofNat 64 j)
  disjRS : ∀ j < 16, ¬ InFoot rPtr 32 (sp1 + BitVec.ofNat 64 j)

/-- Callee-contract shape for `ct_fe_norm` called from `ct_fe_add`, stated as a genuine
`Region.Contract` from `normTarget` to `retPC` (through `ret`). -/
def AddNormCalleeContract (E : Env) (normTarget retPC rPtr sp1 : BitVec 64)
    (x : Limbs4) (s₀ : State) : Prop :=
  Contract E normTarget retPC
    (fun u =>
      u.regs.gpr[0] = rPtr ∧ u.regs.gpr[30] = retPC ∧ u.regs.SP_EL0 = sp1 ∧
      (∀ reg (hr : reg < 31), 19 ≤ reg → reg < 29 → u.regs.gpr[reg] = s₀.regs.gpr[reg]) ∧
      Word64At u sp1 s₀.regs.gpr[29] ∧ Word64At u (sp1 + 8#64) s₀.regs.gpr[30] ∧
      CalleeFrame.StackBudget E u sp1 16 ∧ FeReadAccess u rPtr ∧ FeWriteAccess E u rPtr ∧
      FeMemAt u rPtr x ∧
      (∀ q : BitVec 64, Untagged q → ¬ InFoot rPtr 32 q → ¬ InFoot sp1 16 q →
        el0ReadByte? u q = el0ReadByte? s₀ q))
    (fun t =>
      t.regs.SP_EL0 = sp1 ∧
      (∀ reg (hr : reg < 31), 19 ≤ reg → reg < 29 → t.regs.gpr[reg] = s₀.regs.gpr[reg]) ∧
      Word64At t sp1 s₀.regs.gpr[29] ∧ Word64At t (sp1 + 8#64) s₀.regs.gpr[30] ∧
      CalleeFrame.StackBudget E t sp1 16 ∧ FeReadAccess t rPtr ∧ FeWriteAccess E t rPtr ∧
      FeMemAt t rPtr (feNorm x) ∧
      (∀ q : BitVec 64, Untagged q → ¬ InFoot rPtr 32 q → ¬ InFoot sp1 16 q →
        el0ReadByte? t q = el0ReadByte? s₀ q))

/-- Exit postcondition for `ct_fe_add(r, a, b)` at `pcAt base 23` (just before `ret`). -/
structure AddExit (E : Env) (rPtr sp1 : BitVec 64) (a b : Limbs4) (s₀ t : State) : Prop where
  sp : t.regs.SP_EL0 = sp1 + 16#64
  callee : ∀ reg (hr : reg < 31), 19 ≤ reg → t.regs.gpr[reg] = s₀.regs.gpr[reg]
  stk : CalleeFrame.StackBudget E t sp1 16
  rRead : FeReadAccess t rPtr
  rWrite : FeWriteAccess E t rPtr
  res : FeMemAt t rPtr (feAdd a b)
  memFrame : ∀ q : BitVec 64, Untagged q → ¬ InFoot rPtr 32 q → ¬ InFoot sp1 16 q →
    el0ReadByte? t q = el0ReadByte? s₀ q

/-- Binary-to-math functional correctness contract for `ct_fe_add` (`0 .. 23`, up to `ret`):
given `a` at `aPtr`, `b` at `bPtr` (aliasing with `rPtr` allowed; stack `[sp1, sp1 + 16)`
disjoint from `aPtr`, `bPtr`, `rPtr`), and an abstract `ct_fe_norm` callee contract at
`normTarget`, execution writes `feAdd a b` (canonical!) to `rPtr`, restores `SP` and
callee-saved `x19..x30`, and preserves all memory outside `rPtr[0..32)` and `[sp1, sp1 + 16)`. -/
theorem ct_fe_add_contract (E : Env) (good : E.Safe) (hdet : FE.CodeDet E)
    (base normTarget rPtr aPtr bPtr sp1 : BitVec 64) (a b : Limbs4)
    (blWord : BitVec 32) (blImm : BitVec 26) (s₀ : State)
    (hcode : CodeAt E base)
    (hbl : CalleeFrame.BlSite E (pcAt base 21) normTarget blWord blImm)
    (hnorm : let s := add4 b a
             let u := add4C s.1 (if s.2 = 0 then 0#64 else BitVec.ofNat 64 feC)
             AddNormCalleeContract E normTarget (pcAt base 22) rPtr sp1 u.1 s₀) :
    Contract E (pcAt base 0) (pcAt base (count - 1))
      (AddEntry E rPtr aPtr bPtr sp1 a b s₀)
      (AddExit E rPtr sp1 a b s₀) := by
  intro s hAt hEnt
  rcases hEnt.eq.symm with rfl
  let g := s₀.regs.gpr
  let V₀ : Bytes := fun q => el0ReadByte? (seeReset s₀) q
  let sAdd := add4 b a
  let uAdd := add4C sAdd.1 (if sAdd.2 = 0 then 0#64 else addC64)
  -- 1. Discharge Block0Ok and run CtFeAddBlocks.block0 (0 .. 21)
  have hsp1 : b0_sp_1 base g (sp1 + 16#64) none V₀ b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3 = sp1 :=
    add_stpPre_off sp1
  have halg := add_block0_alg base g (sp1 + 16#64) none V₀ a b
  have hg16_0 : (b0_g_16 base g (sp1 + 16#64) none V₀ b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3)[0] = rPtr := by
    rw [halg.1]; exact hEnt.x0
  have hg20_0 : (b0_g_20 base g (sp1 + 16#64) none V₀ b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3)[0] = rPtr := by
    rw [halg.2.2.2.1]; exact hEnt.x0
  have hg3_1 : (b0_g_3 base g (sp1 + 16#64) none V₀ b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3)[1] = aPtr := by
    rw [b0_g_3, add_set_ne (by decide) (by decide : 1 ≠ 14),
      b0_g_2, add_set_ne (by decide) (by decide : 1 ≠ 11), add_set_ne (by decide) (by decide : 1 ≠ 8)]
    exact hEnt.x1
  have hg5_2 : (b0_g_5 base g (sp1 + 16#64) none V₀ b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3)[2] = bPtr := by
    rw [b0_g_5, add_set_ne (by decide) (by decide : 2 ≠ 14),
      b0_g_4, add_set_ne (by decide) (by decide : 2 ≠ 10), add_set_ne (by decide) (by decide : 2 ≠ 9),
      b0_g_3, add_set_ne (by decide) (by decide : 2 ≠ 14),
      b0_g_2, add_set_ne (by decide) (by decide : 2 ≠ 11), add_set_ne (by decide) (by decide : 2 ≠ 8)]
    exact hEnt.x2
  have hg9_1 : (b0_g_9 base g (sp1 + 16#64) none V₀ b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3)[1] = aPtr := by
    rw [b0_g_9, add_set_ne (by decide) (by decide : 1 ≠ 10),
      b0_g_8, add_set_ne (by decide) (by decide : 1 ≠ 8),
      b0_g_7, add_set_ne (by decide) (by decide : 1 ≠ 29),
      b0_g_6, add_set_ne (by decide) (by decide : 1 ≠ 13), add_set_ne (by decide) (by decide : 1 ≠ 12),
      b0_g_5, add_set_ne (by decide) (by decide : 1 ≠ 14),
      b0_g_4, add_set_ne (by decide) (by decide : 1 ≠ 10), add_set_ne (by decide) (by decide : 1 ≠ 9)]
    exact hg3_1
  have hV1_a : ∀ j < 32,
      b0_V_1 base g (sp1 + 16#64) none V₀ b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3 (aPtr + BitVec.ofNat 64 j) =
      V₀ (aPtr + BitVec.ofNat 64 j) := fun j hj => by
    unfold b0_V_1; rw [add_stpPre_off]
    exact add_patch_miss (hEnt.disjSA j hj)
  have hV1_b : ∀ j < 32,
      b0_V_1 base g (sp1 + 16#64) none V₀ b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3 (bPtr + BitVec.ofNat 64 j) =
      V₀ (bPtr + BitVec.ofNat 64 j) := fun j hj => by
    unfold b0_V_1; rw [add_stpPre_off]
    exact add_patch_miss (hEnt.disjSB j hj)
  have hOk0 : Block0Ok E s₀ base g (sp1 + 16#64) none V₀ b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3 := {
    hSp_0 := hEnt.stk.alignBits 1 (by decide)
    hWr_0 := by rw [add_stpPre_off]; exact by simpa using hEnt.stk.write16 (k := 0) (by decide)
    hAl_0 := by rw [add_stpPre_off]; exact hEnt.stk.alignBot
    hRead_1 := by
      have haddr : baseOf g (b0_sp_1 base g (sp1 + 16#64) none V₀ b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3) 2#5 +
          LdpOffset.offset ⟨1, 0, 11, 2, 8⟩ = bPtr := by
        rw [baseOf, ite_eq_right (by decide), add_rd64G_lt _ 2#5 2 (by decide) (by decide), hEnt.x2,
          show LdpOffset.offset ⟨1, 0, 11, 2, 8⟩ = 0#64 by decide, BitVec.add_zero]
      rw [haddr]
      exact add_readOK_pair
        (fun j hj => by rw [hV1_b j (by omega)]; change el0ReadByte? (seeReset s₀) _ = _; rw [el0ReadByte_seeReset]; exact hEnt.hb.1 j hj)
        (fun j hj => by
          have ha8 := add_off_add bPtr 8 j
          rw [ha8, hV1_b (8 + j) (by omega), ← ha8]
          change el0ReadByte? (seeReset s₀) _ = _; rw [el0ReadByte_seeReset]; exact hEnt.hb.2.1 j hj)
        (fun j hj => hEnt.bRead.normal j (by omega))
        (by have := hEnt.bRead.low; omega)
    hRead_3 := by
      have haddr : baseOf (b0_g_3 base g (sp1 + 16#64) none V₀ b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3)
          (b0_sp_1 base g (sp1 + 16#64) none V₀ b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3) 1#5 +
          LdpOffset.offset ⟨1, 0, 10, 1, 9⟩ = aPtr := by
        rw [baseOf, ite_eq_right (by decide), add_rd64G_lt _ 1#5 1 (by decide) (by decide), hg3_1,
          show LdpOffset.offset ⟨1, 0, 10, 1, 9⟩ = 0#64 by decide, BitVec.add_zero]
      rw [haddr]
      exact add_readOK_pair
        (fun j hj => by rw [hV1_a j (by omega)]; change el0ReadByte? (seeReset s₀) _ = _; rw [el0ReadByte_seeReset]; exact hEnt.ha.1 j hj)
        (fun j hj => by
          have ha8 := add_off_add aPtr 8 j
          rw [ha8, hV1_a (8 + j) (by omega), ← ha8]
          change el0ReadByte? (seeReset s₀) _ = _; rw [el0ReadByte_seeReset]; exact hEnt.ha.2.1 j hj)
        (fun j hj => hEnt.aRead.normal j (by omega))
        (by have := hEnt.aRead.low; omega)
    hRead_5 := by
      have haddr : baseOf (b0_g_5 base g (sp1 + 16#64) none V₀ b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3)
          (b0_sp_1 base g (sp1 + 16#64) none V₀ b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3) 2#5 +
          LdpOffset.offset ⟨1, 2, 13, 2, 12⟩ = bPtr + 16#64 := by
        rw [baseOf, ite_eq_right (by decide), add_rd64G_lt _ 2#5 2 (by decide) (by decide), hg5_2,
          show LdpOffset.offset ⟨1, 2, 13, 2, 12⟩ = 16#64 by decide]
      rw [haddr]
      exact add_readOK_pair
        (fun j hj => by
          have ha16 := add_off_add bPtr 16 j
          rw [ha16, hV1_b (16 + j) (by omega), ← ha16]
          change el0ReadByte? (seeReset s₀) _ = _; rw [el0ReadByte_seeReset]; exact hEnt.hb.2.2.1 j hj)
        (fun j hj => by
          have ha24 := add_off_add2 bPtr 16 8 j
          have ha24' := add_off_add bPtr 24 j
          rw [ha24, ha24', hV1_b (24 + j) (by omega), ← ha24']
          change el0ReadByte? (seeReset s₀) _ = _; rw [el0ReadByte_seeReset]; exact hEnt.hb.2.2.2 j hj)
        (fun j hj => by rw [add_off_add bPtr 16 j]; exact hEnt.bRead.normal (16 + j) (by omega))
        (by have := hEnt.bRead.low; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
    hRead_9 := by
      have haddr : baseOf (b0_g_9 base g (sp1 + 16#64) none V₀ b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3)
          (b0_sp_1 base g (sp1 + 16#64) none V₀ b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3) 1#5 +
          LdpOffset.offset ⟨1, 2, 11, 1, 9⟩ = aPtr + 16#64 := by
        rw [baseOf, ite_eq_right (by decide), add_rd64G_lt _ 1#5 1 (by decide) (by decide), hg9_1,
          show LdpOffset.offset ⟨1, 2, 11, 1, 9⟩ = 16#64 by decide]
      rw [haddr]
      exact add_readOK_pair
        (fun j hj => by
          have ha16 := add_off_add aPtr 16 j
          rw [ha16, hV1_a (16 + j) (by omega), ← ha16]
          change el0ReadByte? (seeReset s₀) _ = _; rw [el0ReadByte_seeReset]; exact hEnt.ha.2.2.1 j hj)
        (fun j hj => by
          have ha24 := add_off_add2 aPtr 16 8 j
          have ha24' := add_off_add aPtr 24 j
          rw [ha24, ha24', hV1_a (24 + j) (by omega), ← ha24']
          change el0ReadByte? (seeReset s₀) _ = _; rw [el0ReadByte_seeReset]; exact hEnt.ha.2.2.2 j hj)
        (fun j hj => by rw [add_off_add aPtr 16 j]; exact hEnt.aRead.normal (16 + j) (by omega))
        (by have := hEnt.aRead.low; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
    hWr_16 := by
      have haddr : baseOf (b0_g_16 base g (sp1 + 16#64) none V₀ b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3)
          (b0_sp_1 base g (sp1 + 16#64) none V₀ b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3) 0#5 +
          StpOffset.offset ⟨1, 0, 10, 0, 8⟩ = rPtr := by
        rw [baseOf, ite_eq_right (by decide), add_rd64G_lt _ 0#5 0 (by decide) (by decide), hg16_0,
          show StpOffset.offset ⟨1, 0, 10, 0, 8⟩ = 0#64 by decide, BitVec.add_zero]
      rw [haddr]
      exact ⟨⟨by simpa using hEnt.rWrite.w16 0 (by decide),
              fun q hq => hEnt.rWrite.inW16 (k := 0) (by decide) (by simpa using hq)⟩,
             fun j hj => hEnt.rRead.normal j (by omega)⟩
    hAl_16 := by
      have haddr : baseOf (b0_g_16 base g (sp1 + 16#64) none V₀ b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3)
          (b0_sp_1 base g (sp1 + 16#64) none V₀ b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3) 0#5 +
          StpOffset.offset ⟨1, 0, 10, 0, 8⟩ = rPtr := by
        rw [baseOf, ite_eq_right (by decide), add_rd64G_lt _ 0#5 0 (by decide) (by decide), hg16_0,
          show StpOffset.offset ⟨1, 0, 10, 0, 8⟩ = 0#64 by decide, BitVec.add_zero]
      rw [haddr]; exact hEnt.rWrite.align
    hWr_20 := by
      have haddr : baseOf (b0_g_20 base g (sp1 + 16#64) none V₀ b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3)
          (b0_sp_1 base g (sp1 + 16#64) none V₀ b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3) 0#5 +
          StpOffset.offset ⟨1, 2, 8, 0, 9⟩ = rPtr + 16#64 := by
        rw [baseOf, ite_eq_right (by decide), add_rd64G_lt _ 0#5 0 (by decide) (by decide), hg20_0,
          show StpOffset.offset ⟨1, 2, 8, 0, 9⟩ = 16#64 by decide]
      rw [haddr]
      exact ⟨⟨by simpa using hEnt.rWrite.w16 1 (by decide),
              fun q hq => hEnt.rWrite.inW16 (k := 1) (by decide) (by simpa using hq)⟩,
             fun j hj => by rw [add_off_add rPtr 16 j]; exact hEnt.rRead.normal (16 + j) (by omega)⟩
    hAl_20 := by
      have haddr : baseOf (b0_g_20 base g (sp1 + 16#64) none V₀ b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3)
          (b0_sp_1 base g (sp1 + 16#64) none V₀ b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3) 0#5 +
          StpOffset.offset ⟨1, 2, 8, 0, 9⟩ = rPtr + 16#64 := by
        rw [baseOf, ite_eq_right (by decide), add_rd64G_lt _ 0#5 0 (by decide) (by decide), hg20_0,
          show StpOffset.offset ⟨1, 2, 8, 0, 9⟩ = 16#64 by decide]
      rw [haddr]; exact isAligned8_add16 hEnt.rWrite.align 1
  }
  have hStart : atState s₀ g (sp1 + 16#64) none V₀ s₀ :=
    ⟨.refl _, rfl, hEnt.sp, trivial, fun _ _ => rfl⟩
  obtain ⟨n0, s21, hRun0, hAt21, hSt21⟩ :=
    block0 E good hdet s₀ base g (sp1 + 16#64) none V₀ b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3
      hcode hOk0 s₀ hAt hStart
  -- Extract post-block0 facts from hSt21
  have ⟨hWalk21, hGpr21, hSp21, _, hView21⟩ := hSt21
  have hSp21' : s21.regs.SP_EL0 = sp1 := hSp21.trans hsp1
  have haddr16 : baseOf (b0_g_16 base g (sp1 + 16#64) none V₀ b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3)
      (b0_sp_1 base g (sp1 + 16#64) none V₀ b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3) 0#5 +
      StpOffset.offset ⟨1, 0, 10, 0, 8⟩ = rPtr := by
    rw [baseOf, ite_eq_right (by decide), add_rd64G_lt _ 0#5 0 (by decide) (by decide), hg16_0,
      show StpOffset.offset ⟨1, 0, 10, 0, 8⟩ = 0#64 by decide, BitVec.add_zero]
  have haddr20 : baseOf (b0_g_20 base g (sp1 + 16#64) none V₀ b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3)
      (b0_sp_1 base g (sp1 + 16#64) none V₀ b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3) 0#5 +
      StpOffset.offset ⟨1, 2, 8, 0, 9⟩ = rPtr + 16#64 := by
    rw [baseOf, ite_eq_right (by decide), add_rd64G_lt _ 0#5 0 (by decide) (by decide), hg20_0,
      show StpOffset.offset ⟨1, 2, 8, 0, 9⟩ = 16#64 by decide]
  -- Helper: storeData on KitL1.onGpr
  have hsd : ∀ (gv : Vector (BitVec 64) 31) (r : BitVec 5) (i : Nat) (h : r.toNat = i) (hi : i < 31),
      IsaWitness.Forms.Impl.LdstKit.storeData 64 r (IsaWitness.Release.Export.KitL1.onGpr gv) = gv[i] := by
    intro gv r i h hi
    change (if r.toNat = 31 then 0#64 else gv[r.toNat]?.getD 0) = gv[i]
    subst h; simp [Nat.ne_of_lt hi, hi]
  -- rPtr limbs at s21
  have hR_disj : ∀ j < 16, ¬ InFoot (rPtr + 16#64) 16 (rPtr + BitVec.ofNat 64 j) := by
    intro j hj ⟨i, hi, heq⟩
    have ha : (rPtr + BitVec.ofNat 64 j).toNat < 2 ^ 55 := by
      have := hEnt.rWrite.low; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    have hb : (rPtr + 16#64 + BitVec.ofNat 64 i).toNat < 2 ^ 55 := by
      have := hEnt.rWrite.low; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    have hn := tagEq_low_toNat ha hb heq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at hn; omega
  have hfe21 : FeMemAt s21 rPtr uAdd.1 := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro j hj
      rw [← el0ReadByte_seeReset, hView21 _ (CertiFFI.Card.Rules.Release.Export.KitMem.Untagged.of_lt (by have := hEnt.rWrite.low; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))]
      unfold block0_out; dsimp only; unfold b0_V_21; rw [haddr20]
      rw [add_patch_miss (hR_disj j (by omega))]
      unfold b0_V_17; rw [haddr16, add_patch_hit (by omega) (by decide)]
      rw [hsd _ 8#5 8 (by decide) (by decide), hsd _ 10#5 10 (by decide) (by decide), halg.2.1, halg.2.2.1, stpLE_extractLsb_lo _ _ hj]
    · intro j hj
      have ha8 := add_off_add rPtr 8 j
      rw [← el0ReadByte_seeReset, hView21 _ (CertiFFI.Card.Rules.Release.Export.KitMem.Untagged.of_lt (by rw [ha8]; have := hEnt.rWrite.low; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))]
      unfold block0_out; dsimp only; unfold b0_V_21; rw [haddr20, ha8]
      rw [add_patch_miss (hR_disj (8 + j) (by omega))]
      unfold b0_V_17; rw [haddr16, add_patch_hit (by omega) (by decide)]
      rw [hsd _ 8#5 8 (by decide) (by decide), hsd _ 10#5 10 (by decide) (by decide), halg.2.1, halg.2.2.1, stpLE_extractLsb_hi _ _ hj]
    · intro j hj
      rw [← el0ReadByte_seeReset, hView21 _ (CertiFFI.Card.Rules.Release.Export.KitMem.Untagged.of_lt (by have := hEnt.rWrite.low; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))]
      unfold block0_out; dsimp only; unfold b0_V_21; rw [haddr20, add_patch_hit (by omega) (by decide)]
      rw [hsd _ 9#5 9 (by decide) (by decide), hsd _ 8#5 8 (by decide) (by decide), halg.2.2.2.2.1, halg.2.2.2.2.2.1, stpLE_extractLsb_lo _ _ hj]
    · intro j hj
      have ha24 : rPtr + 24#64 + BitVec.ofNat 64 j = rPtr + 16#64 + BitVec.ofNat 64 (8 + j) := by
        rw [add_off_add rPtr 24 j, add_off_add rPtr 16 (8 + j), show 16 + (8 + j) = 24 + j by omega]
      rw [← el0ReadByte_seeReset, hView21 _ (CertiFFI.Card.Rules.Release.Export.KitMem.Untagged.of_lt (by have := hEnt.rWrite.low; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))]
      unfold block0_out; dsimp only; unfold b0_V_21; rw [haddr20, ha24, add_patch_hit (by omega) (by decide)]
      rw [hsd _ 9#5 9 (by decide) (by decide), hsd _ 8#5 8 (by decide) (by decide), halg.2.2.2.2.1, halg.2.2.2.2.2.1, stpLE_extractLsb_hi _ _ hj]
  -- Saved x29, x30 on stack at s21
  have hS_not_r16 : ∀ j < 16, ¬ InFoot (rPtr + 16#64) 16 (sp1 + BitVec.ofNat 64 j) := fun j hj h =>
    hEnt.disjRS j hj (inFoot_sub (by omega : 16 + 16 ≤ 32) h)
  have hS_not_r0 : ∀ j < 16, ¬ InFoot rPtr 16 (sp1 + BitVec.ofNat 64 j) := fun j hj h =>
    hEnt.disjRS j hj (by rcases h with ⟨i, hi, heq⟩; exact ⟨i, by omega, heq⟩)
  have hw29_21 : Word64At s21 sp1 s₀.regs.gpr[29] := by
    intro j hj
    rw [← el0ReadByte_seeReset, hView21 _ (CertiFFI.Card.Rules.Release.Export.KitMem.Untagged.of_lt (by have := hEnt.stk.low; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))]
    unfold block0_out; dsimp only; unfold b0_V_21; rw [haddr20, add_patch_miss (hS_not_r16 j (by omega))]
    unfold b0_V_17; rw [haddr16, add_patch_miss (hS_not_r0 j (by omega))]
    unfold b0_V_1; rw [add_stpPre_off, add_patch_hit (by omega) (by decide)]
    rw [hsd _ 29#5 29 (by decide) (by decide), hsd _ 30#5 30 (by decide) (by decide), stpLE_extractLsb_lo _ _ hj]
  have hw30_21 : Word64At s21 (sp1 + 8#64) s₀.regs.gpr[30] := by
    intro j hj
    have ha8 := add_off_add sp1 8 j
    rw [← el0ReadByte_seeReset, hView21 _ (CertiFFI.Card.Rules.Release.Export.KitMem.Untagged.of_lt (by rw [ha8]; have := hEnt.stk.low; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))]
    unfold block0_out; dsimp only; unfold b0_V_21; rw [haddr20, ha8, add_patch_miss (hS_not_r16 (8 + j) (by omega))]
    unfold b0_V_17; rw [haddr16, add_patch_miss (hS_not_r0 (8 + j) (by omega))]
    unfold b0_V_1; rw [add_stpPre_off, add_patch_hit (by omega) (by decide)]
    rw [hsd _ 29#5 29 (by decide) (by decide), hsd _ 30#5 30 (by decide) (by decide), stpLE_extractLsb_hi _ _ hj]
  -- Memory frame at s21
  have hFrame21 : ∀ q : BitVec 64, Untagged q → ¬ InFoot rPtr 32 q → ¬ InFoot sp1 16 q →
      el0ReadByte? s21 q = el0ReadByte? s₀ q := by
    intro q hlo hnotR hnotS
    rw [← el0ReadByte_seeReset, hView21 q hlo]
    unfold block0_out; dsimp only; unfold b0_V_21; rw [haddr20]
    rw [add_patch_miss (fun h => hnotR (inFoot_sub (by omega : 16 + 16 ≤ 32) h))]
    unfold b0_V_17; rw [haddr16]
    rw [add_patch_miss (fun ⟨i, hi, heq⟩ => hnotR ⟨i, by omega, heq⟩)]
    unfold b0_V_1; rw [add_stpPre_off, add_patch_miss hnotS]
    exact el0ReadByte_seeReset _ _
  -- 2. Step bl ct_fe_norm (21 -> 22) via CalleeFrame.compose_bl_call + hnorm
  have hBlContract : Contract E (pcAt base 21) (pcAt base 22)
      (fun u => u = s21)
      (fun t =>
        t.regs.SP_EL0 = sp1 ∧
        (∀ reg (hr : reg < 31), 19 ≤ reg → reg < 29 → t.regs.gpr[reg] = s₀.regs.gpr[reg]) ∧
        Word64At t sp1 s₀.regs.gpr[29] ∧ Word64At t (sp1 + 8#64) s₀.regs.gpr[30] ∧
        CalleeFrame.StackBudget E t sp1 16 ∧ FeReadAccess t rPtr ∧ FeWriteAccess E t rPtr ∧
        FeMemAt t rPtr (feNorm uAdd.1) ∧
        (∀ q : BitVec 64, Untagged q → ¬ InFoot rPtr 32 q → ¬ InFoot sp1 16 q →
          el0ReadByte? t q = el0ReadByte? s₀ q)) := by
    rw [← add_pcAt_succ base 21]
    refine CalleeFrame.compose_bl_call good hdet hbl ?_ (add_pcAt_succ base 21 ▸ hnorm) (fun t ht => ht)
    intro u v hpcU hu rv hw _
    rcases hu.symm with rfl
    have hframe : ∀ q : BitVec 64, q.getLsbD 55 = false → el0ReadByte? v q = el0ReadByte? (seeReset s21) q :=
      fun q _ => rv.frame q
    have hlow16 := hEnt.stk.low
    have hlowR := hEnt.rWrite.low
    refine ⟨
      by rw [rv.gpr, Vector.getElem_set]; change s21.regs.gpr[0] = rPtr; rw [hGpr21]; exact hg20_0,
      by rw [rv.gpr, Vector.getElem_set]; simp only [↓reduceIte, hpcU],
      rv.sp.trans hSp21',
      fun reg hreg h19 h29 => by
        rw [rv.gpr, Vector.getElem_set, ite_eq_right (by omega), hGpr21]
        exact halg.2.2.2.2.2.2 reg hreg h19 h29,
      word64At_frame_of_noWrite hframe (by omega) hw29_21,
      word64At_frame_of_noWrite hframe (by simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega) hw30_21,
      (hEnt.stk.carry hWalk21).carry hw,
      (hEnt.rRead.carry hWalk21).carry hw,
      (hEnt.rWrite.carry hWalk21).carry hw,
      ⟨word64At_frame_of_noWrite hframe (by omega) hfe21.1,
       word64At_frame_of_noWrite hframe (by simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega) hfe21.2.1,
       word64At_frame_of_noWrite hframe (by simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega) hfe21.2.2.1,
       word64At_frame_of_noWrite hframe (by simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega) hfe21.2.2.2⟩,
      fun q hlo hnotR hnotS => by rw [rv.frame q, el0ReadByte_seeReset, hFrame21 q hlo hnotR hnotS]⟩
  obtain ⟨n1, s22, hRun1, hAt22, hSp22, hCal22, hw29_22, hw30_22, hStk22, hRRead22, hRWrite22, hFe22, hFrame22⟩ :=
    hBlContract s21 hAt21 rfl
  -- 3. Run CtFeAddBlocks.block1 (22 .. 23) from s22
  let V₂₂ : Bytes := fun q => el0ReadByte? (seeReset s22) q
  have hOk1 : Block1Ok E s22 base s22.regs.gpr sp1 none V₂₂ s₀.regs.gpr[29] s₀.regs.gpr[30] := {
    hSp_22 := by simpa using hStk22.alignBits 0 (by decide)
    hRead_22 := add_readOK_pair
      (fun j hj => by change el0ReadByte? (seeReset s22) _ = _; rw [el0ReadByte_seeReset]; exact hw29_22 j hj)
      (fun j hj => by change el0ReadByte? (seeReset s22) _ = _; rw [el0ReadByte_seeReset]; exact hw30_22 j hj)
      hStk22.normal hStk22.low
  }
  have hStart22 : atState s22 s22.regs.gpr sp1 none V₂₂ s22 :=
    ⟨.refl _, rfl, hSp22, trivial, fun _ _ => rfl⟩
  obtain ⟨n2, s23, hRun2, hAt23, hWalk23, hGpr23, hSp23, _, hView23⟩ :=
    block1 E good hdet s22 base s22.regs.gpr sp1 none V₂₂ s₀.regs.gpr[29] s₀.regs.gpr[30]
      hcode hOk1 s22 hAt22 hStart22
  -- 4. Compose runs & conclude AddExit using add_clang_eq
  refine ⟨n0 + n1 + n2, s23, (hRun0.append hRun1).append hRun2, hAt23, ?_⟩
  have hfeNorm_eq : feNorm uAdd.1 = feAdd a b := by
    have h := add_clang_eq b a
    dsimp only at h
    exact h.trans (add_feAdd_comm a b)
  have hFe22' : FeMemAt s22 rPtr (feAdd a b) := hfeNorm_eq ▸ hFe22
  have hViewEq : ∀ q : BitVec 64, Untagged q → el0ReadByte? s23 q = el0ReadByte? s22 q := by
    intro q hlo
    rw [← el0ReadByte_seeReset, hView23 q hlo]
    exact el0ReadByte_seeReset _ _
  have hlowR := hEnt.rWrite.low
  refine {
    sp := hSp23.trans (add_ldpPost_off sp1)
    callee := fun reg hreg h19 => by
      rw [hGpr23]; unfold block1_out b1_g_23; dsimp only
      by_cases h30 : reg = 30
      · subst h30; rw [add_set_eq (by decide : 30 < 31)]
      · rw [add_set_ne hreg h30]
        by_cases h29 : reg = 29
        · subst h29; rw [add_set_eq (by decide : 29 < 31)]
        · rw [add_set_ne hreg h29]
          exact hCal22 reg hreg h19 (by omega)
    stk := hStk22.carry hWalk23
    rRead := hRRead22.carry hWalk23
    rWrite := hRWrite22.carry hWalk23
    res := ⟨
      fun j hj => by rw [hViewEq _ (CertiFFI.Card.Rules.Release.Export.KitMem.Untagged.of_lt (by simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))]; exact hFe22'.1 j hj,
      fun j hj => by rw [hViewEq _ (CertiFFI.Card.Rules.Release.Export.KitMem.Untagged.of_lt (by simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))]; exact hFe22'.2.1 j hj,
      fun j hj => by rw [hViewEq _ (CertiFFI.Card.Rules.Release.Export.KitMem.Untagged.of_lt (by simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))]; exact hFe22'.2.2.1 j hj,
      fun j hj => by rw [hViewEq _ (CertiFFI.Card.Rules.Release.Export.KitMem.Untagged.of_lt (by simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))]; exact hFe22'.2.2.2 j hj⟩
    memFrame := fun q hlo hnotR hnotS => by
      rw [hViewEq q hlo, hFrame22 q hlo hnotR hnotS]
  }

end CertiFFI.Programs.Signer.Function.CTKernel.FE
end
