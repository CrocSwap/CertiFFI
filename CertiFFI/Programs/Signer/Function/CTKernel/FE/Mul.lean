/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.CTKernel.FE.Spec
public import CertiFFI.Programs.Signer.Function.CTKernel.FE.Step
public import CertiFFI.Programs.Signer.Function.CTKernel.Gen.CtFeMulBlocks

/-! Binary-to-math functional correctness contract for `ct_fe_mul` (132w straight-line,
1 `bl` call to `ct_fe_norm`, 64B stack frame `[sp1, sp1 + 64)`). Joins generated
`CtFeMulBlocks.{block0, block1}` with `FE.Spec.{feNorm_val, feMul_val, feMul}` via a
5-stage `Nat`-sum proof (`p == a*b`, `fold1 == p_lo + p_hi * feC`, `u % feP == (a*b) % feP`)
and an abstract `ct_fe_norm` callee contract (`MulNormCalleeContract`). -/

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
open CertiFFI.Programs.Signer.Function.CTKernel.Gen.CtFeMul
open CertiFFI.Programs.Signer.Function.CTKernel.Gen.CtFeMulBlocks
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

/-! ### 1. Pure `patch` / `ReadOK` / `WriteOK` / `Stack64MulAccess` helpers -/

private theorem mul_patch_hit {V : Bytes} {a : BitVec 64} {n j : Nat} {f : Nat → BitVec 8}
    (hj : j < n) (hn : n < 2 ^ 64) :
    patch V a n f (a + BitVec.ofNat 64 j) = some (f j) := by
  unfold patch
  have hsub : (a + BitVec.ofNat 64 j - a).toNat = j := by
    have heq : a + BitVec.ofNat 64 j - a = BitVec.ofNat 64 j := by bv_omega
    rw [heq, BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (by omega)
  simp [hsub, hj]

private theorem mul_patch_miss {V : Bytes} {a q : BitVec 64} {n : Nat} {f : Nat → BitVec 8}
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

private theorem mul_pair16_lo (lo hi : BitVec 64) {j : Nat} (hj : j < 8) :
    (pair16 lo hi).extractLsb' (8 * j) 8 = lo.extractLsb' (8 * j) 8 :=
  stpLE_extractLsb_lo lo hi hj

private theorem mul_pair16_hi (lo hi : BitVec 64) {j : Nat} (hj : 8 ≤ j) (hj16 : j < 16) :
    (pair16 lo hi).extractLsb' (8 * j) 8 = hi.extractLsb' (8 * (j - 8)) 8 := by
  have h1 := stpLE_extractLsb_hi lo hi (j := j - 8) (by omega)
  have h2 : 8 * (8 + (j - 8)) = 8 * j := by omega
  rw [← h2]; exact h1

private theorem mul_off_add (p : BitVec 64) (off j : Nat) :
    p + BitVec.ofNat 64 off + BitVec.ofNat 64 j = p + BitVec.ofNat 64 (off + j) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

private theorem mul_off_add2 (p : BitVec 64) (a b j : Nat) :
    p + BitVec.ofNat 64 a + BitVec.ofNat 64 b + BitVec.ofNat 64 j =
      p + BitVec.ofNat 64 (a + b) + BitVec.ofNat 64 j := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

private theorem mul_readOK_pair {s₀ : State} {V : Bytes} {b lo hi : BitVec 64}
    (hlo : ∀ j < 8, V (b + BitVec.ofNat 64 j) = some (lo.extractLsb' (8 * j) 8))
    (hhi : ∀ j < 8, V (b + 8#64 + BitVec.ofNat 64 j) = some (hi.extractLsb' (8 * j) 8))
    (hnorm : ∀ j < 16, NormalLeaf (seeReset s₀) (b + BitVec.ofNat 64 j))
    (hlow : b.toNat + 16 ≤ 2 ^ 55) :
    ReadOK s₀ V b 16 (pair16 lo hi) where
  bytes := fun j hj => by
    by_cases hj8 : j < 8
    · rw [mul_pair16_lo lo hi hj8]; exact hlo j hj8
    · rw [mul_pair16_hi lo hi (by omega) hj]
      have haddr : b + BitVec.ofNat 64 j = b + 8#64 + BitVec.ofNat 64 (j - 8) := by
        rw [mul_off_add b 8 (j - 8), show 8 + (j - 8) = j by omega]
      rw [haddr]; exact hhi (j - 8) (by omega)
  normal := hnorm
  low := hlow

private theorem mul_isAligned_add16k {ptr : BitVec 64} (hal : Mem.Store.isAligned ptr 16 = true)
    (k : Nat) : Mem.Store.isAligned (ptr + BitVec.ofNat 64 (16 * k)) 16 = true := by
  unfold Mem.Store.isAligned at hal ⊢
  simp only [beq_iff_eq] at hal ⊢
  rw [BitVec.toNat_add, BitVec.toNat_ofNat]
  have h1 : 16 ∣ 2 ^ 64 := ⟨2 ^ 60, by decide⟩
  rw [Nat.mod_mod_of_dvd _ h1]; omega

private theorem mul_stpPre_off (sp1 : BitVec 64) :
    sp1 + 64#64 + StpPre.offset ⟨1, 120, 30, 31, 29⟩ = sp1 := by
  rw [BitVec.add_assoc]
  have hz : (64#64 : BitVec 64) + StpPre.offset ⟨1, 120, 30, 31, 29⟩ = 0#64 := by decide
  rw [hz, BitVec.add_zero]

private theorem mul_ldpPost_off (sp1 : BitVec 64) :
    sp1 + LdpPost.offset ⟨1, 8, 30, 31, 29⟩ = sp1 + 64#64 := rfl

private theorem mul_isAligned8_of16 {ptr : BitVec 64} (hal : Mem.Store.isAligned ptr 16 = true)
    (k : Nat) : Mem.Store.isAligned (ptr + BitVec.ofNat 64 (16 * k)) 8 = true := by
  unfold Mem.Store.isAligned at hal ⊢
  simp only [beq_iff_eq] at hal ⊢
  rw [BitVec.toNat_add, BitVec.toNat_ofNat]
  have h1 : 8 ∣ 2 ^ 64 := ⟨2 ^ 61, by decide⟩
  rw [Nat.mod_mod_of_dvd _ h1]; omega

private theorem mul_pcAt_succ (base : BitVec 64) (i : Nat) :
    pcAt base i + 4#64 = pcAt base (i + 1) := by
  unfold pcAt
  rw [BitVec.add_assoc]; congr 1
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega

/-! ### 2. Pure 1-step arithmetic evaluator lemmas (zero-tactic term wrappers) -/

private abbrev mulC64 : BitVec 64 := BitVec.ofNat 64 feC

private theorem mul_set_eq {g : Vector (BitVec 64) 31} {i : Nat} (hi : i < 31) (v : BitVec 64) :
    (g.setIfInBounds i v)[i] = v := by
  simp only [Vector.getElem_setIfInBounds, ↓reduceIte]

private theorem mul_set_ne {g : Vector (BitVec 64) 31} {d i : Nat} (hi : i < 31)
    (hne : i ≠ d) (v : BitVec 64) : (g.setIfInBounds d v)[i] = g[i] := by
  simp only [Vector.getElem_setIfInBounds, ite_eq_right (Ne.symm hne)]

private theorem mul_set_ne_of {g : Vector (BitVec 64) 31} {d i : Nat} {v x : BitVec 64}
    (hi : i < 31) (hne : i ≠ d) (h : g[i] = x) : (g.setIfInBounds d v)[i] = x := by
  rw [mul_set_ne hi hne v]; exact h

private theorem mul_rd64G_lt (g : Vector (BitVec 64) 31) (r : BitVec 5) (i : Nat)
    (h : r.toNat = i) (hi : i < 31) : IsaWitness.Release.Export.KitL1.rd64G r g = g[i] := by
  subst h; simp [IsaWitness.Release.Export.KitL1.rd64G, Nat.ne_of_lt hi, hi]

private theorem mul_rd64G_31 (g : Vector (BitVec 64) 31) : IsaWitness.Release.Export.KitL1.rd64G 31 g = 0#64 := by
  simp [IsaWitness.Release.Export.KitL1.rd64G]

private theorem mul_integer_subrange_63_0 (n : Nat) :
    ArmFull.Functions.integer_subrange (n : Int) 63 0 = BitVec.ofNat 64 n := by
  apply BitVec.eq_of_toNat_eq
  change (BitVec.extractLsb' 0 64 (BitVec.ofInt 65 (n : Int))).toNat = (BitVec.ofNat 64 n).toNat
  rw [BitVec.ofInt_natCast]
  simp only [BitVec.extractLsb', BitVec.toNat_ofNat, Nat.shiftRight_zero]
  have h1 : 2 ^ 64 ∣ 2 ^ 65 := ⟨2, by decide⟩
  rw [Nat.mod_mod_of_dvd _ h1]

private theorem mul_integer_subrange_127_64 (n : Nat) (hn : n < 2 ^ 128) :
    ArmFull.Functions.integer_subrange (n : Int) 127 64 = BitVec.ofNat 64 (n / 2 ^ 64) := by
  apply BitVec.eq_of_toNat_eq
  change (BitVec.extractLsb' 64 64 (BitVec.ofInt 129 (n : Int))).toNat = (BitVec.ofNat 64 (n / 2 ^ 64)).toNat
  rw [BitVec.ofInt_natCast]
  simp only [BitVec.extractLsb', BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
  rw [Nat.mod_eq_of_lt (by omega : n < 2 ^ 129)]

private theorem mul_umulh_eq (g : Vector (BitVec 64) 31) (rm rn rd : BitVec 5) :
    mulVal (Multiply.Umulh.op ⟨rm, rn, rd⟩) (Multiply.Umulh.operands ⟨rm, rn, rd⟩) g =
      BitVec.ofNat 64 ((IsaWitness.Release.Export.KitL1.rd64G rn g).toNat * (IsaWitness.Release.Export.KitL1.rd64G rm g).toNat / 2 ^ 64) := by
  change ArmFull.Functions.integer_subrange
      (((IsaWitness.Release.Export.KitL1.rd64G rn g).toNat : Int) * ((IsaWitness.Release.Export.KitL1.rd64G rm g).toNat : Int)) 127 64 = _
  rw [← Int.natCast_mul]
  have hlt : (IsaWitness.Release.Export.KitL1.rd64G rn g).toNat * (IsaWitness.Release.Export.KitL1.rd64G rm g).toNat < 2 ^ 128 := by
    have h1 := (IsaWitness.Release.Export.KitL1.rd64G rn g).isLt
    have h2 := (IsaWitness.Release.Export.KitL1.rd64G rm g).isLt
    exact Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_lt_of_lt h1 h2) (by decide)
  exact mul_integer_subrange_127_64 _ hlt

private theorem mul_madd0_eq (g : Vector (BitVec 64) 31) (rm rn rd : BitVec 5) :
    mulVal (Multiply.Madd.op ⟨1, rm, 31, rn, rd⟩) (Multiply.Madd.operands ⟨1, rm, 31, rn, rd⟩) g =
      BitVec.ofNat 64 ((IsaWitness.Release.Export.KitL1.rd64G rn g).toNat * (IsaWitness.Release.Export.KitL1.rd64G rm g).toNat) := by
  change ArmFull.Functions.integer_subrange
      (((IsaWitness.Release.Export.KitL1.rd64G 31 g).toNat : Int) + ((IsaWitness.Release.Export.KitL1.rd64G rn g).toNat : Int) * ((IsaWitness.Release.Export.KitL1.rd64G rm g).toNat : Int)) 63 0 = _
  rw [mul_rd64G_31, show ((0#64 : BitVec 64).toNat : Int) = 0 by decide, Int.zero_add, ← Int.natCast_mul]
  exact mul_integer_subrange_63_0 _

private theorem mul_hi_toNat (x y : BitVec 64) :
    (BitVec.ofNat 64 (x.toNat * y.toNat / 2 ^ 64)).toNat = x.toNat * y.toNat / 2 ^ 64 := by
  rw [BitVec.toNat_ofNat]
  have h1 := x.isLt; have h2 := y.isLt
  have hprod : x.toNat * y.toNat < 2 ^ 64 * 2 ^ 64 := Nat.mul_lt_mul_of_lt_of_lt h1 h2
  exact Nat.mod_eq_of_lt (Nat.div_lt_of_lt_mul hprod)

private theorem mul_lo_toNat (x y : BitVec 64) :
    (BitVec.ofNat 64 (x.toNat * y.toNat)).toNat = x.toNat * y.toNat % 2 ^ 64 := by
  rw [BitVec.toNat_ofNat]

private theorem mul_prod_le (x y : BitVec 64) :
    x.toNat * y.toNat ≤ (2 ^ 64 - 1) * (2 ^ 64 - 1) :=
  Nat.mul_le_mul (by have := x.isLt; omega) (by have := y.isLt; omega)

private theorem mul_hi_le (x y : BitVec 64) :
    (BitVec.ofNat 64 (x.toNat * y.toNat / 2 ^ 64)).toNat ≤ 2 ^ 64 - 2 := by
  rw [mul_hi_toNat]; have h := mul_prod_le x y; omega

private theorem mul_hi_feC_lt_nat (x : BitVec 64) :
    x.toNat * mulC64.toNat / 2 ^ 64 < 2 ^ 33 := by
  have hx := x.isLt
  have hc : mulC64.toNat = feC := by decide
  rw [hc]
  have h1 : x.toNat * feC ≤ (2 ^ 64 - 1) * feC := Nat.mul_le_mul_right feC (by omega)
  have h2 : (2 ^ 64 - 1) * feC / 2 ^ 64 < 2 ^ 33 := by decide
  omega

private theorem mul_lt33_add_le1 {x c y : Nat} (hx : x < 2 ^ 33) (hc : c ≤ 1) (hy : y = x + c) :
    y < 2 ^ 34 := by omega

private theorem mul_lt33_add2_le1 {x c1 c2 y z : Nat} (hx : x < 2 ^ 33) (hc1 : c1 ≤ 1) (hc2 : c2 ≤ 1)
    (hy : y = x + c1) (hz : z = y + c2) : z < 2 ^ 34 := by omega

private theorem mul_pair_nat {lo hi a b : Nat} (hlo : lo = a * b % 2 ^ 64) (hhi : hi = a * b / 2 ^ 64) :
    lo + hi * 2 ^ 64 = a * b := by rw [hlo, hhi]; omega

private theorem mul_adc64_cout_le (x y : BitVec 64) {c : Nat} (hc : c ≤ 1) :
    (adc64 x y c).2 ≤ 1 := by
  unfold adc64; dsimp only; have := x.isLt; have := y.isLt; omega

private theorem mul_adc64_nat (x y : BitVec 64) (c : Nat) :
    (adc64 x y c).1.toNat + (adc64 x y c).2 * 2 ^ 64 = x.toNat + y.toNat + c := by
  unfold adc64; dsimp only; rw [BitVec.toNat_ofNat]; omega

private theorem mul_carryVal_eq (g : Vector (BitVec 64) 31) (rm rn rd : BitVec 5)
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

private theorem mul_csinc32_eq (pc : BitVec 64) (g : Vector (BitVec 64) 31) (sp : BitVec 64)
    (fl : BitVec 4) (rd : BitVec 5) {c : Nat} (hc : c ≤ 1)
    (hfl : Sail.BitVec.extractLsb fl 1 1 = BitVec.ofNat 1 c) :
    IsaWitness.Release.Export.KitL1.selectU true false (Conditional.Csinc.operands ⟨0, 31, 3, 31, rd⟩) (snapRegs pc g sp fl) =
      BitVec.ofNat 64 c := by
  rw [IsaWitness.Release.Export.KitL1.selectU_val]
  have hholds : IsaWitness.Release.Export.KitL1.holdsU (Conditional.Csinc.operands ⟨0, 31, 3, 31, rd⟩).condition (snapRegs pc g sp fl) =
      (BitVec.ofNat 1 c == 0#1) := by
    change IsaWitness.Release.Export.KitL1.holdsU 3 (snapRegs pc g sp fl) = _
    rw [holdsU_3]; exact congrArg (· == 0#1) hfl
  have hcases : c = 0 ∨ c = 1 := by omega
  rcases hcases with rfl | rfl <;> (rw [hholds]; rfl)

private theorem mul_csinc64_eq (pc : BitVec 64) (g : Vector (BitVec 64) 31) (sp : BitVec 64)
    (fl : BitVec 4) (rn rd : BitVec 5) (i : Nat) (hr : rn.toNat = i) (hi : i < 31)
    {v : BitVec 64} (hv : g[i] = v) {c : Nat} (hc : c ≤ 1)
    (hfl : Sail.BitVec.extractLsb fl 1 1 = BitVec.ofNat 1 c) :
    IsaWitness.Release.Export.KitL1.selectU true false (Conditional.Csinc.operands ⟨1, rn, 3, rn, rd⟩) (snapRegs pc g sp fl) =
      v + BitVec.ofNat 64 c := by
  rw [IsaWitness.Release.Export.KitL1.selectU_val]
  have hholds : IsaWitness.Release.Export.KitL1.holdsU (Conditional.Csinc.operands ⟨1, rn, 3, rn, rd⟩).condition (snapRegs pc g sp fl) =
      (BitVec.ofNat 1 c == 0#1) := by
    change IsaWitness.Release.Export.KitL1.holdsU 3 (snapRegs pc g sp fl) = _
    rw [holdsU_3]; exact congrArg (· == 0#1) hfl
  have hrd : IsaWitness.Release.Export.KitL1.rd64G rn (IsaWitness.Release.Export.KitL1.gprVec (snapRegs pc g sp fl)) = v := by
    rw [mul_rd64G_lt _ rn i hr hi]
    simp only [IsaWitness.Release.Export.KitL1.gprVec, snapRegs, Vector.getElem_ofFn]; exact hv
  have hcases : c = 0 ∨ c = 1 := by omega
  rcases hcases with rfl | rfl
  · change (if true = true then if IsaWitness.Release.Export.KitL1.holdsU _ (snapRegs pc g sp fl) = true then
        IsaWitness.Release.Export.KitL1.rd64G rn (IsaWitness.Release.Export.KitL1.gprVec (snapRegs pc g sp fl))
      else Conditional.alter true false (IsaWitness.Release.Export.KitL1.rd64G rn (IsaWitness.Release.Export.KitL1.gprVec (snapRegs pc g sp fl))) else _) = _
    rw [hholds, hrd]; simp [BitVec.add_zero]
  · change (if true = true then if IsaWitness.Release.Export.KitL1.holdsU _ (snapRegs pc g sp fl) = true then
        IsaWitness.Release.Export.KitL1.rd64G rn (IsaWitness.Release.Export.KitL1.gprVec (snapRegs pc g sp fl))
      else Conditional.alter true false (IsaWitness.Release.Export.KitL1.rd64G rn (IsaWitness.Release.Export.KitL1.gprVec (snapRegs pc g sp fl))) else _) = _
    rw [hholds, hrd]; rfl

private theorem mul_ofNat_c_toNat {c : Nat} (hc : c ≤ 1) :
    (BitVec.ofNat 64 c).toNat = c := by
  rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)

private theorem mul_add_c_noov {v : BitVec 64} {c : Nat} (hv : v.toNat ≤ 2 ^ 64 - 2) (hc : c ≤ 1) :
    (v + BitVec.ofNat 64 c).toNat = v.toNat + c := by
  rw [BitVec.toNat_add, mul_ofNat_c_toNat hc]; exact Nat.mod_eq_of_lt (by omega)

private theorem mul_csel_feC (pc : BitVec 64) (g : Vector (BitVec 64) 31) (sp : BitVec 64)
    (fl : BitVec 4) (h17 : g[17] = mulC64)
    {c : Nat} (hc : c ≤ 1) (hfl : Sail.BitVec.extractLsb fl 1 1 = BitVec.ofNat 1 c) :
    IsaWitness.Release.Export.KitL1.selectU false false (Conditional.Csel.operands ⟨1, 17, 3, 31, 10⟩) (snapRegs pc g sp fl) =
      if c = 0 then 0#64 else mulC64 := by
  rw [IsaWitness.Release.Export.KitL1.selectU_val]
  have hholds : IsaWitness.Release.Export.KitL1.holdsU (Conditional.Csel.operands ⟨1, 17, 3, 31, 10⟩).condition (snapRegs pc g sp fl) =
      (BitVec.ofNat 1 c == 0#1) := by
    change IsaWitness.Release.Export.KitL1.holdsU 3 (snapRegs pc g sp fl) = _
    rw [holdsU_3]; exact congrArg (· == 0#1) hfl
  have hrd17 : IsaWitness.Release.Export.KitL1.rd64G 17 (IsaWitness.Release.Export.KitL1.gprVec (snapRegs pc g sp fl)) = mulC64 := by
    simp [IsaWitness.Release.Export.KitL1.rd64G, IsaWitness.Release.Export.KitL1.gprVec, snapRegs, h17]
  have hrd31 : IsaWitness.Release.Export.KitL1.rd64G 31 (IsaWitness.Release.Export.KitL1.gprVec (snapRegs pc g sp fl)) = 0#64 := by
    simp [IsaWitness.Release.Export.KitL1.rd64G]
  have hcases : c = 0 ∨ c = 1 := by omega
  rcases hcases with rfl | rfl
  · change (if true = true then if IsaWitness.Release.Export.KitL1.holdsU _ (snapRegs pc g sp fl) = true then
        IsaWitness.Release.Export.KitL1.rd64G 31 (IsaWitness.Release.Export.KitL1.gprVec (snapRegs pc g sp fl))
      else Conditional.alter false false (IsaWitness.Release.Export.KitL1.rd64G 17 (IsaWitness.Release.Export.KitL1.gprVec (snapRegs pc g sp fl))) else _) = _
    rw [hholds, hrd31]; rfl
  · change (if true = true then if IsaWitness.Release.Export.KitL1.holdsU _ (snapRegs pc g sp fl) = true then
        IsaWitness.Release.Export.KitL1.rd64G 31 (IsaWitness.Release.Export.KitL1.gprVec (snapRegs pc g sp fl))
      else Conditional.alter false false (IsaWitness.Release.Export.KitL1.rd64G 17 (IsaWitness.Release.Export.KitL1.gprVec (snapRegs pc g sp fl))) else _) = _
    rw [hholds, hrd17]; rfl

private theorem mul_cAdj_toNat {c : Nat} (hc : c ≤ 1) :
    (if c = 0 then (0#64 : BitVec 64) else mulC64).toNat = c * feC := by
  have hcases : c = 0 ∨ c = 1 := by omega
  rcases hcases with rfl | rfl
  · simp
  · simp [mulC64]; decide

private theorem mul_movz_977 (g : Vector (BitVec 64) 31) :
    IsaWitness.Release.Export.KitL1.moveWideG .MoveWideOp_Z ⟨1, 0, 977, 17⟩ g = 977#64 := by
  change MoveWide.moveResult .MoveWideOp_Z 0 977 (IsaWitness.Release.Export.KitL1.rd64G 17 g) = 977#64
  unfold MoveWide.moveResult; dsimp only
  rw [ite_eq_right (by decide : ¬ (MoveWideOp.MoveWideOp_Z == MoveWideOp.MoveWideOp_K) = true)]
  decide

private theorem mul_movk_feC {g : Vector (BitVec 64) 31} (h17 : g[17] = 977#64) :
    IsaWitness.Release.Export.KitL1.moveWideG .MoveWideOp_K ⟨1, 2, 1, 17⟩ g = mulC64 := by
  change MoveWide.moveResult .MoveWideOp_K 2 1 (IsaWitness.Release.Export.KitL1.rd64G 17 g) = mulC64
  have hrd : IsaWitness.Release.Export.KitL1.rd64G 17 g = 977#64 := by
    simp only [IsaWitness.Release.Export.KitL1.rd64G, ite_eq_right (by decide : (17 : BitVec 5).toNat ≠ 31),
      Vector.getElem?_eq_getElem (by decide : (17 : BitVec 5).toNat < 31), Option.getD_some]
    exact h17
  rw [hrd]; decide

-- Zero-tactic existential step wrappers (O(1) term construction!)
private theorem mul_step_umulh (g : Vector (BitVec 64) 31) (rm rn rd : BitVec 5)
    (in_ im id_ : Nat) (hrn : rn.toNat = in_) (hrm : rm.toNat = im) (_hrd : rd.toNat = id_)
    (hin : in_ < 31) (him : im < 31) (hid : id_ < 31) {vn vm : BitVec 64}
    (hn : g[in_] = vn) (hm : g[im] = vm) :
    ∃ v : BitVec 64,
      (g.setIfInBounds id_ (mulVal (Multiply.Umulh.op ⟨rm, rn, rd⟩) (Multiply.Umulh.operands ⟨rm, rn, rd⟩) g))[id_] = v ∧
      v.toNat = vn.toNat * vm.toNat / 2 ^ 64 ∧ v.toNat ≤ 2 ^ 64 - 2 :=
  ⟨BitVec.ofNat 64 (vn.toNat * vm.toNat / 2 ^ 64), by
    rw [mul_set_eq hid, mul_umulh_eq, mul_rd64G_lt g rn in_ hrn hin, mul_rd64G_lt g rm im hrm him, hn, hm],
    mul_hi_toNat vn vm, mul_hi_le vn vm⟩

private theorem mul_step_madd0 (g : Vector (BitVec 64) 31) (rm rn rd : BitVec 5)
    (in_ im id_ : Nat) (hrn : rn.toNat = in_) (hrm : rm.toNat = im) (_hrd : rd.toNat = id_)
    (hin : in_ < 31) (him : im < 31) (hid : id_ < 31) {vn vm : BitVec 64}
    (hn : g[in_] = vn) (hm : g[im] = vm) :
    ∃ v : BitVec 64,
      (g.setIfInBounds id_ (mulVal (Multiply.Madd.op ⟨1, rm, 31, rn, rd⟩) (Multiply.Madd.operands ⟨1, rm, 31, rn, rd⟩) g))[id_] = v ∧
      v.toNat = vn.toNat * vm.toNat % 2 ^ 64 :=
  ⟨BitVec.ofNat 64 (vn.toNat * vm.toNat), by
    rw [mul_set_eq hid, mul_madd0_eq, mul_rd64G_lt g rn in_ hrn hin, mul_rd64G_lt g rm im hrm him, hn, hm],
    mul_lo_toNat vn vm⟩

private theorem mul_step_adds (g : Vector (BitVec 64) 31) (rm rn rd : BitVec 5)
    (in_ im id_ : Nat) (hrn : rn.toNat = in_) (hrm : rm.toNat = im) (_hrd : rd.toNat = id_)
    (hin : in_ < 31) (him : im < 31) (hid : id_ < 31) {vn vm : BitVec 64}
    (hn : g[in_] = vn) (hm : g[im] = vm) :
    ∃ (v : BitVec 64) (c : Nat),
      (g.setIfInBounds id_ (AddSubShift.result true false (⟨1, 0, rm, 0, rn, rd⟩ : AddSubShift.Fields) (IsaWitness.Release.Export.KitL1.onGpr g)).1)[id_] = v ∧
      Sail.BitVec.extractLsb (AddSubShift.result true false (⟨1, 0, rm, 0, rn, rd⟩ : AddSubShift.Fields) (IsaWitness.Release.Export.KitL1.onGpr g)).2 1 1 = BitVec.ofNat 1 c ∧
      c ≤ 1 ∧ v.toNat + c * 2 ^ 64 = vn.toNat + vm.toNat := by
  have hs := addsShift_eq g rm rn rd
  rw [mul_rd64G_lt g rn in_ hrn hin, mul_rd64G_lt g rm im hrm him, hn, hm] at hs
  exact ⟨(adc64 vn vm 0).1, (adc64 vn vm 0).2, by rw [mul_set_eq hid]; exact hs.1, hs.2,
    mul_adc64_cout_le vn vm (Nat.zero_le 1), mul_adc64_nat vn vm 0⟩

private theorem mul_step_adcs (g : Vector (BitVec 64) 31) (fl : BitVec 4) (rm rn rd : BitVec 5)
    (in_ im id_ : Nat) (hrn : rn.toNat = in_) (hrm : rm.toNat = im) (_hrd : rd.toNat = id_)
    (hin : in_ < 31) (him : im < 31) (hid : id_ < 31) {vn vm : BitVec 64} {cin : Nat}
    (hn : g[in_] = vn) (hm : g[im] = vm) (hcin : cin ≤ 1)
    (hfl : Sail.BitVec.extractLsb fl 1 1 = BitVec.ofNat 1 cin) :
    ∃ (v : BitVec 64) (c : Nat),
      (g.setIfInBounds id_ (carryVal false (AddSubCarry.Adcs.operands ⟨1, rm, rn, rd⟩) g (Sail.BitVec.extractLsb fl 1 1)).1)[id_] = v ∧
      Sail.BitVec.extractLsb (carryVal false (AddSubCarry.Adcs.operands ⟨1, rm, rn, rd⟩) g (Sail.BitVec.extractLsb fl 1 1)).2 1 1 = BitVec.ofNat 1 c ∧
      c ≤ 1 ∧ v.toNat + c * 2 ^ 64 = vn.toNat + vm.toNat + cin := by
  have hs := mul_carryVal_eq g rm rn rd hcin
  rw [mul_rd64G_lt g rn in_ hrn hin, mul_rd64G_lt g rm im hrm him, hn, hm] at hs
  exact ⟨(adc64 vn vm cin).1, (adc64 vn vm cin).2, by rw [hfl, mul_set_eq hid]; exact hs.1,
    by rw [hfl]; exact hs.2, mul_adc64_cout_le vn vm hcin, mul_adc64_nat vn vm cin⟩

private theorem mul_step_adcs_z (g : Vector (BitVec 64) 31) (fl : BitVec 4) (rn rd : BitVec 5)
    (in_ id_ : Nat) (hrn : rn.toNat = in_) (_hrd : rd.toNat = id_)
    (hin : in_ < 31) (hid : id_ < 31) {vn : BitVec 64} {cin : Nat}
    (hn : g[in_] = vn) (hcin : cin ≤ 1)
    (hfl : Sail.BitVec.extractLsb fl 1 1 = BitVec.ofNat 1 cin) :
    ∃ (v : BitVec 64) (c : Nat),
      (g.setIfInBounds id_ (carryVal false (AddSubCarry.Adcs.operands ⟨1, 31, rn, rd⟩) g (Sail.BitVec.extractLsb fl 1 1)).1)[id_] = v ∧
      Sail.BitVec.extractLsb (carryVal false (AddSubCarry.Adcs.operands ⟨1, 31, rn, rd⟩) g (Sail.BitVec.extractLsb fl 1 1)).2 1 1 = BitVec.ofNat 1 c ∧
      c ≤ 1 ∧ v.toNat + c * 2 ^ 64 = vn.toNat + cin := by
  have hs := mul_carryVal_eq g 31 rn rd hcin
  rw [mul_rd64G_lt g rn in_ hrn hin, mul_rd64G_31, hn] at hs
  exact ⟨(adc64 vn 0#64 cin).1, (adc64 vn 0#64 cin).2, by rw [hfl, mul_set_eq hid]; exact hs.1,
    by rw [hfl]; exact hs.2, mul_adc64_cout_le vn 0#64 hcin, by simpa using mul_adc64_nat vn 0#64 cin⟩

private theorem mul_step_adcs_zz (g : Vector (BitVec 64) 31) (fl : BitVec 4) (rn : BitVec 5)
    (in_ : Nat) (hrn : rn.toNat = in_) (hin : in_ < 31) {vn : BitVec 64} {cin : Nat}
    (hn : g[in_] = vn) (hcin : cin ≤ 1)
    (hfl : Sail.BitVec.extractLsb fl 1 1 = BitVec.ofNat 1 cin) :
    ∃ (v : BitVec 64) (c : Nat),
      Sail.BitVec.extractLsb (carryVal false (AddSubCarry.Adcs.operands ⟨1, 31, rn, 31⟩) g (Sail.BitVec.extractLsb fl 1 1)).2 1 1 = BitVec.ofNat 1 c ∧
      c ≤ 1 ∧ v.toNat + c * 2 ^ 64 = vn.toNat + cin := by
  have hs := mul_carryVal_eq g 31 rn 31 hcin
  rw [mul_rd64G_lt g rn in_ hrn hin, mul_rd64G_31, hn] at hs
  exact ⟨(adc64 vn 0#64 cin).1, (adc64 vn 0#64 cin).2, by rw [hfl]; exact hs.2,
    mul_adc64_cout_le vn 0#64 hcin, by simpa using mul_adc64_nat vn 0#64 cin⟩

private theorem mul_step_adcs_xzr (g : Vector (BitVec 64) 31) (fl : BitVec 4) (rm rn : BitVec 5)
    (in_ im : Nat) (hrn : rn.toNat = in_) (hrm : rm.toNat = im) (hin : in_ < 31) (him : im < 31)
    {vn vm : BitVec 64} {cin : Nat} (hn : g[in_] = vn) (hm : g[im] = vm) (hcin : cin ≤ 1)
    (hfl : Sail.BitVec.extractLsb fl 1 1 = BitVec.ofNat 1 cin) :
    ∃ (v : BitVec 64) (c : Nat),
      Sail.BitVec.extractLsb (carryVal false (AddSubCarry.Adcs.operands ⟨1, rm, rn, 31⟩) g (Sail.BitVec.extractLsb fl 1 1)).2 1 1 = BitVec.ofNat 1 c ∧
      c ≤ 1 ∧ v.toNat + c * 2 ^ 64 = vn.toNat + vm.toNat + cin := by
  have hs := mul_carryVal_eq g rm rn 31 hcin
  rw [mul_rd64G_lt g rn in_ hrn hin, mul_rd64G_lt g rm im hrm him, hn, hm] at hs
  exact ⟨(adc64 vn vm cin).1, (adc64 vn vm cin).2, by rw [hfl]; exact hs.2,
    mul_adc64_cout_le vn vm hcin, mul_adc64_nat vn vm cin⟩

private theorem mul_step_adc (g : Vector (BitVec 64) 31) (fl : BitVec 4) (rm rn rd : BitVec 5)
    (in_ im id_ : Nat) (hrn : rn.toNat = in_) (hrm : rm.toNat = im) (_hrd : rd.toNat = id_)
    (hin : in_ < 31) (him : im < 31) (hid : id_ < 31) {vn vm : BitVec 64} {cin : Nat}
    (hn : g[in_] = vn) (hm : g[im] = vm) (hcin : cin ≤ 1)
    (hfl : Sail.BitVec.extractLsb fl 1 1 = BitVec.ofNat 1 cin) :
    ∃ (v : BitVec 64) (c : Nat),
      (g.setIfInBounds id_ (carryVal false (AddSubCarry.Adc.operands ⟨1, rm, rn, rd⟩) g (Sail.BitVec.extractLsb fl 1 1)).1)[id_] = v ∧
      v.toNat + c * 2 ^ 64 = vn.toNat + vm.toNat + cin := by
  have hs := mul_carryVal_eq g rm rn rd hcin
  rw [mul_rd64G_lt g rn in_ hrn hin, mul_rd64G_lt g rm im hrm him, hn, hm] at hs
  exact ⟨(adc64 vn vm cin).1, (adc64 vn vm cin).2,
    by rw [hfl, mul_set_eq hid]; change (carryVal false (AddSubCarry.Adcs.operands ⟨1, rm, rn, rd⟩) _ _).1 = _; exact hs.1,
    mul_adc64_nat vn vm cin⟩

private theorem mul_step_csinc32 (pc : BitVec 64) (g : Vector (BitVec 64) 31) (sp : BitVec 64)
    (fl : BitVec 4) (rd : BitVec 5) (id_ : Nat) (hrd : rd.toNat = id_) (hid : id_ < 31)
    {cin : Nat} (hcin : cin ≤ 1) (hfl : Sail.BitVec.extractLsb fl 1 1 = BitVec.ofNat 1 cin) :
    ∃ v : BitVec 64,
      (g.setIfInBounds (Conditional.Csinc.operands ⟨0, 31, 3, 31, rd⟩).Rd.toNat
        (IsaWitness.Release.Export.KitL1.selectU true false (Conditional.Csinc.operands ⟨0, 31, 3, 31, rd⟩) (snapRegs pc g sp fl)))[id_] = v ∧
      v.toNat = cin :=
  ⟨BitVec.ofNat 64 cin, by
    change (g.setIfInBounds rd.toNat _)[id_] = _
    rw [hrd, mul_set_eq hid]; exact mul_csinc32_eq pc g sp fl rd hcin hfl, mul_ofNat_c_toNat hcin⟩

private theorem mul_step_csinc64 (pc : BitVec 64) (g : Vector (BitVec 64) 31) (sp : BitVec 64)
    (fl : BitVec 4) (rn rd : BitVec 5) (in_ id_ : Nat)
    (hrn : rn.toNat = in_) (hrd : rd.toNat = id_) (hin : in_ < 31) (hid : id_ < 31)
    {vn : BitVec 64} (hn : g[in_] = vn) {cin : Nat} (hcin : cin ≤ 1)
    (hfl : Sail.BitVec.extractLsb fl 1 1 = BitVec.ofNat 1 cin) (hle : vn.toNat ≤ 2 ^ 64 - 2) :
    ∃ v : BitVec 64,
      (g.setIfInBounds (Conditional.Csinc.operands ⟨1, rn, 3, rn, rd⟩).Rd.toNat
        (IsaWitness.Release.Export.KitL1.selectU true false (Conditional.Csinc.operands ⟨1, rn, 3, rn, rd⟩) (snapRegs pc g sp fl)))[id_] = v ∧
      v.toNat = vn.toNat + cin :=
  ⟨vn + BitVec.ofNat 64 cin, by
    change (g.setIfInBounds rd.toNat _)[id_] = _
    rw [hrd, mul_set_eq hid]; exact mul_csinc64_eq pc g sp fl rn rd in_ hrn hin hn hcin hfl,
    mul_add_c_noov hle hcin⟩

private theorem mul_step_csinc64_lt34 (pc : BitVec 64) (g : Vector (BitVec 64) 31) (sp : BitVec 64)
    (fl : BitVec 4) (rn rd : BitVec 5) (in_ id_ : Nat)
    (hrn : rn.toNat = in_) (hrd : rd.toNat = id_) (hin : in_ < 31) (hid : id_ < 31)
    {vn : BitVec 64} (hn : g[in_] = vn) {cin : Nat} (hcin : cin ≤ 1)
    (hfl : Sail.BitVec.extractLsb fl 1 1 = BitVec.ofNat 1 cin) (hlt : vn.toNat < 2 ^ 34) :
    ∃ v : BitVec 64,
      (g.setIfInBounds (Conditional.Csinc.operands ⟨1, rn, 3, rn, rd⟩).Rd.toNat
        (IsaWitness.Release.Export.KitL1.selectU true false (Conditional.Csinc.operands ⟨1, rn, 3, rn, rd⟩) (snapRegs pc g sp fl)))[id_] = v ∧
      v.toNat = vn.toNat + cin :=
  mul_step_csinc64 pc g sp fl rn rd in_ id_ hrn hrd hin hid hn hcin hfl (by omega)

private theorem mul_step_csel (pc : BitVec 64) (g : Vector (BitVec 64) 31) (sp : BitVec 64)
    (fl : BitVec 4) (h17 : g[17] = mulC64) {cin : Nat} (hcin : cin ≤ 1)
    (hfl : Sail.BitVec.extractLsb fl 1 1 = BitVec.ofNat 1 cin) :
    ∃ v : BitVec 64,
      (g.setIfInBounds (Conditional.Csel.operands ⟨1, 17, 3, 31, 10⟩).Rd.toNat
        (IsaWitness.Release.Export.KitL1.selectU false false (Conditional.Csel.operands ⟨1, 17, 3, 31, 10⟩) (snapRegs pc g sp fl)))[10] = v ∧
      v.toNat = cin * feC :=
  ⟨if cin = 0 then 0#64 else mulC64, by
    change (g.setIfInBounds 10 _)[10] = _
    rw [mul_set_eq (by decide)]; exact mul_csel_feC pc g sp fl h17 hcin hfl,
    mul_cAdj_toNat hcin⟩

/-! ### 3. Pure-Nat polynomial combination lemmas (zero `b0_g_k` in context -> <10ms `omega`!) -/

private theorem mul_nat_part1
    (a0 a1 b0 b1 b2 b3
     v8 v9 v10 v11 v12 c12 v13 v14 v15 v16 c16 v17 v18 v19 v20 c20 v21 v22 v23 v24 c24 v25 v26
     v27 v28 c28 v29 v30 c30 v31 v32 v33 c33 v34 v35 c35 v36 v37 c37 v38 v40 c40 v41 c41 v43 v45 c45 v46 c46 : Nat)
    (hp8_25 : v25 + v8 * 2 ^ 64 = b0 * a0)
    (hp9_10 : v9 + v10 * 2 ^ 64 = b1 * a0)
    (hp11_13 : v11 + v13 * 2 ^ 64 = b2 * a0)
    (hp15_17 : v15 + v17 * 2 ^ 64 = b3 * a0)
    (hp19_21 : v19 + v21 * 2 ^ 64 = b0 * a1)
    (hp23_27 : v23 + v27 * 2 ^ 64 = b1 * a1) (hpr23_27 : b1 * a1 ≤ (2 ^ 64 - 1) * (2 ^ 64 - 1))
    (hp31_32 : v31 + v32 * 2 ^ 64 = b2 * a1) (hpr31_32 : b2 * a1 ≤ (2 ^ 64 - 1) * (2 ^ 64 - 1))
    (hp38_34 : v38 + v34 * 2 ^ 64 = b3 * a1) (hpr38_34 : b3 * a1 ≤ (2 ^ 64 - 1) * (2 ^ 64 - 1))
    (hn12 : v12 + c12 * 2 ^ 64 = v8 + v9)
    (hn14 : v14 = v10 + c12)
    (hn16 : v16 + c16 * 2 ^ 64 = v14 + v11)
    (hn18 : v18 = v13 + c16)
    (hn20 : v20 + c20 * 2 ^ 64 = v18 + v15)
    (hn22 : v22 = v17 + c20)
    (hn24 : v24 + c24 * 2 ^ 64 = v12 + v19)
    (hn26 : v26 = v21 + c24)
    (hn28 : v28 + c28 * 2 ^ 64 = v26 + v16)
    (hn29 : v29 = c28)
    (hn30 : v30 + c30 * 2 ^ 64 = v28 + v23)
    (hn33 : v33 + c33 * 2 ^ 64 = v29 + v27 + c30)
    (hn35 : v35 + c35 * 2 ^ 64 = v33 + v20)
    (hn36 : v36 = c35)
    (hn37 : v37 + c37 * 2 ^ 64 = v35 + v31)
    (hn40 : v40 + c40 * 2 ^ 64 = v36 + v32 + c37)
    (hn41 : v41 + c41 * 2 ^ 64 = v40 + v22)
    (hn43 : v43 = c41)
    (hn45 : v45 + c45 * 2 ^ 64 = v41 + v38)
    (hn46 : v46 + c46 * 2 ^ 64 = v43 + v34 + c45)
    (hlt16 : v16 < 2 ^ 64) (hlt20 : v20 < 2 ^ 64) (hlt22 : v22 < 2 ^ 64) (hlt26 : v26 < 2 ^ 64)
    (hlt33 : v33 < 2 ^ 64) (hlt40 : v40 < 2 ^ 64) :
    v25 + v24 * 2 ^ 64 + v30 * 2 ^ 128 + v37 * 2 ^ 192 + v45 * 2 ^ 256 + v46 * 2 ^ 320 =
      (a0 + a1 * 2 ^ 64) * (b0 + b1 * 2 ^ 64 + b2 * 2 ^ 128 + b3 * 2 ^ 192) := by
  have hc33 : c33 = 0 := by omega
  have hc40 : c40 = 0 := by omega
  have hc46 : c46 = 0 := by omega
  have hpoly : (a0 + a1 * 2 ^ 64) * (b0 + b1 * 2 ^ 64 + b2 * 2 ^ 128 + b3 * 2 ^ 192) =
      b0 * a0 + (b1 * a0 + b0 * a1) * 2 ^ 64 + (b2 * a0 + b1 * a1) * 2 ^ 128 +
      (b3 * a0 + b2 * a1) * 2 ^ 192 + (b3 * a1) * 2 ^ 256 := by
    have hr0 : a0 * (b0 + b1 * 2 ^ 64 + b2 * 2 ^ 128 + b3 * 2 ^ 192) =
        b0 * a0 + b1 * a0 * 2 ^ 64 + b2 * a0 * 2 ^ 128 + b3 * a0 * 2 ^ 192 := by
      simp only [Nat.mul_add]
      rw [Nat.mul_comm a0 b0, ← Nat.mul_assoc a0 b1, Nat.mul_comm a0 b1,
          ← Nat.mul_assoc a0 b2, Nat.mul_comm a0 b2, ← Nat.mul_assoc a0 b3, Nat.mul_comm a0 b3]
    have hr1 : a1 * 2 ^ 64 * (b0 + b1 * 2 ^ 64 + b2 * 2 ^ 128 + b3 * 2 ^ 192) =
        b0 * a1 * 2 ^ 64 + b1 * a1 * 2 ^ 128 + b2 * a1 * 2 ^ 192 + b3 * a1 * 2 ^ 256 := by
      simp only [Nat.mul_add]
      have h1 : ∀ x y k1 k2 : Nat, x * k1 * (y * k2) = y * x * (k1 * k2) := fun x y k1 k2 => by
        rw [Nat.mul_assoc, Nat.mul_left_comm k1 y k2, ← Nat.mul_assoc, Nat.mul_comm x y]
      have h3 : a1 * 2 ^ 64 * b0 = b0 * a1 * 2 ^ 64 := by rw [Nat.mul_right_comm, Nat.mul_comm a1 b0]
      simp only [h1, h3]
    rw [Nat.add_mul, hr0, hr1]; omega
  rw [hpoly]; omega

private theorem mul_nat_part2
    (a0a1b a2 b0 b1 b2 b3 p0 p1 r16 r19 r4 r2 a2b0_lo a2b0_hi
     v47 v48 c48 v49 v50 v51 v52 c52 v53 v54 c54 v55 v56 c56 v57 v58 c58 v59 v60 c60 v61 v62 c62
     v64 c64 v65 v66 c66 v68 c68 : Nat)
    (hrow01 : p0 + p1 * 2 ^ 64 + r16 * 2 ^ 128 + r19 * 2 ^ 192 + r4 * 2 ^ 256 + r2 * 2 ^ 320 = a0a1b)
    (ha2b0 : a2b0_lo + a2b0_hi * 2 ^ 64 = a2 * b0)
    (hp47_49 : v47 + v49 * 2 ^ 64 = b1 * a2) (hpr47_49 : b1 * a2 ≤ (2 ^ 64 - 1) * (2 ^ 64 - 1))
    (hp51_55 : v51 + v55 * 2 ^ 64 = b2 * a2) (hpr51_55 : b2 * a2 ≤ (2 ^ 64 - 1) * (2 ^ 64 - 1))
    (hp57_61 : v57 + v61 * 2 ^ 64 = b3 * a2) (hpr57_61 : b3 * a2 ≤ (2 ^ 64 - 1) * (2 ^ 64 - 1))
    (hn48 : v48 + c48 * 2 ^ 64 = r16 + a2b0_lo)
    (hn50 : v50 = a2b0_hi + c48)
    (hn52 : v52 + c52 * 2 ^ 64 = v50 + r19)
    (hn53 : v53 = c52)
    (hn54 : v54 + c54 * 2 ^ 64 = v52 + v47)
    (hn56 : v56 + c56 * 2 ^ 64 = v53 + v49 + c54)
    (hn58 : v58 + c58 * 2 ^ 64 = v56 + r4)
    (hn59 : v59 = c58)
    (hn60 : v60 + c60 * 2 ^ 64 = v58 + v51)
    (hn62 : v62 + c62 * 2 ^ 64 = v59 + v55 + c60)
    (hn64 : v64 + c64 * 2 ^ 64 = v62 + r2)
    (hn65 : v65 = c64)
    (hn66 : v66 + c66 * 2 ^ 64 = v64 + v57)
    (hn68 : v68 + c68 * 2 ^ 64 = v65 + v61 + c66)
    (hlt19 : r19 < 2 ^ 64) (hlt4 : r4 < 2 ^ 64) (hlt2 : r2 < 2 ^ 64) (hlt50 : v50 < 2 ^ 64)
    (hlt56 : v56 < 2 ^ 64) (hlt62 : v62 < 2 ^ 64) :
    p0 + p1 * 2 ^ 64 + v48 * 2 ^ 128 + v54 * 2 ^ 192 + v60 * 2 ^ 256 + v66 * 2 ^ 320 + v68 * 2 ^ 384 =
      a0a1b + a2 * 2 ^ 128 * (b0 + b1 * 2 ^ 64 + b2 * 2 ^ 128 + b3 * 2 ^ 192) := by
  have hc56 : c56 = 0 := by omega
  have hc62 : c62 = 0 := by omega
  have hc68 : c68 = 0 := by omega
  have hpoly : a2 * 2 ^ 128 * (b0 + b1 * 2 ^ 64 + b2 * 2 ^ 128 + b3 * 2 ^ 192) =
      a2 * b0 * 2 ^ 128 + b1 * a2 * 2 ^ 192 + b2 * a2 * 2 ^ 256 + b3 * a2 * 2 ^ 320 := by
    simp only [Nat.mul_add]
    have h1 : ∀ x y k1 k2 : Nat, x * k1 * (y * k2) = y * x * (k1 * k2) := fun x y k1 k2 => by
      rw [Nat.mul_assoc, Nat.mul_left_comm k1 y k2, ← Nat.mul_assoc, Nat.mul_comm x y]
    have h3 : a2 * 2 ^ 128 * b0 = a2 * b0 * 2 ^ 128 := Nat.mul_right_comm _ _ _
    simp only [h1, h3]
    omega
  rw [hpoly, ← hrow01]; omega

private theorem mul_nat_part3
    (a012b a3 b0 b1 b2 b3 p0 p1 p2 r16 r18 r2 r3 a3b0_lo a3b0_hi
     v69 v70 v71 c71 v72 v73 v74 c74 v75 v76 v77 v78 v79 c79 v80 c80 v82 c82 v84 v85 c85 v87 c87
     v89 c89 v90 v91 c91 v93 c93 : Nat)
    (hrow012 : p0 + p1 * 2 ^ 64 + p2 * 2 ^ 128 + r16 * 2 ^ 192 + r18 * 2 ^ 256 + r2 * 2 ^ 320 + r3 * 2 ^ 384 = a012b)
    (ha3b0 : a3b0_lo + a3b0_hi * 2 ^ 64 = a3 * b0)
    (hp70_69 : v70 + v69 * 2 ^ 64 = b1 * a3) (hpr70_69 : b1 * a3 ≤ (2 ^ 64 - 1) * (2 ^ 64 - 1))
    (hp75_72 : v75 + v72 * 2 ^ 64 = b2 * a3) (hpr75_72 : b2 * a3 ≤ (2 ^ 64 - 1) * (2 ^ 64 - 1))
    (hp77_76 : v77 + v76 * 2 ^ 64 = b3 * a3) (hpr77_76 : b3 * a3 ≤ (2 ^ 64 - 1) * (2 ^ 64 - 1))
    (hn71 : v71 + c71 * 2 ^ 64 = r16 + a3b0_lo)
    (hn73 : v73 = a3b0_hi + c71)
    (hn74 : v74 + c74 * 2 ^ 64 = v73 + r18)
    (hn78 : v78 = c74)
    (hn79 : v79 + c79 * 2 ^ 64 = v74 + v70)
    (hn80 : v80 + c80 * 2 ^ 64 = v78 + v69 + c79)
    (hn82 : v82 + c82 * 2 ^ 64 = v80 + r2)
    (hn84 : v84 = c82)
    (hn85 : v85 + c85 * 2 ^ 64 = v82 + v75)
    (hn87 : v87 + c87 * 2 ^ 64 = v84 + v72 + c85)
    (hn89 : v89 + c89 * 2 ^ 64 = v87 + r3)
    (hn90 : v90 = c89)
    (hn91 : v91 + c91 * 2 ^ 64 = v89 + v77)
    (hn93 : v93 + c93 * 2 ^ 64 = v90 + v76 + c91)
    (hlt18 : r18 < 2 ^ 64) (hlt2 : r2 < 2 ^ 64) (hlt3 : r3 < 2 ^ 64) (hlt73 : v73 < 2 ^ 64)
    (hlt80 : v80 < 2 ^ 64) (hlt87 : v87 < 2 ^ 64) :
    p0 + p1 * 2 ^ 64 + p2 * 2 ^ 128 + v71 * 2 ^ 192 +
      (v79 + v85 * 2 ^ 64 + v91 * 2 ^ 128 + v93 * 2 ^ 192) * 2 ^ 256 =
      a012b + a3 * 2 ^ 192 * (b0 + b1 * 2 ^ 64 + b2 * 2 ^ 128 + b3 * 2 ^ 192) := by
  have hc80 : c80 = 0 := by omega
  have hc87 : c87 = 0 := by omega
  have hc93 : c93 = 0 := by omega
  have hpoly : a3 * 2 ^ 192 * (b0 + b1 * 2 ^ 64 + b2 * 2 ^ 128 + b3 * 2 ^ 192) =
      a3 * b0 * 2 ^ 192 + b1 * a3 * 2 ^ 256 + b2 * a3 * 2 ^ 320 + b3 * a3 * 2 ^ 384 := by
    simp only [Nat.mul_add]
    have h1 : ∀ x y k1 k2 : Nat, x * k1 * (y * k2) = y * x * (k1 * k2) := fun x y k1 k2 => by
      rw [Nat.mul_assoc, Nat.mul_left_comm k1 y k2, ← Nat.mul_assoc, Nat.mul_comm x y]
    have h3 : a3 * 2 ^ 192 * b0 = a3 * b0 * 2 ^ 192 := Nat.mul_right_comm _ _ _
    simp only [h1, h3]
    omega
  rw [hpoly, ← hrow012]; omega

private theorem mul_nat_part4
    (p0 p1 p2 p3 p4 p5 p6 p7 p4c_lo p4c_hi p5c_hi
     v94 v95 c95 v96 v97 c97 v98 v99 v100 v101 v102 c102 v103 c103 v104 c104 v105 v106 c106 v107
     v108 c108 v109 v110 c110 v111 : Nat)
    (hp4c : p4c_lo + p4c_hi * 2 ^ 64 = p4 * feC)
    (hp5c : v94 + p5c_hi * 2 ^ 64 = p5 * feC) (hp5c_lt : p5c_hi < 2 ^ 33)
    (hp6c : v98 + v96 * 2 ^ 64 = p6 * feC)
    (hp7c : v99 + v100 * 2 ^ 64 = p7 * feC)
    (hn95 : v95 + c95 * 2 ^ 64 = p4c_lo + p0)
    (hn97 : v97 + c97 * 2 ^ 64 = p1 + p4c_hi + c95)
    (hn101 : v101 = c97)
    (hn102 : v102 + c102 * 2 ^ 64 = v97 + v94)
    (hn103 : v103 + c103 * 2 ^ 64 = v101 + p5c_hi + c102)
    (hn104 : v104 + c104 * 2 ^ 64 = v98 + p2)
    (hn105 : v105 = v96 + c104)
    (hn106 : v106 + c106 * 2 ^ 64 = v99 + p3)
    (hn107 : v107 = v100 + c106)
    (hn108 : v108 + c108 * 2 ^ 64 = v104 + v103)
    (hn109 : v109 = v105 + c108)
    (hn110 : v110 + c110 * 2 ^ 64 = v106 + v105 + c108)
    (hn111 : v111 = v107 + c110)
    (hc97 : c97 ≤ 1) (hc102 : c102 ≤ 1) (hlt110 : v110 < 2 ^ 64) :
    v95 + v102 * 2 ^ 64 + v108 * 2 ^ 128 + v110 * 2 ^ 192 + v111 * 2 ^ 256 =
      (p0 + p1 * 2 ^ 64 + p2 * 2 ^ 128 + p3 * 2 ^ 192) +
      (p4 + p5 * 2 ^ 64 + p6 * 2 ^ 128 + p7 * 2 ^ 192) * feC ∧
    v110 = (v106 + v109) % 2 ^ 64 := by
  have hc103 : c103 = 0 := by omega
  refine ⟨?_, ?_⟩
  · simp only [Nat.add_mul]
    have hmul : ∀ x k : Nat, x * k * feC = x * feC * k := fun x k => Nat.mul_right_comm x k feC
    simp only [hmul]
    omega
  · omega

private theorem mul_nat_part5
    (q0 q1 q2 q3 chi x11 x13
     v112 v113 v114 c114 v115 v116 c116 v117 c117 v118 c118 v119 v120 c120 v121 c121 v123 c123 v124 c124 : Nat)
    (hchi_lt : chi < 2 ^ 34) (hq3_eq : q3 = (x11 + x13) % 2 ^ 64)
    (hp112_113 : v112 + v113 * 2 ^ 64 = chi * feC)
    (hn114 : v114 + c114 * 2 ^ 64 = v112 + q0)
    (hn115 : v115 = v113 + c114)
    (hn116 : v116 + c116 * 2 ^ 64 = q1 + v113 + c114)
    (hn117 : v117 + c117 * 2 ^ 64 = q2 + c116)
    (hn118 : v118 + c118 * 2 ^ 64 = q3 + c117)
    (hn119 : v119 = c118 * feC)
    (hn120 : v120 + c120 * 2 ^ 64 = v119 + v114)
    (hn121 : v121 + c121 * 2 ^ 64 = v115 + q1 + c120)
    (hn123 : v123 + c123 * 2 ^ 64 = q2 + c121)
    (hn124 : v124 + c124 * 2 ^ 64 = x11 + x13 + c123)
    (hc118 : c118 ≤ 1)
    (hq0 : q0 < 2 ^ 64) (hq1 : q1 < 2 ^ 64) (hq2 : q2 < 2 ^ 64) (hq3 : q3 < 2 ^ 64)
    (hv114 : v114 < 2 ^ 64) (hv116 : v116 < 2 ^ 64) (hv117 : v117 < 2 ^ 64) (hv118 : v118 < 2 ^ 64)
    (hv120 : v120 < 2 ^ 64) (hv121 : v121 < 2 ^ 64) (hv123 : v123 < 2 ^ 64) (hv124 : v124 < 2 ^ 64) :
    (v120 + v121 * 2 ^ 64 + v123 * 2 ^ 128 + v124 * 2 ^ 192) % feP =
      (q0 + q1 * 2 ^ 64 + q2 * 2 ^ 128 + q3 * 2 ^ 192 + chi * feC) % feP := by
  have hchi_prod : chi * feC < 2 ^ 68 := by
    have h1 : chi * feC < 2 ^ 34 * feC := Nat.mul_lt_mul_of_pos_right hchi_lt (by decide)
    have h2 : 2 ^ 34 * feC < 2 ^ 68 := by decide
    omega
  have hv124_mod : v124 = (q3 + c123) % 2 ^ 64 := by
    have h1 : v124 = (x11 + x13 + c123) % 2 ^ 64 := by omega
    rw [h1, Nat.add_mod (x11 + x13) c123, ← hq3_eq, Nat.add_mod q3 c123, Nat.mod_eq_of_lt hq3]
  have hs_eq : v114 + v116 * 2 ^ 64 + v117 * 2 ^ 128 + v118 * 2 ^ 192 + c118 * 2 ^ 256 =
      q0 + q1 * 2 ^ 64 + q2 * 2 ^ 128 + q3 * 2 ^ 192 + chi * feC := by omega
  have hu3_eq : v124 + c118 * 2 ^ 64 = q3 + c123 := by
    have h1 : v120 + v121 * 2 ^ 64 + v123 * 2 ^ 128 + (q3 + c123) * 2 ^ 192 =
        q0 + q1 * 2 ^ 64 + q2 * 2 ^ 128 + q3 * 2 ^ 192 + chi * feC + c118 * feC := by omega
    have hfe_lt : feC < 2 ^ 34 := feC_lt34
    have hc118_cases : c118 = 0 ∨ c118 = 1 := by omega
    rcases hc118_cases with h0 | h1c
    · rw [h0, Nat.zero_mul, Nat.add_zero] at hs_eq h1
      have hlt : q3 + c123 < 2 ^ 64 := by omega
      rw [hv124_mod, Nat.mod_eq_of_lt hlt, h0]; omega
    · rw [h1c, Nat.one_mul] at hs_eq h1
      have hge : 2 ^ 64 ≤ q3 + c123 := by omega
      rw [hv124_mod, h1c]; omega
  have hu_eq : (v120 + v121 * 2 ^ 64 + v123 * 2 ^ 128 + v124 * 2 ^ 192) + c118 * 2 ^ 256 =
      q0 + q1 * 2 ^ 64 + q2 * 2 ^ 128 + q3 * 2 ^ 192 + chi * feC + c118 * feC := by omega
  have h256 : (2 ^ 256 : Nat) = feP + feC := feP_add_feC.symm
  have hmod_step : ∀ x y k : Nat, x + k * (feP + feC) = y + k * feC → x % feP = y % feP := by
    intro x y k h
    have hxy : x + k * feP = y := by
      have : k * (feP + feC) = k * feP + k * feC := Nat.mul_add k feP feC
      omega
    rw [← hxy, Nat.add_mul_mod_self_right]
  exact hmod_step _ _ c118 (by rw [← h256]; exact hu_eq)

/-! ### 4. 5-stage O(1) register extraction for `CtFeMulBlocks.block0` (zero `omega`!) -/

private theorem mul_alg_part1 (base : BitVec 64) (g : Vector (BitVec 64) 31) (sp : BitVec 64)
    (fl : Option (BitVec 4)) (V : Bytes) (a b : Limbs4) :
    let g47 := b0_g_47 base g sp fl V a.d0 a.d1 b.d0 b.d1 b.d2 b.d3 a.d2 a.d3
    g47[8].toNat + g47[13].toNat * 2 ^ 64 + g47[16].toNat * 2 ^ 128 +
      g47[19].toNat * 2 ^ 192 + g47[4].toNat * 2 ^ 256 + g47[2].toNat * 2 ^ 320 =
      (a.d0.toNat + a.d1.toNat * 2 ^ 64) * b.val ∧
    g47[24].toNat + g47[1].toNat * 2 ^ 64 = a.d2.toNat * b.d0.toNat ∧
    g47[1].toNat ≤ 2 ^ 64 - 2 ∧
    g47[11] = b.d0 ∧ g47[10] = b.d1 ∧ g47[12] = b.d2 ∧ g47[9] = b.d3 ∧
    g47[23] = a.d2 ∧ g47[15] = a.d3 := by
  dsimp only
  have hg6_14 : (b0_g_6 base g sp fl V a.d0 a.d1 b.d0 b.d1 b.d2 b.d3 a.d2 a.d3)[14] = a.d0 :=
    mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_eq (by decide) _))))))
  have hg6_15 : (b0_g_6 base g sp fl V a.d0 a.d1 b.d0 b.d1 b.d2 b.d3 a.d2 a.d3)[15] = a.d1 :=
    mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_eq (by decide) _)))))
  have hg6_11 : (b0_g_6 base g sp fl V a.d0 a.d1 b.d0 b.d1 b.d2 b.d3 a.d2 a.d3)[11] = b.d0 :=
    mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_eq (by decide) _)))
  have hg6_10 : (b0_g_6 base g sp fl V a.d0 a.d1 b.d0 b.d1 b.d2 b.d3 a.d2 a.d3)[10] = b.d1 :=
    mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_eq (by decide) _))
  have hg6_12 : (b0_g_6 base g sp fl V a.d0 a.d1 b.d0 b.d1 b.d2 b.d3 a.d2 a.d3)[12] = b.d2 :=
    mul_set_ne_of (by decide) (by decide) (mul_set_eq (by decide) _)
  have hg6_9 : (b0_g_6 base g sp fl V a.d0 a.d1 b.d0 b.d1 b.d2 b.d3 a.d2 a.d3)[9] = b.d3 :=
    mul_set_eq (by decide) _
  obtain ⟨v8, h9_13, hn8, hle8⟩ := mul_step_umulh (b0_g_6 base g sp fl V a.d0 a.d1 b.d0 b.d1 b.d2 b.d3 a.d2 a.d3) 14 11 13 11 14 13 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hg6_11 hg6_14
  have hg9_10 : (b0_g_9 base g sp fl V a.d0 a.d1 b.d0 b.d1 b.d2 b.d3 a.d2 a.d3)[10] = b.d1 := (mul_set_ne_of (by decide) (by decide) hg6_10)
  have hg9_14 : (b0_g_9 base g sp fl V a.d0 a.d1 b.d0 b.d1 b.d2 b.d3 a.d2 a.d3)[14] = a.d0 := (mul_set_ne_of (by decide) (by decide) hg6_14)
  obtain ⟨v9, h10_6, hn9⟩ := mul_step_madd0 (b0_g_9 base g sp fl V a.d0 a.d1 b.d0 b.d1 b.d2 b.d3 a.d2 a.d3) 14 10 6 10 14 6 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hg9_10 hg9_14
  have hg10_10 : (b0_g_10 base g sp fl V a.d0 a.d1 b.d0 b.d1 b.d2 b.d3 a.d2 a.d3)[10] = b.d1 := (mul_set_ne_of (by decide) (by decide) hg9_10)
  have hg10_14 : (b0_g_10 base g sp fl V a.d0 a.d1 b.d0 b.d1 b.d2 b.d3 a.d2 a.d3)[14] = a.d0 := (mul_set_ne_of (by decide) (by decide) hg9_14)
  obtain ⟨v10, h11_18, hn10, hle10⟩ := mul_step_umulh (b0_g_10 base g sp fl V a.d0 a.d1 b.d0 b.d1 b.d2 b.d3 a.d2 a.d3) 14 10 18 10 14 18 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hg10_10 hg10_14
  have hpair10 : v9.toNat + v10.toNat * 2 ^ 64 = b.d1.toNat * a.d0.toNat := mul_pair_nat hn9 hn10
  have hprod10 : b.d1.toNat * a.d0.toNat ≤ (2 ^ 64 - 1) * (2 ^ 64 - 1) := mul_prod_le b.d1 a.d0
  have hg11_12 : (b0_g_11 base g sp fl V a.d0 a.d1 b.d0 b.d1 b.d2 b.d3 a.d2 a.d3)[12] = b.d2 := (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) hg6_12)))
  have hg11_14 : (b0_g_11 base g sp fl V a.d0 a.d1 b.d0 b.d1 b.d2 b.d3 a.d2 a.d3)[14] = a.d0 := (mul_set_ne_of (by decide) (by decide) hg10_14)
  obtain ⟨v11, h12_21, hn11⟩ := mul_step_madd0 (b0_g_11 base g sp fl V a.d0 a.d1 b.d0 b.d1 b.d2 b.d3 a.d2 a.d3) 14 12 21 12 14 21 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hg11_12 hg11_14
  have hg12_13 : (b0_g_12 base g sp fl V a.d0 a.d1 b.d0 b.d1 b.d2 b.d3 a.d2 a.d3)[13] = v8 := (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) h9_13)))
  have hg12_6 : (b0_g_12 base g sp fl V a.d0 a.d1 b.d0 b.d1 b.d2 b.d3 a.d2 a.d3)[6] = v9 := (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) h10_6))
  obtain ⟨v12, c12, h13_13, hfl13, hc12, hn12⟩ := mul_step_adds (b0_g_12 base g sp fl V a.d0 a.d1 b.d0 b.d1 b.d2 b.d3 a.d2 a.d3) 6 13 13 13 6 13 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hg12_13 hg12_6
  have hg13_12 : (b0_g_13 base g sp fl V a.d0 a.d1 b.d0 b.d1 b.d2 b.d3 a.d2 a.d3)[12] = b.d2 := (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) hg11_12))
  have hg13_14 : (b0_g_13 base g sp fl V a.d0 a.d1 b.d0 b.d1 b.d2 b.d3 a.d2 a.d3)[14] = a.d0 := (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) hg11_14))
  obtain ⟨v13, h14_4, hn13, hle13⟩ := mul_step_umulh (b0_g_13 base g sp fl V a.d0 a.d1 b.d0 b.d1 b.d2 b.d3 a.d2 a.d3) 14 12 4 12 14 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hg13_12 hg13_14
  have hpair13 : v11.toNat + v13.toNat * 2 ^ 64 = b.d2.toNat * a.d0.toNat := mul_pair_nat hn11 hn13
  have hprod13 : b.d2.toNat * a.d0.toNat ≤ (2 ^ 64 - 1) * (2 ^ 64 - 1) := mul_prod_le b.d2 a.d0
  have hg14_18 : (b0_g_14 base g sp fl V a.d0 a.d1 b.d0 b.d1 b.d2 b.d3 a.d2 a.d3)[18] = v10 := (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) h11_18)))
  obtain ⟨v14, h15_18, hn14⟩ := mul_step_csinc64 (pcAt base 14) (b0_g_14 base g sp fl V a.d0 a.d1 b.d0 b.d1 b.d2 b.d3 a.d2 a.d3) (b0_sp_1 base g sp fl V a.d0 a.d1 b.d0 b.d1 b.d2 b.d3 a.d2 a.d3) (b0_fl_13 base g sp fl V a.d0 a.d1 b.d0 b.d1 b.d2 b.d3 a.d2 a.d3) 18 18 18 18 (by decide) (by decide) (by decide) (by decide) hg14_18 hc12 hfl13 hle10
  have hg15_9 : (b0_g_15 base g sp fl V a.d0 a.d1 b.d0 b.d1 b.d2 b.d3 a.d2 a.d3)[9] = b.d3 := (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) hg6_9)))))))
  have hg15_14 : (b0_g_15 base g sp fl V a.d0 a.d1 b.d0 b.d1 b.d2 b.d3 a.d2 a.d3)[14] = a.d0 := (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) hg13_14))
  obtain ⟨v15, h16_7, hn15⟩ := mul_step_madd0 (b0_g_15 base g sp fl V a.d0 a.d1 b.d0 b.d1 b.d2 b.d3 a.d2 a.d3) 14 9 7 9 14 7 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hg15_9 hg15_14
  have hg16_18 : (b0_g_16 base g sp fl V a.d0 a.d1 b.d0 b.d1 b.d2 b.d3 a.d2 a.d3)[18] = v14 := (mul_set_ne_of (by decide) (by decide) h15_18)
  have hg16_21 : (b0_g_16 base g sp fl V a.d0 a.d1 b.d0 b.d1 b.d2 b.d3 a.d2 a.d3)[21] = v11 := (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) h12_21))))
  obtain ⟨v16, c16, h17_18, hfl17, hc16, hn16⟩ := mul_step_adds (b0_g_16 base g sp fl V a.d0 a.d1 b.d0 b.d1 b.d2 b.d3 a.d2 a.d3) 21 18 18 18 21 18 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hg16_18 hg16_21
  have hg17_9 : (b0_g_17 base g sp fl V a.d0 a.d1 b.d0 b.d1 b.d2 b.d3 a.d2 a.d3)[9] = b.d3 := (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) hg15_9))
  have hg17_14 : (b0_g_17 base g sp fl V a.d0 a.d1 b.d0 b.d1 b.d2 b.d3 a.d2 a.d3)[14] = a.d0 := (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) hg15_14))
  obtain ⟨v17, h18_2, hn17, hle17⟩ := mul_step_umulh (b0_g_17 base g sp fl V a.d0 a.d1 b.d0 b.d1 b.d2 b.d3 a.d2 a.d3) 14 9 2 9 14 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hg17_9 hg17_14
  have hpair17 : v15.toNat + v17.toNat * 2 ^ 64 = b.d3.toNat * a.d0.toNat := mul_pair_nat hn15 hn17
  have hprod17 : b.d3.toNat * a.d0.toNat ≤ (2 ^ 64 - 1) * (2 ^ 64 - 1) := mul_prod_le b.d3 a.d0
  have hg18_4 : (b0_g_18 base g sp fl V a.d0 a.d1 b.d0 b.d1 b.d2 b.d3 a.d2 a.d3)[4] = v13 := (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) h14_4))))
  obtain ⟨v18, h19_4, hn18⟩ := mul_step_csinc64 (pcAt base 18) (b0_g_18 base g sp fl V a.d0 a.d1 b.d0 b.d1 b.d2 b.d3 a.d2 a.d3) (b0_sp_1 base g sp fl V a.d0 a.d1 b.d0 b.d1 b.d2 b.d3 a.d2 a.d3) (b0_fl_17 base g sp fl V a.d0 a.d1 b.d0 b.d1 b.d2 b.d3 a.d2 a.d3) 4 4 4 4 (by decide) (by decide) (by decide) (by decide) hg18_4 hc16 hfl17 hle13
  have hg19_11 : (b0_g_19 base g sp fl V a.d0 a.d1 b.d0 b.d1 b.d2 b.d3 a.d2 a.d3)[11] = b.d0 := (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) hg6_11)))))))))))
  have hg19_15 : (b0_g_19 base g sp fl V a.d0 a.d1 b.d0 b.d1 b.d2 b.d3 a.d2 a.d3)[15] = a.d1 := (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) hg6_15)))))))))))
  obtain ⟨v19, h20_19, hn19⟩ := mul_step_madd0 (b0_g_19 base g sp fl V a.d0 a.d1 b.d0 b.d1 b.d2 b.d3 a.d2 a.d3) 15 11 19 11 15 19 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hg19_11 hg19_15
  have hg20_4 : (b0_g_20 base g sp fl V a.d0 a.d1 b.d0 b.d1 b.d2 b.d3 a.d2 a.d3)[4] = v18 := (mul_set_ne_of (by decide) (by decide) h19_4)
  have hg20_7 : (b0_g_20 base g sp fl V a.d0 a.d1 b.d0 b.d1 b.d2 b.d3 a.d2 a.d3)[7] = v15 := (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) h16_7))))
  obtain ⟨v20, c20, h21_4, hfl21, hc20, hn20⟩ := mul_step_adds (b0_g_20 base g sp fl V a.d0 a.d1 b.d0 b.d1 b.d2 b.d3 a.d2 a.d3) 7 4 4 4 7 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hg20_4 hg20_7
  have hg21_11 : (b0_g_21 base g sp fl V a.d0 a.d1 b.d0 b.d1 b.d2 b.d3 a.d2 a.d3)[11] = b.d0 := (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) hg19_11))
  have hg21_15 : (b0_g_21 base g sp fl V a.d0 a.d1 b.d0 b.d1 b.d2 b.d3 a.d2 a.d3)[15] = a.d1 := (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) hg19_15))
  obtain ⟨v21, h22_16, hn21, hle21⟩ := mul_step_umulh (b0_g_21 base g sp fl V a.d0 a.d1 b.d0 b.d1 b.d2 b.d3 a.d2 a.d3) 15 11 16 11 15 16 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hg21_11 hg21_15
  have hpair21 : v19.toNat + v21.toNat * 2 ^ 64 = b.d0.toNat * a.d1.toNat := mul_pair_nat hn19 hn21
  have hprod21 : b.d0.toNat * a.d1.toNat ≤ (2 ^ 64 - 1) * (2 ^ 64 - 1) := mul_prod_le b.d0 a.d1
  have hg22_2 : (b0_g_22 base g sp fl V a.d0 a.d1 b.d0 b.d1 b.d2 b.d3 a.d2 a.d3)[2] = v17 := (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) h18_2))))
  obtain ⟨v22, h23_2, hn22⟩ := mul_step_csinc64 (pcAt base 22) (b0_g_22 base g sp fl V a.d0 a.d1 b.d0 b.d1 b.d2 b.d3 a.d2 a.d3) (b0_sp_1 base g sp fl V a.d0 a.d1 b.d0 b.d1 b.d2 b.d3 a.d2 a.d3) (b0_fl_21 base g sp fl V a.d0 a.d1 b.d0 b.d1 b.d2 b.d3 a.d2 a.d3) 2 2 2 2 (by decide) (by decide) (by decide) (by decide) hg22_2 hc20 hfl21 hle17
  have hg23_10 : (b0_g_23 base g sp fl V a.d0 a.d1 b.d0 b.d1 b.d2 b.d3 a.d2 a.d3)[10] = b.d1 := (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) hg10_10)))))))))))))
  have hg23_15 : (b0_g_23 base g sp fl V a.d0 a.d1 b.d0 b.d1 b.d2 b.d3 a.d2 a.d3)[15] = a.d1 := (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) hg21_15))
  obtain ⟨v23, h24_3, hn23⟩ := mul_step_madd0 (b0_g_23 base g sp fl V a.d0 a.d1 b.d0 b.d1 b.d2 b.d3 a.d2 a.d3) 15 10 3 10 15 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hg23_10 hg23_15
  have hg24_13 : (b0_g_24 base g sp fl V a.d0 a.d1 b.d0 b.d1 b.d2 b.d3 a.d2 a.d3)[13] = v12 := (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) h13_13)))))))))))
  have hg24_19 : (b0_g_24 base g sp fl V a.d0 a.d1 b.d0 b.d1 b.d2 b.d3 a.d2 a.d3)[19] = v19 := (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) h20_19))))
  obtain ⟨v24, c24, h25_13, hfl25, hc24, hn24⟩ := mul_step_adds (b0_g_24 base g sp fl V a.d0 a.d1 b.d0 b.d1 b.d2 b.d3 a.d2 a.d3) 19 13 13 13 19 13 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hg24_13 hg24_19
  have hg25_11 : (b0_g_25 base g sp fl V a.d0 a.d1 b.d0 b.d1 b.d2 b.d3 a.d2 a.d3)[11] = b.d0 := (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) hg21_11))))
  have hg25_14 : (b0_g_25 base g sp fl V a.d0 a.d1 b.d0 b.d1 b.d2 b.d3 a.d2 a.d3)[14] = a.d0 := (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) hg17_14))))))))
  obtain ⟨v25, h26_8, hn25⟩ := mul_step_madd0 (b0_g_25 base g sp fl V a.d0 a.d1 b.d0 b.d1 b.d2 b.d3 a.d2 a.d3) 14 11 8 11 14 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hg25_11 hg25_14
  have hpair25 : v25.toNat + v8.toNat * 2 ^ 64 = b.d0.toNat * a.d0.toNat := mul_pair_nat hn25 hn8
  have hprod25 : b.d0.toNat * a.d0.toNat ≤ (2 ^ 64 - 1) * (2 ^ 64 - 1) := mul_prod_le b.d0 a.d0
  have hg26_16 : (b0_g_26 base g sp fl V a.d0 a.d1 b.d0 b.d1 b.d2 b.d3 a.d2 a.d3)[16] = v21 := (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) h22_16))))
  obtain ⟨v26, h27_16, hn26⟩ := mul_step_csinc64 (pcAt base 26) (b0_g_26 base g sp fl V a.d0 a.d1 b.d0 b.d1 b.d2 b.d3 a.d2 a.d3) (b0_sp_1 base g sp fl V a.d0 a.d1 b.d0 b.d1 b.d2 b.d3 a.d2 a.d3) (b0_fl_25 base g sp fl V a.d0 a.d1 b.d0 b.d1 b.d2 b.d3 a.d2 a.d3) 16 16 16 16 (by decide) (by decide) (by decide) (by decide) hg26_16 hc24 hfl25 hle21
  have hg27_10 : (b0_g_27 base g sp fl V a.d0 a.d1 b.d0 b.d1 b.d2 b.d3 a.d2 a.d3)[10] = b.d1 := (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) hg23_10))))
  have hg27_15 : (b0_g_27 base g sp fl V a.d0 a.d1 b.d0 b.d1 b.d2 b.d3 a.d2 a.d3)[15] = a.d1 := (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) hg23_15))))
  obtain ⟨v27, h28_14, hn27, hle27⟩ := mul_step_umulh (b0_g_27 base g sp fl V a.d0 a.d1 b.d0 b.d1 b.d2 b.d3 a.d2 a.d3) 15 10 14 10 15 14 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hg27_10 hg27_15
  have hpair27 : v23.toNat + v27.toNat * 2 ^ 64 = b.d1.toNat * a.d1.toNat := mul_pair_nat hn23 hn27
  have hprod27 : b.d1.toNat * a.d1.toNat ≤ (2 ^ 64 - 1) * (2 ^ 64 - 1) := mul_prod_le b.d1 a.d1
  have hg28_16 : (b0_g_28 base g sp fl V a.d0 a.d1 b.d0 b.d1 b.d2 b.d3 a.d2 a.d3)[16] = v26 := (mul_set_ne_of (by decide) (by decide) h27_16)
  have hg28_18 : (b0_g_28 base g sp fl V a.d0 a.d1 b.d0 b.d1 b.d2 b.d3 a.d2 a.d3)[18] = v16 := (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) h17_18)))))))))))
  obtain ⟨v28, c28, h29_16, hfl29, hc28, hn28⟩ := mul_step_adds (b0_g_28 base g sp fl V a.d0 a.d1 b.d0 b.d1 b.d2 b.d3 a.d2 a.d3) 18 16 16 16 18 16 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hg28_16 hg28_18
  obtain ⟨v29, h30_19, hn29⟩ := mul_step_csinc32 (pcAt base 29) (b0_g_29 base g sp fl V a.d0 a.d1 b.d0 b.d1 b.d2 b.d3 a.d2 a.d3) (b0_sp_1 base g sp fl V a.d0 a.d1 b.d0 b.d1 b.d2 b.d3 a.d2 a.d3) (b0_fl_29 base g sp fl V a.d0 a.d1 b.d0 b.d1 b.d2 b.d3 a.d2 a.d3) 19 19 (by decide) (by decide) hc28 hfl29
  have hg30_16 : (b0_g_30 base g sp fl V a.d0 a.d1 b.d0 b.d1 b.d2 b.d3 a.d2 a.d3)[16] = v28 := (mul_set_ne_of (by decide) (by decide) h29_16)
  have hg30_3 : (b0_g_30 base g sp fl V a.d0 a.d1 b.d0 b.d1 b.d2 b.d3 a.d2 a.d3)[3] = v23 := (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) h24_3))))))
  obtain ⟨v30, c30, h31_16, hfl31, hc30, hn30⟩ := mul_step_adds (b0_g_30 base g sp fl V a.d0 a.d1 b.d0 b.d1 b.d2 b.d3 a.d2 a.d3) 3 16 16 16 3 16 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hg30_16 hg30_3
  have hg31_12 : (b0_g_31 base g sp fl V a.d0 a.d1 b.d0 b.d1 b.d2 b.d3 a.d2 a.d3)[12] = b.d2 := (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) hg13_12))))))))))))))))))
  have hg31_15 : (b0_g_31 base g sp fl V a.d0 a.d1 b.d0 b.d1 b.d2 b.d3 a.d2 a.d3)[15] = a.d1 := (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) hg27_15))))
  obtain ⟨v31, h32_20, hn31⟩ := mul_step_madd0 (b0_g_31 base g sp fl V a.d0 a.d1 b.d0 b.d1 b.d2 b.d3 a.d2 a.d3) 15 12 20 12 15 20 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hg31_12 hg31_15
  have hg32_12 : (b0_g_32 base g sp fl V a.d0 a.d1 b.d0 b.d1 b.d2 b.d3 a.d2 a.d3)[12] = b.d2 := (mul_set_ne_of (by decide) (by decide) hg31_12)
  have hg32_15 : (b0_g_32 base g sp fl V a.d0 a.d1 b.d0 b.d1 b.d2 b.d3 a.d2 a.d3)[15] = a.d1 := (mul_set_ne_of (by decide) (by decide) hg31_15)
  obtain ⟨v32, h33_17, hn32, hle32⟩ := mul_step_umulh (b0_g_32 base g sp fl V a.d0 a.d1 b.d0 b.d1 b.d2 b.d3 a.d2 a.d3) 15 12 17 12 15 17 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hg32_12 hg32_15
  have hpair32 : v31.toNat + v32.toNat * 2 ^ 64 = b.d2.toNat * a.d1.toNat := mul_pair_nat hn31 hn32
  have hprod32 : b.d2.toNat * a.d1.toNat ≤ (2 ^ 64 - 1) * (2 ^ 64 - 1) := mul_prod_le b.d2 a.d1
  have hg33_19 : (b0_g_33 base g sp fl V a.d0 a.d1 b.d0 b.d1 b.d2 b.d3 a.d2 a.d3)[19] = v29 := (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) h30_19)))
  have hg33_14 : (b0_g_33 base g sp fl V a.d0 a.d1 b.d0 b.d1 b.d2 b.d3 a.d2 a.d3)[14] = v27 := (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) h28_14)))))
  obtain ⟨v33, c33, h34_14, hn33⟩ := mul_step_adc (b0_g_33 base g sp fl V a.d0 a.d1 b.d0 b.d1 b.d2 b.d3 a.d2 a.d3) (b0_fl_31 base g sp fl V a.d0 a.d1 b.d0 b.d1 b.d2 b.d3 a.d2 a.d3) 14 19 14 19 14 14 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hg33_19 hg33_14 hc30 hfl31
  have hg34_9 : (b0_g_34 base g sp fl V a.d0 a.d1 b.d0 b.d1 b.d2 b.d3 a.d2 a.d3)[9] = b.d3 := (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) hg17_9)))))))))))))))))
  have hg34_15 : (b0_g_34 base g sp fl V a.d0 a.d1 b.d0 b.d1 b.d2 b.d3 a.d2 a.d3)[15] = a.d1 := (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) hg32_15))
  obtain ⟨v34, h35_5, hn34, hle34⟩ := mul_step_umulh (b0_g_34 base g sp fl V a.d0 a.d1 b.d0 b.d1 b.d2 b.d3 a.d2 a.d3) 15 9 5 9 15 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hg34_9 hg34_15
  have hg35_14 : (b0_g_35 base g sp fl V a.d0 a.d1 b.d0 b.d1 b.d2 b.d3 a.d2 a.d3)[14] = v33 := (mul_set_ne_of (by decide) (by decide) h34_14)
  have hg35_4 : (b0_g_35 base g sp fl V a.d0 a.d1 b.d0 b.d1 b.d2 b.d3 a.d2 a.d3)[4] = v20 := (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) h21_4))))))))))))))
  obtain ⟨v35, c35, h36_14, hfl36, hc35, hn35⟩ := mul_step_adds (b0_g_35 base g sp fl V a.d0 a.d1 b.d0 b.d1 b.d2 b.d3 a.d2 a.d3) 4 14 14 14 4 14 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hg35_14 hg35_4
  obtain ⟨v36, h37_4, hn36⟩ := mul_step_csinc32 (pcAt base 36) (b0_g_36 base g sp fl V a.d0 a.d1 b.d0 b.d1 b.d2 b.d3 a.d2 a.d3) (b0_sp_1 base g sp fl V a.d0 a.d1 b.d0 b.d1 b.d2 b.d3 a.d2 a.d3) (b0_fl_36 base g sp fl V a.d0 a.d1 b.d0 b.d1 b.d2 b.d3 a.d2 a.d3) 4 4 (by decide) (by decide) hc35 hfl36
  have hg37_14 : (b0_g_37 base g sp fl V a.d0 a.d1 b.d0 b.d1 b.d2 b.d3 a.d2 a.d3)[14] = v35 := (mul_set_ne_of (by decide) (by decide) h36_14)
  have hg37_20 : (b0_g_37 base g sp fl V a.d0 a.d1 b.d0 b.d1 b.d2 b.d3 a.d2 a.d3)[20] = v31 := (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) h32_20)))))
  obtain ⟨v37, c37, h38_19, hfl38, hc37, hn37⟩ := mul_step_adds (b0_g_37 base g sp fl V a.d0 a.d1 b.d0 b.d1 b.d2 b.d3 a.d2 a.d3) 20 14 19 14 20 19 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hg37_14 hg37_20
  have hg38_9 : (b0_g_38 base g sp fl V a.d0 a.d1 b.d0 b.d1 b.d2 b.d3 a.d2 a.d3)[9] = b.d3 := (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) hg34_9))))
  have hg38_15 : (b0_g_38 base g sp fl V a.d0 a.d1 b.d0 b.d1 b.d2 b.d3 a.d2 a.d3)[15] = a.d1 := (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) hg34_15))))
  obtain ⟨v38, h39_22, hn38⟩ := mul_step_madd0 (b0_g_38 base g sp fl V a.d0 a.d1 b.d0 b.d1 b.d2 b.d3 a.d2 a.d3) 15 9 22 9 15 22 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hg38_9 hg38_15
  have hpair38 : v38.toNat + v34.toNat * 2 ^ 64 = b.d3.toNat * a.d1.toNat := mul_pair_nat hn38 hn34
  have hprod38 : b.d3.toNat * a.d1.toNat ≤ (2 ^ 64 - 1) * (2 ^ 64 - 1) := mul_prod_le b.d3 a.d1
  have h40_23 : (b0_g_40 base g sp fl V a.d0 a.d1 b.d0 b.d1 b.d2 b.d3 a.d2 a.d3)[23] = a.d2 := mul_set_ne_of (by decide) (by decide) (mul_set_eq (by decide) _)
  have h40_15 : (b0_g_40 base g sp fl V a.d0 a.d1 b.d0 b.d1 b.d2 b.d3 a.d2 a.d3)[15] = a.d3 := mul_set_eq (by decide) _
  have hg40_4 : (b0_g_40 base g sp fl V a.d0 a.d1 b.d0 b.d1 b.d2 b.d3 a.d2 a.d3)[4] = v36 := (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) h37_4))))
  have hg40_17 : (b0_g_40 base g sp fl V a.d0 a.d1 b.d0 b.d1 b.d2 b.d3 a.d2 a.d3)[17] = v32 := (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) h33_17))))))))
  obtain ⟨v40, c40, h41_14, hn40⟩ := mul_step_adc (b0_g_40 base g sp fl V a.d0 a.d1 b.d0 b.d1 b.d2 b.d3 a.d2 a.d3) (b0_fl_38 base g sp fl V a.d0 a.d1 b.d0 b.d1 b.d2 b.d3 a.d2 a.d3) 17 4 14 4 17 14 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hg40_4 hg40_17 hc37 hfl38
  have hg41_2 : (b0_g_41 base g sp fl V a.d0 a.d1 b.d0 b.d1 b.d2 b.d3 a.d2 a.d3)[2] = v22 := (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) h23_2)))))))))))))))))))
  obtain ⟨v41, c41, h42_14, hfl42, hc41, hn41⟩ := mul_step_adds (b0_g_41 base g sp fl V a.d0 a.d1 b.d0 b.d1 b.d2 b.d3 a.d2 a.d3) 2 14 14 14 2 14 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h41_14 hg41_2
  have hg42_11 : (b0_g_42 base g sp fl V a.d0 a.d1 b.d0 b.d1 b.d2 b.d3 a.d2 a.d3)[11] = b.d0 := (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) hg25_11))))))))))))))))))
  have hg42_23 : (b0_g_42 base g sp fl V a.d0 a.d1 b.d0 b.d1 b.d2 b.d3 a.d2 a.d3)[23] = a.d2 := (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) h40_23))
  obtain ⟨v42, h43_24, hn42⟩ := mul_step_madd0 (b0_g_42 base g sp fl V a.d0 a.d1 b.d0 b.d1 b.d2 b.d3 a.d2 a.d3) 23 11 24 11 23 24 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hg42_11 hg42_23
  obtain ⟨v43, h44_2, hn43⟩ := mul_step_csinc32 (pcAt base 43) (b0_g_43 base g sp fl V a.d0 a.d1 b.d0 b.d1 b.d2 b.d3 a.d2 a.d3) (b0_sp_1 base g sp fl V a.d0 a.d1 b.d0 b.d1 b.d2 b.d3 a.d2 a.d3) (b0_fl_42 base g sp fl V a.d0 a.d1 b.d0 b.d1 b.d2 b.d3 a.d2 a.d3) 2 2 (by decide) (by decide) hc41 hfl42
  have hg44_11 : (b0_g_44 base g sp fl V a.d0 a.d1 b.d0 b.d1 b.d2 b.d3 a.d2 a.d3)[11] = b.d0 := (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) hg42_11))
  have hg44_23 : (b0_g_44 base g sp fl V a.d0 a.d1 b.d0 b.d1 b.d2 b.d3 a.d2 a.d3)[23] = a.d2 := (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) hg42_23))
  obtain ⟨v44, h45_1, hn44, hle44⟩ := mul_step_umulh (b0_g_44 base g sp fl V a.d0 a.d1 b.d0 b.d1 b.d2 b.d3 a.d2 a.d3) 23 11 1 11 23 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hg44_11 hg44_23
  have hpair44 : v42.toNat + v44.toNat * 2 ^ 64 = b.d0.toNat * a.d2.toNat := mul_pair_nat hn42 hn44
  have hprod44 : b.d0.toNat * a.d2.toNat ≤ (2 ^ 64 - 1) * (2 ^ 64 - 1) := mul_prod_le b.d0 a.d2
  have hg45_14 : (b0_g_45 base g sp fl V a.d0 a.d1 b.d0 b.d1 b.d2 b.d3 a.d2 a.d3)[14] = v41 := (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) h42_14)))
  have hg45_22 : (b0_g_45 base g sp fl V a.d0 a.d1 b.d0 b.d1 b.d2 b.d3 a.d2 a.d3)[22] = v38 := (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) h39_22)))))))
  obtain ⟨v45, c45, h46_4, hfl46, hc45, hn45⟩ := mul_step_adds (b0_g_45 base g sp fl V a.d0 a.d1 b.d0 b.d1 b.d2 b.d3 a.d2 a.d3) 22 14 4 14 22 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hg45_14 hg45_22
  have hg46_2 : (b0_g_46 base g sp fl V a.d0 a.d1 b.d0 b.d1 b.d2 b.d3 a.d2 a.d3)[2] = v43 := (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) h44_2))
  have hg46_5 : (b0_g_46 base g sp fl V a.d0 a.d1 b.d0 b.d1 b.d2 b.d3 a.d2 a.d3)[5] = v34 := (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) h35_5))))))))))))
  obtain ⟨v46, c46, h47_2, hn46⟩ := mul_step_adc (b0_g_46 base g sp fl V a.d0 a.d1 b.d0 b.d1 b.d2 b.d3 a.d2 a.d3) (b0_fl_46 base g sp fl V a.d0 a.d1 b.d0 b.d1 b.d2 b.d3 a.d2 a.d3) 5 2 2 2 5 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hg46_2 hg46_5 hc45 hfl46
  have hg47_8 : (b0_g_47 base g sp fl V a.d0 a.d1 b.d0 b.d1 b.d2 b.d3 a.d2 a.d3)[8] = v25 := (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) h26_8))))))))))))))))))))))
  have hg47_13 : (b0_g_47 base g sp fl V a.d0 a.d1 b.d0 b.d1 b.d2 b.d3 a.d2 a.d3)[13] = v24 := (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) h25_13)))))))))))))))))))))))
  have hg47_16 : (b0_g_47 base g sp fl V a.d0 a.d1 b.d0 b.d1 b.d2 b.d3 a.d2 a.d3)[16] = v30 := (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) h31_16)))))))))))))))))
  have hg47_19 : (b0_g_47 base g sp fl V a.d0 a.d1 b.d0 b.d1 b.d2 b.d3 a.d2 a.d3)[19] = v37 := (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) h38_19))))))))))
  have hg47_4 : (b0_g_47 base g sp fl V a.d0 a.d1 b.d0 b.d1 b.d2 b.d3 a.d2 a.d3)[4] = v45 := (mul_set_ne_of (by decide) (by decide) h46_4)
  have hg47_2 : (b0_g_47 base g sp fl V a.d0 a.d1 b.d0 b.d1 b.d2 b.d3 a.d2 a.d3)[2] = v46 := h47_2
  have hg47_24 : (b0_g_47 base g sp fl V a.d0 a.d1 b.d0 b.d1 b.d2 b.d3 a.d2 a.d3)[24] = v42 := (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) h43_24))))
  have hg47_1 : (b0_g_47 base g sp fl V a.d0 a.d1 b.d0 b.d1 b.d2 b.d3 a.d2 a.d3)[1] = v44 := (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) h45_1))
  have hg47_11 : (b0_g_47 base g sp fl V a.d0 a.d1 b.d0 b.d1 b.d2 b.d3 a.d2 a.d3)[11] = b.d0 := (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) hg44_11)))
  have hg47_10 : (b0_g_47 base g sp fl V a.d0 a.d1 b.d0 b.d1 b.d2 b.d3 a.d2 a.d3)[10] = b.d1 := (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) hg27_10)))))))))))))))))))))
  have hg47_12 : (b0_g_47 base g sp fl V a.d0 a.d1 b.d0 b.d1 b.d2 b.d3 a.d2 a.d3)[12] = b.d2 := (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) hg32_12))))))))))))))))
  have hg47_9 : (b0_g_47 base g sp fl V a.d0 a.d1 b.d0 b.d1 b.d2 b.d3 a.d2 a.d3)[9] = b.d3 := (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) hg38_9))))))))))
  have hg47_23 : (b0_g_47 base g sp fl V a.d0 a.d1 b.d0 b.d1 b.d2 b.d3 a.d2 a.d3)[23] = a.d2 := (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) hg44_23)))
  have hg47_15 : (b0_g_47 base g sp fl V a.d0 a.d1 b.d0 b.d1 b.d2 b.d3 a.d2 a.d3)[15] = a.d3 := (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) h40_15)))))))
  rw [hg47_8, hg47_13, hg47_16, hg47_19, hg47_4, hg47_2, hg47_24, hg47_1,
      hg47_11, hg47_10, hg47_12, hg47_9, hg47_23, hg47_15]
  refine ⟨mul_nat_part1 a.d0.toNat a.d1.toNat b.d0.toNat b.d1.toNat b.d2.toNat b.d3.toNat
      v8.toNat v9.toNat v10.toNat v11.toNat v12.toNat c12 v13.toNat v14.toNat v15.toNat v16.toNat c16
      v17.toNat v18.toNat v19.toNat v20.toNat c20 v21.toNat v22.toNat v23.toNat v24.toNat c24 v25.toNat v26.toNat
      v27.toNat v28.toNat c28 v29.toNat v30.toNat c30 v31.toNat v32.toNat v33.toNat c33 v34.toNat v35.toNat c35
      v36.toNat v37.toNat c37 v38.toNat v40.toNat c40 v41.toNat c41 v43.toNat v45.toNat c45 v46.toNat c46
      hpair25 hpair10 hpair13 hpair17 hpair21 hpair27 hprod27 hpair32 hprod32 hpair38 hprod38
      hn12 hn14 hn16 hn18 hn20 hn22 hn24 hn26 hn28 hn29 hn30 hn33 hn35 hn36 hn37 hn40 hn41 hn43 hn45 hn46
      v16.isLt v20.isLt v22.isLt v26.isLt v33.isLt v40.isLt,
    by rw [Nat.mul_comm a.d2.toNat b.d0.toNat]; exact hpair44, hle44, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem mul_alg_part2 (base : BitVec 64) (g : Vector (BitVec 64) 31) (sp : BitVec 64)
    (fl : Option (BitVec 4)) (V : Bytes) (a b : Limbs4)
    (p0 p1 r16 r19 r4 r2 a2b0_lo a2b0_hi : BitVec 64)
    (hp0 : (b0_g_47 base g sp fl V a.d0 a.d1 b.d0 b.d1 b.d2 b.d3 a.d2 a.d3)[8] = p0)
    (hp1 : (b0_g_47 base g sp fl V a.d0 a.d1 b.d0 b.d1 b.d2 b.d3 a.d2 a.d3)[13] = p1)
    (hr16 : (b0_g_47 base g sp fl V a.d0 a.d1 b.d0 b.d1 b.d2 b.d3 a.d2 a.d3)[16] = r16)
    (hr19 : (b0_g_47 base g sp fl V a.d0 a.d1 b.d0 b.d1 b.d2 b.d3 a.d2 a.d3)[19] = r19)
    (hr4 : (b0_g_47 base g sp fl V a.d0 a.d1 b.d0 b.d1 b.d2 b.d3 a.d2 a.d3)[4] = r4)
    (hr2 : (b0_g_47 base g sp fl V a.d0 a.d1 b.d0 b.d1 b.d2 b.d3 a.d2 a.d3)[2] = r2)
    (ha2b0_lo : (b0_g_47 base g sp fl V a.d0 a.d1 b.d0 b.d1 b.d2 b.d3 a.d2 a.d3)[24] = a2b0_lo)
    (ha2b0_hi : (b0_g_47 base g sp fl V a.d0 a.d1 b.d0 b.d1 b.d2 b.d3 a.d2 a.d3)[1] = a2b0_hi)
    (hb0 : (b0_g_47 base g sp fl V a.d0 a.d1 b.d0 b.d1 b.d2 b.d3 a.d2 a.d3)[11] = b.d0)
    (hb1 : (b0_g_47 base g sp fl V a.d0 a.d1 b.d0 b.d1 b.d2 b.d3 a.d2 a.d3)[10] = b.d1)
    (hb2 : (b0_g_47 base g sp fl V a.d0 a.d1 b.d0 b.d1 b.d2 b.d3 a.d2 a.d3)[12] = b.d2)
    (hb3 : (b0_g_47 base g sp fl V a.d0 a.d1 b.d0 b.d1 b.d2 b.d3 a.d2 a.d3)[9] = b.d3)
    (ha2 : (b0_g_47 base g sp fl V a.d0 a.d1 b.d0 b.d1 b.d2 b.d3 a.d2 a.d3)[23] = a.d2)
    (ha3 : (b0_g_47 base g sp fl V a.d0 a.d1 b.d0 b.d1 b.d2 b.d3 a.d2 a.d3)[15] = a.d3)
    (hrow01 : p0.toNat + p1.toNat * 2 ^ 64 + r16.toNat * 2 ^ 128 + r19.toNat * 2 ^ 192 +
      r4.toNat * 2 ^ 256 + r2.toNat * 2 ^ 320 = (a.d0.toNat + a.d1.toNat * 2 ^ 64) * b.val)
    (ha2b0 : a2b0_lo.toNat + a2b0_hi.toNat * 2 ^ 64 = a.d2.toNat * b.d0.toNat)
    (ha2b0_le : a2b0_hi.toNat ≤ 2 ^ 64 - 2) :
    let g69 := b0_g_69 base g sp fl V a.d0 a.d1 b.d0 b.d1 b.d2 b.d3 a.d2 a.d3
    g69[8].toNat + g69[13].toNat * 2 ^ 64 + g69[14].toNat * 2 ^ 128 +
      g69[16].toNat * 2 ^ 192 + g69[18].toNat * 2 ^ 256 + g69[2].toNat * 2 ^ 320 +
      g69[3].toNat * 2 ^ 384 =
      (a.d0.toNat + a.d1.toNat * 2 ^ 64 + a.d2.toNat * 2 ^ 128) * b.val ∧
    g69[11].toNat + g69[17].toNat * 2 ^ 64 = a.d3.toNat * b.d0.toNat ∧
    g69[17].toNat ≤ 2 ^ 64 - 2 ∧
    g69[10] = b.d1 ∧ g69[12] = b.d2 ∧ g69[9] = b.d3 ∧ g69[15] = a.d3 := by
  dsimp only
  obtain ⟨v47, h48_21, hn47⟩ := mul_step_madd0 (b0_g_47 base g sp fl V a.d0 a.d1 b.d0 b.d1 b.d2 b.d3 a.d2 a.d3) 23 10 21 10 23 21 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hb1 ha2
  have hg48_16 : (b0_g_48 base g sp fl V a.d0 a.d1 b.d0 b.d1 b.d2 b.d3 a.d2 a.d3)[16] = r16 := (mul_set_ne_of (by decide) (by decide) hr16)
  have hg48_24 : (b0_g_48 base g sp fl V a.d0 a.d1 b.d0 b.d1 b.d2 b.d3 a.d2 a.d3)[24] = a2b0_lo := (mul_set_ne_of (by decide) (by decide) ha2b0_lo)
  obtain ⟨v48, c48, h49_14, hfl49, hc48, hn48⟩ := mul_step_adds (b0_g_48 base g sp fl V a.d0 a.d1 b.d0 b.d1 b.d2 b.d3 a.d2 a.d3) 24 16 14 16 24 14 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hg48_16 hg48_24
  have hg49_10 : (b0_g_49 base g sp fl V a.d0 a.d1 b.d0 b.d1 b.d2 b.d3 a.d2 a.d3)[10] = b.d1 := (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) hb1))
  have hg49_23 : (b0_g_49 base g sp fl V a.d0 a.d1 b.d0 b.d1 b.d2 b.d3 a.d2 a.d3)[23] = a.d2 := (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) ha2))
  obtain ⟨v49, h50_6, hn49, hle49⟩ := mul_step_umulh (b0_g_49 base g sp fl V a.d0 a.d1 b.d0 b.d1 b.d2 b.d3 a.d2 a.d3) 23 10 6 10 23 6 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hg49_10 hg49_23
  have hpair49 : v47.toNat + v49.toNat * 2 ^ 64 = b.d1.toNat * a.d2.toNat := mul_pair_nat hn47 hn49
  have hprod49 : b.d1.toNat * a.d2.toNat ≤ (2 ^ 64 - 1) * (2 ^ 64 - 1) := mul_prod_le b.d1 a.d2
  have hg50_1 : (b0_g_50 base g sp fl V a.d0 a.d1 b.d0 b.d1 b.d2 b.d3 a.d2 a.d3)[1] = a2b0_hi := (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) ha2b0_hi)))
  obtain ⟨v50, h51_16, hn50⟩ := mul_step_csinc64 (pcAt base 50) (b0_g_50 base g sp fl V a.d0 a.d1 b.d0 b.d1 b.d2 b.d3 a.d2 a.d3) (b0_sp_1 base g sp fl V a.d0 a.d1 b.d0 b.d1 b.d2 b.d3 a.d2 a.d3) (b0_fl_49 base g sp fl V a.d0 a.d1 b.d0 b.d1 b.d2 b.d3 a.d2 a.d3) 1 16 1 16 (by decide) (by decide) (by decide) (by decide) hg50_1 hc48 hfl49 ha2b0_le
  have hg51_12 : (b0_g_51 base g sp fl V a.d0 a.d1 b.d0 b.d1 b.d2 b.d3 a.d2 a.d3)[12] = b.d2 := (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) hb2))))
  have hg51_23 : (b0_g_51 base g sp fl V a.d0 a.d1 b.d0 b.d1 b.d2 b.d3 a.d2 a.d3)[23] = a.d2 := (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) hg49_23))
  obtain ⟨v51, h52_18, hn51⟩ := mul_step_madd0 (b0_g_51 base g sp fl V a.d0 a.d1 b.d0 b.d1 b.d2 b.d3 a.d2 a.d3) 23 12 18 12 23 18 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hg51_12 hg51_23
  have hg52_16 : (b0_g_52 base g sp fl V a.d0 a.d1 b.d0 b.d1 b.d2 b.d3 a.d2 a.d3)[16] = v50 := (mul_set_ne_of (by decide) (by decide) h51_16)
  have hg52_19 : (b0_g_52 base g sp fl V a.d0 a.d1 b.d0 b.d1 b.d2 b.d3 a.d2 a.d3)[19] = r19 := (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) hr19)))))
  obtain ⟨v52, c52, h53_16, hfl53, hc52, hn52⟩ := mul_step_adds (b0_g_52 base g sp fl V a.d0 a.d1 b.d0 b.d1 b.d2 b.d3 a.d2 a.d3) 19 16 16 16 19 16 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hg52_16 hg52_19
  obtain ⟨v53, h54_5, hn53⟩ := mul_step_csinc32 (pcAt base 53) (b0_g_53 base g sp fl V a.d0 a.d1 b.d0 b.d1 b.d2 b.d3 a.d2 a.d3) (b0_sp_1 base g sp fl V a.d0 a.d1 b.d0 b.d1 b.d2 b.d3 a.d2 a.d3) (b0_fl_53 base g sp fl V a.d0 a.d1 b.d0 b.d1 b.d2 b.d3 a.d2 a.d3) 5 5 (by decide) (by decide) hc52 hfl53
  have hg54_16 : (b0_g_54 base g sp fl V a.d0 a.d1 b.d0 b.d1 b.d2 b.d3 a.d2 a.d3)[16] = v52 := (mul_set_ne_of (by decide) (by decide) h53_16)
  have hg54_21 : (b0_g_54 base g sp fl V a.d0 a.d1 b.d0 b.d1 b.d2 b.d3 a.d2 a.d3)[21] = v47 := (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) h48_21))))))
  obtain ⟨v54, c54, h55_16, hfl55, hc54, hn54⟩ := mul_step_adds (b0_g_54 base g sp fl V a.d0 a.d1 b.d0 b.d1 b.d2 b.d3 a.d2 a.d3) 21 16 16 16 21 16 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hg54_16 hg54_21
  have hg55_12 : (b0_g_55 base g sp fl V a.d0 a.d1 b.d0 b.d1 b.d2 b.d3 a.d2 a.d3)[12] = b.d2 := (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) hg51_12))))
  have hg55_23 : (b0_g_55 base g sp fl V a.d0 a.d1 b.d0 b.d1 b.d2 b.d3 a.d2 a.d3)[23] = a.d2 := (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) hg51_23))))
  obtain ⟨v55, h56_7, hn55, hle55⟩ := mul_step_umulh (b0_g_55 base g sp fl V a.d0 a.d1 b.d0 b.d1 b.d2 b.d3 a.d2 a.d3) 23 12 7 12 23 7 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hg55_12 hg55_23
  have hpair55 : v51.toNat + v55.toNat * 2 ^ 64 = b.d2.toNat * a.d2.toNat := mul_pair_nat hn51 hn55
  have hprod55 : b.d2.toNat * a.d2.toNat ≤ (2 ^ 64 - 1) * (2 ^ 64 - 1) := mul_prod_le b.d2 a.d2
  have hg56_5 : (b0_g_56 base g sp fl V a.d0 a.d1 b.d0 b.d1 b.d2 b.d3 a.d2 a.d3)[5] = v53 := (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) h54_5))
  have hg56_6 : (b0_g_56 base g sp fl V a.d0 a.d1 b.d0 b.d1 b.d2 b.d3 a.d2 a.d3)[6] = v49 := (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) h50_6))))))
  obtain ⟨v56, c56, h57_5, hn56⟩ := mul_step_adc (b0_g_56 base g sp fl V a.d0 a.d1 b.d0 b.d1 b.d2 b.d3 a.d2 a.d3) (b0_fl_55 base g sp fl V a.d0 a.d1 b.d0 b.d1 b.d2 b.d3 a.d2 a.d3) 6 5 5 5 6 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hg56_5 hg56_6 hc54 hfl55
  have hg57_9 : (b0_g_57 base g sp fl V a.d0 a.d1 b.d0 b.d1 b.d2 b.d3 a.d2 a.d3)[9] = b.d3 := (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) hb3))))))))))
  have hg57_23 : (b0_g_57 base g sp fl V a.d0 a.d1 b.d0 b.d1 b.d2 b.d3 a.d2 a.d3)[23] = a.d2 := (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) hg55_23))
  obtain ⟨v57, h58_20, hn57⟩ := mul_step_madd0 (b0_g_57 base g sp fl V a.d0 a.d1 b.d0 b.d1 b.d2 b.d3 a.d2 a.d3) 23 9 20 9 23 20 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hg57_9 hg57_23
  have hg58_5 : (b0_g_58 base g sp fl V a.d0 a.d1 b.d0 b.d1 b.d2 b.d3 a.d2 a.d3)[5] = v56 := (mul_set_ne_of (by decide) (by decide) h57_5)
  have hg58_4 : (b0_g_58 base g sp fl V a.d0 a.d1 b.d0 b.d1 b.d2 b.d3 a.d2 a.d3)[4] = r4 := (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) hr4)))))))))))
  obtain ⟨v58, c58, h59_4, hfl59, hc58, hn58⟩ := mul_step_adds (b0_g_58 base g sp fl V a.d0 a.d1 b.d0 b.d1 b.d2 b.d3 a.d2 a.d3) 4 5 4 5 4 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hg58_5 hg58_4
  obtain ⟨v59, h60_5, hn59⟩ := mul_step_csinc32 (pcAt base 59) (b0_g_59 base g sp fl V a.d0 a.d1 b.d0 b.d1 b.d2 b.d3 a.d2 a.d3) (b0_sp_1 base g sp fl V a.d0 a.d1 b.d0 b.d1 b.d2 b.d3 a.d2 a.d3) (b0_fl_59 base g sp fl V a.d0 a.d1 b.d0 b.d1 b.d2 b.d3 a.d2 a.d3) 5 5 (by decide) (by decide) hc58 hfl59
  have hg60_4 : (b0_g_60 base g sp fl V a.d0 a.d1 b.d0 b.d1 b.d2 b.d3 a.d2 a.d3)[4] = v58 := (mul_set_ne_of (by decide) (by decide) h59_4)
  have hg60_18 : (b0_g_60 base g sp fl V a.d0 a.d1 b.d0 b.d1 b.d2 b.d3 a.d2 a.d3)[18] = v51 := (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) h52_18))))))))
  obtain ⟨v60, c60, h61_18, hfl61, hc60, hn60⟩ := mul_step_adds (b0_g_60 base g sp fl V a.d0 a.d1 b.d0 b.d1 b.d2 b.d3 a.d2 a.d3) 18 4 18 4 18 18 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hg60_4 hg60_18
  have hg61_9 : (b0_g_61 base g sp fl V a.d0 a.d1 b.d0 b.d1 b.d2 b.d3 a.d2 a.d3)[9] = b.d3 := (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) hg57_9))))
  have hg61_23 : (b0_g_61 base g sp fl V a.d0 a.d1 b.d0 b.d1 b.d2 b.d3 a.d2 a.d3)[23] = a.d2 := (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) hg57_23))))
  obtain ⟨v61, h62_3, hn61, hle61⟩ := mul_step_umulh (b0_g_61 base g sp fl V a.d0 a.d1 b.d0 b.d1 b.d2 b.d3 a.d2 a.d3) 23 9 3 9 23 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hg61_9 hg61_23
  have hpair61 : v57.toNat + v61.toNat * 2 ^ 64 = b.d3.toNat * a.d2.toNat := mul_pair_nat hn57 hn61
  have hprod61 : b.d3.toNat * a.d2.toNat ≤ (2 ^ 64 - 1) * (2 ^ 64 - 1) := mul_prod_le b.d3 a.d2
  have hg62_5 : (b0_g_62 base g sp fl V a.d0 a.d1 b.d0 b.d1 b.d2 b.d3 a.d2 a.d3)[5] = v59 := (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) h60_5))
  have hg62_7 : (b0_g_62 base g sp fl V a.d0 a.d1 b.d0 b.d1 b.d2 b.d3 a.d2 a.d3)[7] = v55 := (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) h56_7))))))
  obtain ⟨v62, c62, h63_5, hn62⟩ := mul_step_adc (b0_g_62 base g sp fl V a.d0 a.d1 b.d0 b.d1 b.d2 b.d3 a.d2 a.d3) (b0_fl_61 base g sp fl V a.d0 a.d1 b.d0 b.d1 b.d2 b.d3 a.d2 a.d3) 7 5 5 5 7 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hg62_5 hg62_7 hc60 hfl61
  have hg63_11 : (b0_g_63 base g sp fl V a.d0 a.d1 b.d0 b.d1 b.d2 b.d3 a.d2 a.d3)[11] = b.d0 := (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) hb0))))))))))))))))
  have hg63_15 : (b0_g_63 base g sp fl V a.d0 a.d1 b.d0 b.d1 b.d2 b.d3 a.d2 a.d3)[15] = a.d3 := (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) ha3))))))))))))))))
  obtain ⟨v63, h64_17, hn63, hle63⟩ := mul_step_umulh (b0_g_63 base g sp fl V a.d0 a.d1 b.d0 b.d1 b.d2 b.d3 a.d2 a.d3) 15 11 17 11 15 17 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hg63_11 hg63_15
  have hg64_5 : (b0_g_64 base g sp fl V a.d0 a.d1 b.d0 b.d1 b.d2 b.d3 a.d2 a.d3)[5] = v62 := (mul_set_ne_of (by decide) (by decide) h63_5)
  have hg64_2 : (b0_g_64 base g sp fl V a.d0 a.d1 b.d0 b.d1 b.d2 b.d3 a.d2 a.d3)[2] = r2 := (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) hr2)))))))))))))))))
  obtain ⟨v64, c64, h65_2, hfl65, hc64, hn64⟩ := mul_step_adds (b0_g_64 base g sp fl V a.d0 a.d1 b.d0 b.d1 b.d2 b.d3 a.d2 a.d3) 2 5 2 5 2 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hg64_5 hg64_2
  obtain ⟨v65, h66_5, hn65⟩ := mul_step_csinc32 (pcAt base 65) (b0_g_65 base g sp fl V a.d0 a.d1 b.d0 b.d1 b.d2 b.d3 a.d2 a.d3) (b0_sp_1 base g sp fl V a.d0 a.d1 b.d0 b.d1 b.d2 b.d3 a.d2 a.d3) (b0_fl_65 base g sp fl V a.d0 a.d1 b.d0 b.d1 b.d2 b.d3 a.d2 a.d3) 5 5 (by decide) (by decide) hc64 hfl65
  have hg66_2 : (b0_g_66 base g sp fl V a.d0 a.d1 b.d0 b.d1 b.d2 b.d3 a.d2 a.d3)[2] = v64 := (mul_set_ne_of (by decide) (by decide) h65_2)
  have hg66_20 : (b0_g_66 base g sp fl V a.d0 a.d1 b.d0 b.d1 b.d2 b.d3 a.d2 a.d3)[20] = v57 := (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) h58_20))))))))
  obtain ⟨v66, c66, h67_2, hfl67, hc66, hn66⟩ := mul_step_adds (b0_g_66 base g sp fl V a.d0 a.d1 b.d0 b.d1 b.d2 b.d3 a.d2 a.d3) 20 2 2 2 20 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hg66_2 hg66_20
  have hg67_11 : (b0_g_67 base g sp fl V a.d0 a.d1 b.d0 b.d1 b.d2 b.d3 a.d2 a.d3)[11] = b.d0 := (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) hg63_11))))
  have hg67_15 : (b0_g_67 base g sp fl V a.d0 a.d1 b.d0 b.d1 b.d2 b.d3 a.d2 a.d3)[15] = a.d3 := (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) hg63_15))))
  obtain ⟨v67, h68_11, hn67⟩ := mul_step_madd0 (b0_g_67 base g sp fl V a.d0 a.d1 b.d0 b.d1 b.d2 b.d3 a.d2 a.d3) 15 11 11 11 15 11 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hg67_11 hg67_15
  have hpair67 : v67.toNat + v63.toNat * 2 ^ 64 = b.d0.toNat * a.d3.toNat := mul_pair_nat hn67 hn63
  have hprod67 : b.d0.toNat * a.d3.toNat ≤ (2 ^ 64 - 1) * (2 ^ 64 - 1) := mul_prod_le b.d0 a.d3
  have hg68_5 : (b0_g_68 base g sp fl V a.d0 a.d1 b.d0 b.d1 b.d2 b.d3 a.d2 a.d3)[5] = v65 := (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) h66_5))
  have hg68_3 : (b0_g_68 base g sp fl V a.d0 a.d1 b.d0 b.d1 b.d2 b.d3 a.d2 a.d3)[3] = v61 := (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) h62_3))))))
  obtain ⟨v68, c68, h69_3, hn68⟩ := mul_step_adc (b0_g_68 base g sp fl V a.d0 a.d1 b.d0 b.d1 b.d2 b.d3 a.d2 a.d3) (b0_fl_67 base g sp fl V a.d0 a.d1 b.d0 b.d1 b.d2 b.d3 a.d2 a.d3) 3 5 3 5 3 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hg68_5 hg68_3 hc66 hfl67
  have hg69_8 : (b0_g_69 base g sp fl V a.d0 a.d1 b.d0 b.d1 b.d2 b.d3 a.d2 a.d3)[8] = p0 := (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) hp0))))))))))))))))))))))
  have hg69_13 : (b0_g_69 base g sp fl V a.d0 a.d1 b.d0 b.d1 b.d2 b.d3 a.d2 a.d3)[13] = p1 := (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) hp1))))))))))))))))))))))
  have hg69_14 : (b0_g_69 base g sp fl V a.d0 a.d1 b.d0 b.d1 b.d2 b.d3 a.d2 a.d3)[14] = v48 := (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) h49_14))))))))))))))))))))
  have hg69_16 : (b0_g_69 base g sp fl V a.d0 a.d1 b.d0 b.d1 b.d2 b.d3 a.d2 a.d3)[16] = v54 := (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) h55_16))))))))))))))
  have hg69_18 : (b0_g_69 base g sp fl V a.d0 a.d1 b.d0 b.d1 b.d2 b.d3 a.d2 a.d3)[18] = v60 := (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) h61_18))))))))
  have hg69_2 : (b0_g_69 base g sp fl V a.d0 a.d1 b.d0 b.d1 b.d2 b.d3 a.d2 a.d3)[2] = v66 := (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) h67_2))
  have hg69_3 : (b0_g_69 base g sp fl V a.d0 a.d1 b.d0 b.d1 b.d2 b.d3 a.d2 a.d3)[3] = v68 := h69_3
  have hg69_11 : (b0_g_69 base g sp fl V a.d0 a.d1 b.d0 b.d1 b.d2 b.d3 a.d2 a.d3)[11] = v67 := (mul_set_ne_of (by decide) (by decide) h68_11)
  have hg69_17 : (b0_g_69 base g sp fl V a.d0 a.d1 b.d0 b.d1 b.d2 b.d3 a.d2 a.d3)[17] = v63 := (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) h64_17)))))
  have hg69_10 : (b0_g_69 base g sp fl V a.d0 a.d1 b.d0 b.d1 b.d2 b.d3 a.d2 a.d3)[10] = b.d1 := (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) hg49_10))))))))))))))))))))
  have hg69_12 : (b0_g_69 base g sp fl V a.d0 a.d1 b.d0 b.d1 b.d2 b.d3 a.d2 a.d3)[12] = b.d2 := (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) hg55_12))))))))))))))
  have hg69_9 : (b0_g_69 base g sp fl V a.d0 a.d1 b.d0 b.d1 b.d2 b.d3 a.d2 a.d3)[9] = b.d3 := (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) hg61_9))))))))
  have hg69_15 : (b0_g_69 base g sp fl V a.d0 a.d1 b.d0 b.d1 b.d2 b.d3 a.d2 a.d3)[15] = a.d3 := (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) hg67_15))
  rw [hg69_8, hg69_13, hg69_14, hg69_16, hg69_18, hg69_2, hg69_3, hg69_11, hg69_17,
      hg69_10, hg69_12, hg69_9, hg69_15]
  refine ⟨by
      rw [Nat.add_mul]
      exact mul_nat_part2 ((a.d0.toNat + a.d1.toNat * 2 ^ 64) * b.val) a.d2.toNat
        b.d0.toNat b.d1.toNat b.d2.toNat b.d3.toNat p0.toNat p1.toNat r16.toNat r19.toNat r4.toNat r2.toNat
        a2b0_lo.toNat a2b0_hi.toNat v47.toNat v48.toNat c48 v49.toNat v50.toNat v51.toNat v52.toNat c52
        v53.toNat v54.toNat c54 v55.toNat v56.toNat c56 v57.toNat v58.toNat c58 v59.toNat v60.toNat c60
        v61.toNat v62.toNat c62 v64.toNat c64 v65.toNat v66.toNat c66 v68.toNat c68
        hrow01 ha2b0 hpair49 hprod49 hpair55 hprod55 hpair61 hprod61
        hn48 hn50 hn52 hn53 hn54 hn56 hn58 hn59 hn60 hn62 hn64 hn65 hn66 hn68
        r19.isLt r4.isLt r2.isLt v50.isLt v56.isLt v62.isLt,
    by rw [Nat.mul_comm a.d3.toNat b.d0.toNat]; exact hpair67, hle63, rfl, rfl, rfl, rfl⟩

private theorem mul_alg_part3 (base : BitVec 64) (g : Vector (BitVec 64) 31) (sp : BitVec 64)
    (fl : Option (BitVec 4)) (V : Bytes) (a b : Limbs4)
    (p0 p1 p2 r16 r18 r2 r3 a3b0_lo a3b0_hi : BitVec 64)
    (hp0 : (b0_g_69 base g sp fl V a.d0 a.d1 b.d0 b.d1 b.d2 b.d3 a.d2 a.d3)[8] = p0)
    (hp1 : (b0_g_69 base g sp fl V a.d0 a.d1 b.d0 b.d1 b.d2 b.d3 a.d2 a.d3)[13] = p1)
    (hp2 : (b0_g_69 base g sp fl V a.d0 a.d1 b.d0 b.d1 b.d2 b.d3 a.d2 a.d3)[14] = p2)
    (hr16 : (b0_g_69 base g sp fl V a.d0 a.d1 b.d0 b.d1 b.d2 b.d3 a.d2 a.d3)[16] = r16)
    (hr18 : (b0_g_69 base g sp fl V a.d0 a.d1 b.d0 b.d1 b.d2 b.d3 a.d2 a.d3)[18] = r18)
    (hr2 : (b0_g_69 base g sp fl V a.d0 a.d1 b.d0 b.d1 b.d2 b.d3 a.d2 a.d3)[2] = r2)
    (hr3 : (b0_g_69 base g sp fl V a.d0 a.d1 b.d0 b.d1 b.d2 b.d3 a.d2 a.d3)[3] = r3)
    (ha3b0_lo : (b0_g_69 base g sp fl V a.d0 a.d1 b.d0 b.d1 b.d2 b.d3 a.d2 a.d3)[11] = a3b0_lo)
    (ha3b0_hi : (b0_g_69 base g sp fl V a.d0 a.d1 b.d0 b.d1 b.d2 b.d3 a.d2 a.d3)[17] = a3b0_hi)
    (hb1 : (b0_g_69 base g sp fl V a.d0 a.d1 b.d0 b.d1 b.d2 b.d3 a.d2 a.d3)[10] = b.d1)
    (hb2 : (b0_g_69 base g sp fl V a.d0 a.d1 b.d0 b.d1 b.d2 b.d3 a.d2 a.d3)[12] = b.d2)
    (hb3 : (b0_g_69 base g sp fl V a.d0 a.d1 b.d0 b.d1 b.d2 b.d3 a.d2 a.d3)[9] = b.d3)
    (ha3 : (b0_g_69 base g sp fl V a.d0 a.d1 b.d0 b.d1 b.d2 b.d3 a.d2 a.d3)[15] = a.d3)
    (hrow012 : p0.toNat + p1.toNat * 2 ^ 64 + p2.toNat * 2 ^ 128 + r16.toNat * 2 ^ 192 +
      r18.toNat * 2 ^ 256 + r2.toNat * 2 ^ 320 + r3.toNat * 2 ^ 384 =
      (a.d0.toNat + a.d1.toNat * 2 ^ 64 + a.d2.toNat * 2 ^ 128) * b.val)
    (ha3b0 : a3b0_lo.toNat + a3b0_hi.toNat * 2 ^ 64 = a.d3.toNat * b.d0.toNat)
    (ha3b0_le : a3b0_hi.toNat ≤ 2 ^ 64 - 2) :
    let g94 := b0_g_94 base g sp fl V a.d0 a.d1 b.d0 b.d1 b.d2 b.d3 a.d2 a.d3
    ∃ p4 : BitVec 64,
      g94[8].toNat + g94[13].toNat * 2 ^ 64 + g94[14].toNat * 2 ^ 128 + g94[11].toNat * 2 ^ 192 +
        (p4.toNat + g94[12].toNat * 2 ^ 64 + g94[9].toNat * 2 ^ 128 + g94[16].toNat * 2 ^ 192) * 2 ^ 256 =
        a.val * b.val ∧
      g94[10].toNat + g94[18].toNat * 2 ^ 64 = p4.toNat * feC ∧
      g94[15].toNat = g94[12].toNat * feC / 2 ^ 64 ∧
      g94[15].toNat < 2 ^ 33 ∧
      g94[17] = mulC64 := by
  dsimp only
  obtain ⟨v69, h70_1, hn69, hle69⟩ := mul_step_umulh (b0_g_69 base g sp fl V a.d0 a.d1 b.d0 b.d1 b.d2 b.d3 a.d2 a.d3) 15 10 1 10 15 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hb1 ha3
  have hg70_10 : (b0_g_70 base g sp fl V a.d0 a.d1 b.d0 b.d1 b.d2 b.d3 a.d2 a.d3)[10] = b.d1 := (mul_set_ne_of (by decide) (by decide) hb1)
  have hg70_15 : (b0_g_70 base g sp fl V a.d0 a.d1 b.d0 b.d1 b.d2 b.d3 a.d2 a.d3)[15] = a.d3 := (mul_set_ne_of (by decide) (by decide) ha3)
  obtain ⟨v70, h71_10, hn70⟩ := mul_step_madd0 (b0_g_70 base g sp fl V a.d0 a.d1 b.d0 b.d1 b.d2 b.d3 a.d2 a.d3) 15 10 10 10 15 10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hg70_10 hg70_15
  have hpair70 : v70.toNat + v69.toNat * 2 ^ 64 = b.d1.toNat * a.d3.toNat := mul_pair_nat hn70 hn69
  have hprod70 : b.d1.toNat * a.d3.toNat ≤ (2 ^ 64 - 1) * (2 ^ 64 - 1) := mul_prod_le b.d1 a.d3
  have hg71_16 : (b0_g_71 base g sp fl V a.d0 a.d1 b.d0 b.d1 b.d2 b.d3 a.d2 a.d3)[16] = r16 := (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) hr16))
  have hg71_11 : (b0_g_71 base g sp fl V a.d0 a.d1 b.d0 b.d1 b.d2 b.d3 a.d2 a.d3)[11] = a3b0_lo := (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) ha3b0_lo))
  obtain ⟨v71, c71, h72_11, hfl72, hc71, hn71⟩ := mul_step_adds (b0_g_71 base g sp fl V a.d0 a.d1 b.d0 b.d1 b.d2 b.d3 a.d2 a.d3) 11 16 11 16 11 11 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hg71_16 hg71_11
  have hg72_12 : (b0_g_72 base g sp fl V a.d0 a.d1 b.d0 b.d1 b.d2 b.d3 a.d2 a.d3)[12] = b.d2 := (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) hb2)))
  have hg72_15 : (b0_g_72 base g sp fl V a.d0 a.d1 b.d0 b.d1 b.d2 b.d3 a.d2 a.d3)[15] = a.d3 := (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) hg70_15))
  obtain ⟨v72, h73_4, hn72, hle72⟩ := mul_step_umulh (b0_g_72 base g sp fl V a.d0 a.d1 b.d0 b.d1 b.d2 b.d3 a.d2 a.d3) 15 12 4 12 15 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hg72_12 hg72_15
  have hg73_17 : (b0_g_73 base g sp fl V a.d0 a.d1 b.d0 b.d1 b.d2 b.d3 a.d2 a.d3)[17] = a3b0_hi := (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) ha3b0_hi))))
  obtain ⟨v73, h74_17, hn73⟩ := mul_step_csinc64 (pcAt base 73) (b0_g_73 base g sp fl V a.d0 a.d1 b.d0 b.d1 b.d2 b.d3 a.d2 a.d3) (b0_sp_1 base g sp fl V a.d0 a.d1 b.d0 b.d1 b.d2 b.d3 a.d2 a.d3) (b0_fl_72 base g sp fl V a.d0 a.d1 b.d0 b.d1 b.d2 b.d3 a.d2 a.d3) 17 17 17 17 (by decide) (by decide) (by decide) (by decide) hg73_17 hc71 hfl72 ha3b0_le
  have hg74_18 : (b0_g_74 base g sp fl V a.d0 a.d1 b.d0 b.d1 b.d2 b.d3 a.d2 a.d3)[18] = r18 := (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) hr18)))))
  obtain ⟨v74, c74, h75_17, hfl75, hc74, hn74⟩ := mul_step_adds (b0_g_74 base g sp fl V a.d0 a.d1 b.d0 b.d1 b.d2 b.d3 a.d2 a.d3) 18 17 17 17 18 17 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h74_17 hg74_18
  have hg75_12 : (b0_g_75 base g sp fl V a.d0 a.d1 b.d0 b.d1 b.d2 b.d3 a.d2 a.d3)[12] = b.d2 := (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) hg72_12)))
  have hg75_15 : (b0_g_75 base g sp fl V a.d0 a.d1 b.d0 b.d1 b.d2 b.d3 a.d2 a.d3)[15] = a.d3 := (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) hg72_15)))
  obtain ⟨v75, h76_12, hn75⟩ := mul_step_madd0 (b0_g_75 base g sp fl V a.d0 a.d1 b.d0 b.d1 b.d2 b.d3 a.d2 a.d3) 15 12 12 12 15 12 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hg75_12 hg75_15
  have hpair75 : v75.toNat + v72.toNat * 2 ^ 64 = b.d2.toNat * a.d3.toNat := mul_pair_nat hn75 hn72
  have hprod75 : b.d2.toNat * a.d3.toNat ≤ (2 ^ 64 - 1) * (2 ^ 64 - 1) := mul_prod_le b.d2 a.d3
  have hg76_9 : (b0_g_76 base g sp fl V a.d0 a.d1 b.d0 b.d1 b.d2 b.d3 a.d2 a.d3)[9] = b.d3 := (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) hb3)))))))
  have hg76_15 : (b0_g_76 base g sp fl V a.d0 a.d1 b.d0 b.d1 b.d2 b.d3 a.d2 a.d3)[15] = a.d3 := (mul_set_ne_of (by decide) (by decide) hg75_15)
  obtain ⟨v76, h77_16, hn76, hle76⟩ := mul_step_umulh (b0_g_76 base g sp fl V a.d0 a.d1 b.d0 b.d1 b.d2 b.d3 a.d2 a.d3) 15 9 16 9 15 16 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hg76_9 hg76_15
  have hg77_9 : (b0_g_77 base g sp fl V a.d0 a.d1 b.d0 b.d1 b.d2 b.d3 a.d2 a.d3)[9] = b.d3 := (mul_set_ne_of (by decide) (by decide) hg76_9)
  have hg77_15 : (b0_g_77 base g sp fl V a.d0 a.d1 b.d0 b.d1 b.d2 b.d3 a.d2 a.d3)[15] = a.d3 := (mul_set_ne_of (by decide) (by decide) hg76_15)
  obtain ⟨v77, h78_9, hn77⟩ := mul_step_madd0 (b0_g_77 base g sp fl V a.d0 a.d1 b.d0 b.d1 b.d2 b.d3 a.d2 a.d3) 15 9 9 9 15 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hg77_9 hg77_15
  have hpair77 : v77.toNat + v76.toNat * 2 ^ 64 = b.d3.toNat * a.d3.toNat := mul_pair_nat hn77 hn76
  have hprod77 : b.d3.toNat * a.d3.toNat ≤ (2 ^ 64 - 1) * (2 ^ 64 - 1) := mul_prod_le b.d3 a.d3
  obtain ⟨v78, h79_15, hn78⟩ := mul_step_csinc32 (pcAt base 78) (b0_g_78 base g sp fl V a.d0 a.d1 b.d0 b.d1 b.d2 b.d3 a.d2 a.d3) (b0_sp_1 base g sp fl V a.d0 a.d1 b.d0 b.d1 b.d2 b.d3 a.d2 a.d3) (b0_fl_75 base g sp fl V a.d0 a.d1 b.d0 b.d1 b.d2 b.d3 a.d2 a.d3) 15 15 (by decide) (by decide) hc74 hfl75
  have hg79_17 : (b0_g_79 base g sp fl V a.d0 a.d1 b.d0 b.d1 b.d2 b.d3 a.d2 a.d3)[17] = v74 := (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) h75_17))))
  have hg79_10 : (b0_g_79 base g sp fl V a.d0 a.d1 b.d0 b.d1 b.d2 b.d3 a.d2 a.d3)[10] = v70 := (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) h71_10))))))))
  obtain ⟨v79, c79, h80_10, hfl80, hc79, hn79⟩ := mul_step_adds (b0_g_79 base g sp fl V a.d0 a.d1 b.d0 b.d1 b.d2 b.d3 a.d2 a.d3) 10 17 10 17 10 10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hg79_17 hg79_10
  have hg80_15 : (b0_g_80 base g sp fl V a.d0 a.d1 b.d0 b.d1 b.d2 b.d3 a.d2 a.d3)[15] = v78 := (mul_set_ne_of (by decide) (by decide) h79_15)
  have hg80_1 : (b0_g_80 base g sp fl V a.d0 a.d1 b.d0 b.d1 b.d2 b.d3 a.d2 a.d3)[1] = v69 := (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) h70_1))))))))))
  obtain ⟨v80, c80, h81_15, hn80⟩ := mul_step_adc (b0_g_80 base g sp fl V a.d0 a.d1 b.d0 b.d1 b.d2 b.d3 a.d2 a.d3) (b0_fl_80 base g sp fl V a.d0 a.d1 b.d0 b.d1 b.d2 b.d3 a.d2 a.d3) 1 15 15 15 1 15 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hg80_15 hg80_1 hc79 hfl80
  have h82_17 : (b0_g_82 base g sp fl V a.d0 a.d1 b.d0 b.d1 b.d2 b.d3 a.d2 a.d3)[17] = 977#64 := by rw [b0_g_82, mul_set_eq (by decide : 17 < 31)]; exact mul_movz_977 _
  have hg82_15 : (b0_g_82 base g sp fl V a.d0 a.d1 b.d0 b.d1 b.d2 b.d3 a.d2 a.d3)[15] = v80 := (mul_set_ne_of (by decide) (by decide) h81_15)
  have hg82_2 : (b0_g_82 base g sp fl V a.d0 a.d1 b.d0 b.d1 b.d2 b.d3 a.d2 a.d3)[2] = r2 := (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) hr2)))))))))))))
  obtain ⟨v82, c82, h83_15, hfl83, hc82, hn82⟩ := mul_step_adds (b0_g_82 base g sp fl V a.d0 a.d1 b.d0 b.d1 b.d2 b.d3 a.d2 a.d3) 2 15 15 15 2 15 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hg82_15 hg82_2
  have hg83_17 : (b0_g_83 base g sp fl V a.d0 a.d1 b.d0 b.d1 b.d2 b.d3 a.d2 a.d3)[17] = 977#64 := (mul_set_ne_of (by decide) (by decide) h82_17)
  have h84_17 : (b0_g_84 base g sp fl V a.d0 a.d1 b.d0 b.d1 b.d2 b.d3 a.d2 a.d3)[17] = mulC64 := by rw [b0_g_84, mul_set_eq (by decide : 17 < 31)]; exact mul_movk_feC hg83_17
  obtain ⟨v84, h85_1, hn84⟩ := mul_step_csinc32 (pcAt base 84) (b0_g_84 base g sp fl V a.d0 a.d1 b.d0 b.d1 b.d2 b.d3 a.d2 a.d3) (b0_sp_1 base g sp fl V a.d0 a.d1 b.d0 b.d1 b.d2 b.d3 a.d2 a.d3) (b0_fl_83 base g sp fl V a.d0 a.d1 b.d0 b.d1 b.d2 b.d3 a.d2 a.d3) 1 1 (by decide) (by decide) hc82 hfl83
  have hg85_15 : (b0_g_85 base g sp fl V a.d0 a.d1 b.d0 b.d1 b.d2 b.d3 a.d2 a.d3)[15] = v82 := (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) h83_15))
  have hg85_12 : (b0_g_85 base g sp fl V a.d0 a.d1 b.d0 b.d1 b.d2 b.d3 a.d2 a.d3)[12] = v75 := (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) h76_12)))))))))
  obtain ⟨v85, c85, h86_12, hfl86, hc85, hn85⟩ := mul_step_adds (b0_g_85 base g sp fl V a.d0 a.d1 b.d0 b.d1 b.d2 b.d3 a.d2 a.d3) 12 15 12 15 12 12 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hg85_15 hg85_12
  have hg86_10 : (b0_g_86 base g sp fl V a.d0 a.d1 b.d0 b.d1 b.d2 b.d3 a.d2 a.d3)[10] = v79 := (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) h80_10))))))
  have hg86_17 : (b0_g_86 base g sp fl V a.d0 a.d1 b.d0 b.d1 b.d2 b.d3 a.d2 a.d3)[17] = mulC64 := (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) h84_17))
  obtain ⟨v86, h87_18, hn86, hle86⟩ := mul_step_umulh (b0_g_86 base g sp fl V a.d0 a.d1 b.d0 b.d1 b.d2 b.d3 a.d2 a.d3) 17 10 18 10 17 18 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hg86_10 hg86_17
  have hfe86 : v86.toNat < 2 ^ 33 := by rw [hn86]; exact mul_hi_feC_lt_nat v79
  have hg87_1 : (b0_g_87 base g sp fl V a.d0 a.d1 b.d0 b.d1 b.d2 b.d3 a.d2 a.d3)[1] = v84 := (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) h85_1))
  have hg87_4 : (b0_g_87 base g sp fl V a.d0 a.d1 b.d0 b.d1 b.d2 b.d3 a.d2 a.d3)[4] = v72 := (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) h73_4))))))))))))))
  obtain ⟨v87, c87, h88_1, hn87⟩ := mul_step_adc (b0_g_87 base g sp fl V a.d0 a.d1 b.d0 b.d1 b.d2 b.d3 a.d2 a.d3) (b0_fl_86 base g sp fl V a.d0 a.d1 b.d0 b.d1 b.d2 b.d3 a.d2 a.d3) 4 1 1 1 4 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hg87_1 hg87_4 hc85 hfl86
  have hg88_10 : (b0_g_88 base g sp fl V a.d0 a.d1 b.d0 b.d1 b.d2 b.d3 a.d2 a.d3)[10] = v79 := (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) hg86_10))
  have hg88_17 : (b0_g_88 base g sp fl V a.d0 a.d1 b.d0 b.d1 b.d2 b.d3 a.d2 a.d3)[17] = mulC64 := (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) hg86_17))
  obtain ⟨v88, h89_10, hn88⟩ := mul_step_madd0 (b0_g_88 base g sp fl V a.d0 a.d1 b.d0 b.d1 b.d2 b.d3 a.d2 a.d3) 17 10 10 10 17 10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hg88_10 hg88_17
  have hpair88 : v88.toNat + v86.toNat * 2 ^ 64 = v79.toNat * mulC64.toNat := mul_pair_nat hn88 hn86
  have hprod88 : v79.toNat * mulC64.toNat ≤ (2 ^ 64 - 1) * (2 ^ 64 - 1) := mul_prod_le v79 mulC64
  have hg89_1 : (b0_g_89 base g sp fl V a.d0 a.d1 b.d0 b.d1 b.d2 b.d3 a.d2 a.d3)[1] = v87 := (mul_set_ne_of (by decide) (by decide) h88_1)
  have hg89_3 : (b0_g_89 base g sp fl V a.d0 a.d1 b.d0 b.d1 b.d2 b.d3 a.d2 a.d3)[3] = r3 := (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) hr3))))))))))))))))))))
  obtain ⟨v89, c89, h90_1, hfl90, hc89, hn89⟩ := mul_step_adds (b0_g_89 base g sp fl V a.d0 a.d1 b.d0 b.d1 b.d2 b.d3 a.d2 a.d3) 3 1 1 1 3 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hg89_1 hg89_3
  obtain ⟨v90, h91_2, hn90⟩ := mul_step_csinc32 (pcAt base 90) (b0_g_90 base g sp fl V a.d0 a.d1 b.d0 b.d1 b.d2 b.d3 a.d2 a.d3) (b0_sp_1 base g sp fl V a.d0 a.d1 b.d0 b.d1 b.d2 b.d3 a.d2 a.d3) (b0_fl_90 base g sp fl V a.d0 a.d1 b.d0 b.d1 b.d2 b.d3 a.d2 a.d3) 2 2 (by decide) (by decide) hc89 hfl90
  have hg91_1 : (b0_g_91 base g sp fl V a.d0 a.d1 b.d0 b.d1 b.d2 b.d3 a.d2 a.d3)[1] = v89 := (mul_set_ne_of (by decide) (by decide) h90_1)
  have hg91_9 : (b0_g_91 base g sp fl V a.d0 a.d1 b.d0 b.d1 b.d2 b.d3 a.d2 a.d3)[9] = v77 := (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) h78_9)))))))))))))
  obtain ⟨v91, c91, h92_9, hfl92, hc91, hn91⟩ := mul_step_adds (b0_g_91 base g sp fl V a.d0 a.d1 b.d0 b.d1 b.d2 b.d3 a.d2 a.d3) 9 1 9 1 9 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hg91_1 hg91_9
  have hg92_12 : (b0_g_92 base g sp fl V a.d0 a.d1 b.d0 b.d1 b.d2 b.d3 a.d2 a.d3)[12] = v85 := (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) h86_12))))))
  have hg92_17 : (b0_g_92 base g sp fl V a.d0 a.d1 b.d0 b.d1 b.d2 b.d3 a.d2 a.d3)[17] = mulC64 := (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) hg88_17))))
  obtain ⟨v92, h93_15, hn92, hle92⟩ := mul_step_umulh (b0_g_92 base g sp fl V a.d0 a.d1 b.d0 b.d1 b.d2 b.d3 a.d2 a.d3) 17 12 15 12 17 15 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hg92_12 hg92_17
  have hfe92 : v92.toNat < 2 ^ 33 := by rw [hn92]; exact mul_hi_feC_lt_nat v85
  have hg93_2 : (b0_g_93 base g sp fl V a.d0 a.d1 b.d0 b.d1 b.d2 b.d3 a.d2 a.d3)[2] = v90 := (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) h91_2))
  have hg93_16 : (b0_g_93 base g sp fl V a.d0 a.d1 b.d0 b.d1 b.d2 b.d3 a.d2 a.d3)[16] = v76 := (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) h77_16))))))))))))))))
  obtain ⟨v93, c93, h94_16, hn93⟩ := mul_step_adc (b0_g_93 base g sp fl V a.d0 a.d1 b.d0 b.d1 b.d2 b.d3 a.d2 a.d3) (b0_fl_92 base g sp fl V a.d0 a.d1 b.d0 b.d1 b.d2 b.d3 a.d2 a.d3) 16 2 16 2 16 16 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hg93_2 hg93_16 hc91 hfl92
  have hg94_8 : (b0_g_94 base g sp fl V a.d0 a.d1 b.d0 b.d1 b.d2 b.d3 a.d2 a.d3)[8] = p0 := (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) hp0)))))))))))))))))))))))))
  have hg94_13 : (b0_g_94 base g sp fl V a.d0 a.d1 b.d0 b.d1 b.d2 b.d3 a.d2 a.d3)[13] = p1 := (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) hp1)))))))))))))))))))))))))
  have hg94_14 : (b0_g_94 base g sp fl V a.d0 a.d1 b.d0 b.d1 b.d2 b.d3 a.d2 a.d3)[14] = p2 := (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) hp2)))))))))))))))))))))))))
  have hg94_11 : (b0_g_94 base g sp fl V a.d0 a.d1 b.d0 b.d1 b.d2 b.d3 a.d2 a.d3)[11] = v71 := (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) h72_11))))))))))))))))))))))
  have hg94_10 : (b0_g_94 base g sp fl V a.d0 a.d1 b.d0 b.d1 b.d2 b.d3 a.d2 a.d3)[10] = v88 := (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) h89_10)))))
  have hg94_12 : (b0_g_94 base g sp fl V a.d0 a.d1 b.d0 b.d1 b.d2 b.d3 a.d2 a.d3)[12] = v85 := (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) hg92_12))
  have hg94_9 : (b0_g_94 base g sp fl V a.d0 a.d1 b.d0 b.d1 b.d2 b.d3 a.d2 a.d3)[9] = v91 := (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) h92_9))
  have hg94_16 : (b0_g_94 base g sp fl V a.d0 a.d1 b.d0 b.d1 b.d2 b.d3 a.d2 a.d3)[16] = v93 := h94_16
  have hg94_17 : (b0_g_94 base g sp fl V a.d0 a.d1 b.d0 b.d1 b.d2 b.d3 a.d2 a.d3)[17] = mulC64 := (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) hg92_17))
  have hg94_18 : (b0_g_94 base g sp fl V a.d0 a.d1 b.d0 b.d1 b.d2 b.d3 a.d2 a.d3)[18] = v86 := (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) h87_18)))))))
  have hg94_15 : (b0_g_94 base g sp fl V a.d0 a.d1 b.d0 b.d1 b.d2 b.d3 a.d2 a.d3)[15] = v92 := (mul_set_ne_of (by decide) (by decide) h93_15)
  refine ⟨v79, ?_⟩
  rw [hg94_8, hg94_13, hg94_14, hg94_11, hg94_10, hg94_12, hg94_9, hg94_16, hg94_17, hg94_18, hg94_15]
  have hfe : mulC64.toNat = feC := by decide
  refine ⟨?_, by rw [← hfe]; exact hpair88, by rw [← hfe]; exact hn92, hfe92, rfl⟩
  have ha : a.val = (a.d0.toNat + a.d1.toNat * 2 ^ 64 + a.d2.toNat * 2 ^ 128) + a.d3.toNat * 2 ^ 192 := rfl
  rw [ha, Nat.add_mul _ _ b.val]
  exact mul_nat_part3 ((a.d0.toNat + a.d1.toNat * 2 ^ 64 + a.d2.toNat * 2 ^ 128) * b.val) a.d3.toNat
    b.d0.toNat b.d1.toNat b.d2.toNat b.d3.toNat p0.toNat p1.toNat p2.toNat r16.toNat r18.toNat r2.toNat r3.toNat
    a3b0_lo.toNat a3b0_hi.toNat v69.toNat v70.toNat v71.toNat c71 v72.toNat v73.toNat v74.toNat c74
    v75.toNat v76.toNat v77.toNat v78.toNat v79.toNat c79 v80.toNat c80 v82.toNat c82 v84.toNat v85.toNat c85
    v87.toNat c87 v89.toNat c89 v90.toNat v91.toNat c91 v93.toNat c93
    hrow012 ha3b0 hpair70 hprod70 hpair75 hprod75 hpair77 hprod77
    hn71 hn73 hn74 hn78 hn79 hn80 hn82 hn84 hn85 hn87 hn89 hn90 hn91 hn93
    r18.isLt r2.isLt r3.isLt v73.isLt v80.isLt v87.isLt

private theorem mul_alg_part4 (base : BitVec 64) (g : Vector (BitVec 64) 31) (sp : BitVec 64)
    (fl : Option (BitVec 4)) (V : Bytes) (a b : Limbs4)
    (p0 p1 p2 p3 p4 p5 p6 p7 p4c_lo p4c_hi p5c_hi : BitVec 64)
    (hp0 : (b0_g_94 base g sp fl V a.d0 a.d1 b.d0 b.d1 b.d2 b.d3 a.d2 a.d3)[8] = p0)
    (hp1 : (b0_g_94 base g sp fl V a.d0 a.d1 b.d0 b.d1 b.d2 b.d3 a.d2 a.d3)[13] = p1)
    (hp2 : (b0_g_94 base g sp fl V a.d0 a.d1 b.d0 b.d1 b.d2 b.d3 a.d2 a.d3)[14] = p2)
    (hp3 : (b0_g_94 base g sp fl V a.d0 a.d1 b.d0 b.d1 b.d2 b.d3 a.d2 a.d3)[11] = p3)
    (hp4c_lo : (b0_g_94 base g sp fl V a.d0 a.d1 b.d0 b.d1 b.d2 b.d3 a.d2 a.d3)[10] = p4c_lo)
    (hp4c_hi : (b0_g_94 base g sp fl V a.d0 a.d1 b.d0 b.d1 b.d2 b.d3 a.d2 a.d3)[18] = p4c_hi)
    (hp5 : (b0_g_94 base g sp fl V a.d0 a.d1 b.d0 b.d1 b.d2 b.d3 a.d2 a.d3)[12] = p5)
    (hp5c_hi : (b0_g_94 base g sp fl V a.d0 a.d1 b.d0 b.d1 b.d2 b.d3 a.d2 a.d3)[15] = p5c_hi)
    (hp6 : (b0_g_94 base g sp fl V a.d0 a.d1 b.d0 b.d1 b.d2 b.d3 a.d2 a.d3)[9] = p6)
    (hp7 : (b0_g_94 base g sp fl V a.d0 a.d1 b.d0 b.d1 b.d2 b.d3 a.d2 a.d3)[16] = p7)
    (h17 : (b0_g_94 base g sp fl V a.d0 a.d1 b.d0 b.d1 b.d2 b.d3 a.d2 a.d3)[17] = mulC64)
    (hp4c : p4c_lo.toNat + p4c_hi.toNat * 2 ^ 64 = p4.toNat * feC)
    (hp5c_h : p5c_hi.toNat = p5.toNat * feC / 2 ^ 64)
    (hp5c_lt : p5c_hi.toNat < 2 ^ 33) :
    let g112 := b0_g_112 base g sp fl V a.d0 a.d1 b.d0 b.d1 b.d2 b.d3 a.d2 a.d3
    g112[8].toNat + g112[12].toNat * 2 ^ 64 + g112[9].toNat * 2 ^ 128 +
      g112[14].toNat * 2 ^ 192 + g112[10].toNat * 2 ^ 256 =
      (p0.toNat + p1.toNat * 2 ^ 64 + p2.toNat * 2 ^ 128 + p3.toNat * 2 ^ 192) +
      (p4.toNat + p5.toNat * 2 ^ 64 + p6.toNat * 2 ^ 128 + p7.toNat * 2 ^ 192) * feC ∧
    g112[10].toNat < 2 ^ 34 ∧
    g112[14].toNat = (g112[11].toNat + g112[13].toNat) % 2 ^ 64 ∧
    g112[17] = mulC64 := by
  dsimp only
  obtain ⟨v94, h95_12, hn94⟩ := mul_step_madd0 (b0_g_94 base g sp fl V a.d0 a.d1 b.d0 b.d1 b.d2 b.d3 a.d2 a.d3) 17 12 12 12 17 12 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hp5 h17
  have hg95_10 : (b0_g_95 base g sp fl V a.d0 a.d1 b.d0 b.d1 b.d2 b.d3 a.d2 a.d3)[10] = p4c_lo := (mul_set_ne_of (by decide) (by decide) hp4c_lo)
  have hg95_8 : (b0_g_95 base g sp fl V a.d0 a.d1 b.d0 b.d1 b.d2 b.d3 a.d2 a.d3)[8] = p0 := (mul_set_ne_of (by decide) (by decide) hp0)
  obtain ⟨v95, c95, h96_8, hfl96, hc95, hn95⟩ := mul_step_adds (b0_g_95 base g sp fl V a.d0 a.d1 b.d0 b.d1 b.d2 b.d3 a.d2 a.d3) 8 10 8 10 8 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hg95_10 hg95_8
  have hg96_9 : (b0_g_96 base g sp fl V a.d0 a.d1 b.d0 b.d1 b.d2 b.d3 a.d2 a.d3)[9] = p6 := (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) hp6))
  have hg96_17 : (b0_g_96 base g sp fl V a.d0 a.d1 b.d0 b.d1 b.d2 b.d3 a.d2 a.d3)[17] = mulC64 := (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) h17))
  obtain ⟨v96, h97_1, hn96, hle96⟩ := mul_step_umulh (b0_g_96 base g sp fl V a.d0 a.d1 b.d0 b.d1 b.d2 b.d3 a.d2 a.d3) 17 9 1 9 17 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hg96_9 hg96_17
  have hfe96 : v96.toNat < 2 ^ 33 := by rw [hn96]; exact mul_hi_feC_lt_nat p6
  have hg97_13 : (b0_g_97 base g sp fl V a.d0 a.d1 b.d0 b.d1 b.d2 b.d3 a.d2 a.d3)[13] = p1 := (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) hp1)))
  have hg97_18 : (b0_g_97 base g sp fl V a.d0 a.d1 b.d0 b.d1 b.d2 b.d3 a.d2 a.d3)[18] = p4c_hi := (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) hp4c_hi)))
  obtain ⟨v97, c97, h98_13, hfl98, hc97, hn97⟩ := mul_step_adcs (b0_g_97 base g sp fl V a.d0 a.d1 b.d0 b.d1 b.d2 b.d3 a.d2 a.d3) (b0_fl_96 base g sp fl V a.d0 a.d1 b.d0 b.d1 b.d2 b.d3 a.d2 a.d3) 18 13 13 13 18 13 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hg97_13 hg97_18 hc95 hfl96
  have hg98_9 : (b0_g_98 base g sp fl V a.d0 a.d1 b.d0 b.d1 b.d2 b.d3 a.d2 a.d3)[9] = p6 := (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) hg96_9))
  have hg98_17 : (b0_g_98 base g sp fl V a.d0 a.d1 b.d0 b.d1 b.d2 b.d3 a.d2 a.d3)[17] = mulC64 := (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) hg96_17))
  obtain ⟨v98, h99_9, hn98⟩ := mul_step_madd0 (b0_g_98 base g sp fl V a.d0 a.d1 b.d0 b.d1 b.d2 b.d3 a.d2 a.d3) 17 9 9 9 17 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hg98_9 hg98_17
  have hpair98 : v98.toNat + v96.toNat * 2 ^ 64 = p6.toNat * mulC64.toNat := mul_pair_nat hn98 hn96
  have hprod98 : p6.toNat * mulC64.toNat ≤ (2 ^ 64 - 1) * (2 ^ 64 - 1) := mul_prod_le p6 mulC64
  have hg99_16 : (b0_g_99 base g sp fl V a.d0 a.d1 b.d0 b.d1 b.d2 b.d3 a.d2 a.d3)[16] = p7 := (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) hp7)))))
  have hg99_17 : (b0_g_99 base g sp fl V a.d0 a.d1 b.d0 b.d1 b.d2 b.d3 a.d2 a.d3)[17] = mulC64 := (mul_set_ne_of (by decide) (by decide) hg98_17)
  obtain ⟨v99, h100_2, hn99⟩ := mul_step_madd0 (b0_g_99 base g sp fl V a.d0 a.d1 b.d0 b.d1 b.d2 b.d3 a.d2 a.d3) 17 16 2 16 17 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hg99_16 hg99_17
  have hg100_16 : (b0_g_100 base g sp fl V a.d0 a.d1 b.d0 b.d1 b.d2 b.d3 a.d2 a.d3)[16] = p7 := (mul_set_ne_of (by decide) (by decide) hg99_16)
  have hg100_17 : (b0_g_100 base g sp fl V a.d0 a.d1 b.d0 b.d1 b.d2 b.d3 a.d2 a.d3)[17] = mulC64 := (mul_set_ne_of (by decide) (by decide) hg99_17)
  obtain ⟨v100, h101_10, hn100, hle100⟩ := mul_step_umulh (b0_g_100 base g sp fl V a.d0 a.d1 b.d0 b.d1 b.d2 b.d3 a.d2 a.d3) 17 16 10 16 17 10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hg100_16 hg100_17
  have hfe100 : v100.toNat < 2 ^ 33 := by rw [hn100]; exact mul_hi_feC_lt_nat p7
  have hpair100 : v99.toNat + v100.toNat * 2 ^ 64 = p7.toNat * mulC64.toNat := mul_pair_nat hn99 hn100
  have hprod100 : p7.toNat * mulC64.toNat ≤ (2 ^ 64 - 1) * (2 ^ 64 - 1) := mul_prod_le p7 mulC64
  obtain ⟨v101, h102_16, hn101⟩ := mul_step_csinc32 (pcAt base 101) (b0_g_101 base g sp fl V a.d0 a.d1 b.d0 b.d1 b.d2 b.d3 a.d2 a.d3) (b0_sp_1 base g sp fl V a.d0 a.d1 b.d0 b.d1 b.d2 b.d3 a.d2 a.d3) (b0_fl_98 base g sp fl V a.d0 a.d1 b.d0 b.d1 b.d2 b.d3 a.d2 a.d3) 16 16 (by decide) (by decide) hc97 hfl98
  have hg102_13 : (b0_g_102 base g sp fl V a.d0 a.d1 b.d0 b.d1 b.d2 b.d3 a.d2 a.d3)[13] = v97 := (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) h98_13))))
  have hg102_12 : (b0_g_102 base g sp fl V a.d0 a.d1 b.d0 b.d1 b.d2 b.d3 a.d2 a.d3)[12] = v94 := (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) h95_12)))))))
  obtain ⟨v102, c102, h103_12, hfl103, hc102, hn102⟩ := mul_step_adds (b0_g_102 base g sp fl V a.d0 a.d1 b.d0 b.d1 b.d2 b.d3 a.d2 a.d3) 12 13 12 13 12 12 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hg102_13 hg102_12
  have hg103_16 : (b0_g_103 base g sp fl V a.d0 a.d1 b.d0 b.d1 b.d2 b.d3 a.d2 a.d3)[16] = v101 := (mul_set_ne_of (by decide) (by decide) h102_16)
  have hg103_15 : (b0_g_103 base g sp fl V a.d0 a.d1 b.d0 b.d1 b.d2 b.d3 a.d2 a.d3)[15] = p5c_hi := (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) hp5c_hi)))))))))
  obtain ⟨v103, c103, h104_13, hn103⟩ := mul_step_adc (b0_g_103 base g sp fl V a.d0 a.d1 b.d0 b.d1 b.d2 b.d3 a.d2 a.d3) (b0_fl_103 base g sp fl V a.d0 a.d1 b.d0 b.d1 b.d2 b.d3 a.d2 a.d3) 15 16 13 16 15 13 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hg103_16 hg103_15 hc102 hfl103
  have hg104_9 : (b0_g_104 base g sp fl V a.d0 a.d1 b.d0 b.d1 b.d2 b.d3 a.d2 a.d3)[9] = v98 := (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) h99_9)))))
  have hg104_14 : (b0_g_104 base g sp fl V a.d0 a.d1 b.d0 b.d1 b.d2 b.d3 a.d2 a.d3)[14] = p2 := (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) hp2))))))))))
  obtain ⟨v104, c104, h105_9, hfl105, hc104, hn104⟩ := mul_step_adds (b0_g_104 base g sp fl V a.d0 a.d1 b.d0 b.d1 b.d2 b.d3 a.d2 a.d3) 14 9 9 9 14 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hg104_9 hg104_14
  have hg105_1 : (b0_g_105 base g sp fl V a.d0 a.d1 b.d0 b.d1 b.d2 b.d3 a.d2 a.d3)[1] = v96 := (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) h97_1))))))))
  obtain ⟨v105, h106_14, hn105⟩ := mul_step_csinc64 (pcAt base 105) (b0_g_105 base g sp fl V a.d0 a.d1 b.d0 b.d1 b.d2 b.d3 a.d2 a.d3) (b0_sp_1 base g sp fl V a.d0 a.d1 b.d0 b.d1 b.d2 b.d3 a.d2 a.d3) (b0_fl_105 base g sp fl V a.d0 a.d1 b.d0 b.d1 b.d2 b.d3 a.d2 a.d3) 1 14 1 14 (by decide) (by decide) (by decide) (by decide) hg105_1 hc104 hfl105 hle96
  have hlt105 : v105.toNat < 2 ^ 34 := mul_lt33_add_le1 hfe96 hc104 hn105
  have hg106_2 : (b0_g_106 base g sp fl V a.d0 a.d1 b.d0 b.d1 b.d2 b.d3 a.d2 a.d3)[2] = v99 := (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) h100_2))))))
  have hg106_11 : (b0_g_106 base g sp fl V a.d0 a.d1 b.d0 b.d1 b.d2 b.d3 a.d2 a.d3)[11] = p3 := (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) hp3))))))))))))
  obtain ⟨v106, c106, h107_11, hfl107, hc106, hn106⟩ := mul_step_adds (b0_g_106 base g sp fl V a.d0 a.d1 b.d0 b.d1 b.d2 b.d3 a.d2 a.d3) 11 2 11 2 11 11 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hg106_2 hg106_11
  have hg107_10 : (b0_g_107 base g sp fl V a.d0 a.d1 b.d0 b.d1 b.d2 b.d3 a.d2 a.d3)[10] = v100 := (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) h101_10))))))
  obtain ⟨v107, h108_10, hn107⟩ := mul_step_csinc64 (pcAt base 107) (b0_g_107 base g sp fl V a.d0 a.d1 b.d0 b.d1 b.d2 b.d3 a.d2 a.d3) (b0_sp_1 base g sp fl V a.d0 a.d1 b.d0 b.d1 b.d2 b.d3 a.d2 a.d3) (b0_fl_107 base g sp fl V a.d0 a.d1 b.d0 b.d1 b.d2 b.d3 a.d2 a.d3) 10 10 10 10 (by decide) (by decide) (by decide) (by decide) hg107_10 hc106 hfl107 hle100
  have hlt107 : v107.toNat < 2 ^ 34 := mul_lt33_add_le1 hfe100 hc106 hn107
  have hg108_9 : (b0_g_108 base g sp fl V a.d0 a.d1 b.d0 b.d1 b.d2 b.d3 a.d2 a.d3)[9] = v104 := (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) h105_9)))
  have hg108_13 : (b0_g_108 base g sp fl V a.d0 a.d1 b.d0 b.d1 b.d2 b.d3 a.d2 a.d3)[13] = v103 := (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) h104_13))))
  obtain ⟨v108, c108, h109_9, hfl109, hc108, hn108⟩ := mul_step_adds (b0_g_108 base g sp fl V a.d0 a.d1 b.d0 b.d1 b.d2 b.d3 a.d2 a.d3) 13 9 9 9 13 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hg108_9 hg108_13
  have hg109_14 : (b0_g_109 base g sp fl V a.d0 a.d1 b.d0 b.d1 b.d2 b.d3 a.d2 a.d3)[14] = v105 := (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) h106_14)))
  obtain ⟨v109, h110_13, hn109⟩ := mul_step_csinc64_lt34 (pcAt base 109) (b0_g_109 base g sp fl V a.d0 a.d1 b.d0 b.d1 b.d2 b.d3 a.d2 a.d3) (b0_sp_1 base g sp fl V a.d0 a.d1 b.d0 b.d1 b.d2 b.d3 a.d2 a.d3) (b0_fl_109 base g sp fl V a.d0 a.d1 b.d0 b.d1 b.d2 b.d3 a.d2 a.d3) 14 13 14 13 (by decide) (by decide) (by decide) (by decide) hg109_14 hc108 hfl109 hlt105
  have hg110_11 : (b0_g_110 base g sp fl V a.d0 a.d1 b.d0 b.d1 b.d2 b.d3 a.d2 a.d3)[11] = v106 := (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) h107_11)))
  have hg110_14 : (b0_g_110 base g sp fl V a.d0 a.d1 b.d0 b.d1 b.d2 b.d3 a.d2 a.d3)[14] = v105 := (mul_set_ne_of (by decide) (by decide) hg109_14)
  obtain ⟨v110, c110, h111_14, hfl111, hc110, hn110⟩ := mul_step_adcs (b0_g_110 base g sp fl V a.d0 a.d1 b.d0 b.d1 b.d2 b.d3 a.d2 a.d3) (b0_fl_109 base g sp fl V a.d0 a.d1 b.d0 b.d1 b.d2 b.d3 a.d2 a.d3) 14 11 14 11 14 14 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hg110_11 hg110_14 hc108 hfl109
  have hg111_10 : (b0_g_111 base g sp fl V a.d0 a.d1 b.d0 b.d1 b.d2 b.d3 a.d2 a.d3)[10] = v107 := (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) h108_10)))
  obtain ⟨v111, h112_10, hn111⟩ := mul_step_csinc64_lt34 (pcAt base 111) (b0_g_111 base g sp fl V a.d0 a.d1 b.d0 b.d1 b.d2 b.d3 a.d2 a.d3) (b0_sp_1 base g sp fl V a.d0 a.d1 b.d0 b.d1 b.d2 b.d3 a.d2 a.d3) (b0_fl_111 base g sp fl V a.d0 a.d1 b.d0 b.d1 b.d2 b.d3 a.d2 a.d3) 10 10 10 10 (by decide) (by decide) (by decide) (by decide) hg111_10 hc110 hfl111 hlt107
  have hlt111 : v111.toNat < 2 ^ 34 := mul_lt33_add2_le1 hfe100 hc106 hc110 hn107 hn111
  have hg112_8 : (b0_g_112 base g sp fl V a.d0 a.d1 b.d0 b.d1 b.d2 b.d3 a.d2 a.d3)[8] = v95 := (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) h96_8))))))))))))))))
  have hg112_12 : (b0_g_112 base g sp fl V a.d0 a.d1 b.d0 b.d1 b.d2 b.d3 a.d2 a.d3)[12] = v102 := (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) h103_12)))))))))
  have hg112_9 : (b0_g_112 base g sp fl V a.d0 a.d1 b.d0 b.d1 b.d2 b.d3 a.d2 a.d3)[9] = v108 := (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) h109_9)))
  have hg112_14 : (b0_g_112 base g sp fl V a.d0 a.d1 b.d0 b.d1 b.d2 b.d3 a.d2 a.d3)[14] = v110 := (mul_set_ne_of (by decide) (by decide) h111_14)
  have hg112_10 : (b0_g_112 base g sp fl V a.d0 a.d1 b.d0 b.d1 b.d2 b.d3 a.d2 a.d3)[10] = v111 := h112_10
  have hg112_11 : (b0_g_112 base g sp fl V a.d0 a.d1 b.d0 b.d1 b.d2 b.d3 a.d2 a.d3)[11] = v106 := (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) hg110_11))
  have hg112_13 : (b0_g_112 base g sp fl V a.d0 a.d1 b.d0 b.d1 b.d2 b.d3 a.d2 a.d3)[13] = v109 := (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) h110_13))
  have hg112_17 : (b0_g_112 base g sp fl V a.d0 a.d1 b.d0 b.d1 b.d2 b.d3 a.d2 a.d3)[17] = mulC64 := (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) hg100_17))))))))))))
  have hfe : mulC64.toNat = feC := by decide
  have hp5c : v94.toNat + p5c_hi.toNat * 2 ^ 64 = p5.toNat * feC := mul_pair_nat (by rw [← hfe]; exact hn94) hp5c_h
  have hp6c : v98.toNat + v96.toNat * 2 ^ 64 = p6.toNat * feC := by rw [← hfe]; exact hpair98
  have hp7c : v99.toNat + v100.toNat * 2 ^ 64 = p7.toNat * feC := by rw [← hfe]; exact hpair100
  have hres := mul_nat_part4 p0.toNat p1.toNat p2.toNat p3.toNat p4.toNat p5.toNat p6.toNat p7.toNat
    p4c_lo.toNat p4c_hi.toNat p5c_hi.toNat v94.toNat v95.toNat c95 v96.toNat v97.toNat c97
    v98.toNat v99.toNat v100.toNat v101.toNat v102.toNat c102 v103.toNat c103 v104.toNat c104
    v105.toNat v106.toNat c106 v107.toNat v108.toNat c108 v109.toNat v110.toNat c110 v111.toNat
    hp4c hp5c hp5c_lt hp6c hp7c hn95 hn97 hn101 hn102 hn103 hn104 hn105 hn106 hn107 hn108 hn109 hn110 hn111
    hc97 hc102 v110.isLt
  rw [hg112_8, hg112_12, hg112_9, hg112_14, hg112_10, hg112_11, hg112_13, hg112_17]
  exact ⟨hres.1, hlt111, hres.2, rfl⟩

private theorem mul_alg_part5 (base : BitVec 64) (g : Vector (BitVec 64) 31) (sp : BitVec 64)
    (fl : Option (BitVec 4)) (V : Bytes) (a b : Limbs4)
    (q0 q1 q2 q3 chi x11 x13 : BitVec 64)
    (hq0 : (b0_g_112 base g sp fl V a.d0 a.d1 b.d0 b.d1 b.d2 b.d3 a.d2 a.d3)[8] = q0)
    (hq1 : (b0_g_112 base g sp fl V a.d0 a.d1 b.d0 b.d1 b.d2 b.d3 a.d2 a.d3)[12] = q1)
    (hq2 : (b0_g_112 base g sp fl V a.d0 a.d1 b.d0 b.d1 b.d2 b.d3 a.d2 a.d3)[9] = q2)
    (hq3 : (b0_g_112 base g sp fl V a.d0 a.d1 b.d0 b.d1 b.d2 b.d3 a.d2 a.d3)[14] = q3)
    (hchi : (b0_g_112 base g sp fl V a.d0 a.d1 b.d0 b.d1 b.d2 b.d3 a.d2 a.d3)[10] = chi)
    (hx11 : (b0_g_112 base g sp fl V a.d0 a.d1 b.d0 b.d1 b.d2 b.d3 a.d2 a.d3)[11] = x11)
    (hx13 : (b0_g_112 base g sp fl V a.d0 a.d1 b.d0 b.d1 b.d2 b.d3 a.d2 a.d3)[13] = x13)
    (h17 : (b0_g_112 base g sp fl V a.d0 a.d1 b.d0 b.d1 b.d2 b.d3 a.d2 a.d3)[17] = mulC64)
    (hchi_lt : chi.toNat < 2 ^ 34)
    (hq3_eq : q3.toNat = (x11.toNat + x13.toNat) % 2 ^ 64) :
    let g122 := b0_g_122 base g sp fl V a.d0 a.d1 b.d0 b.d1 b.d2 b.d3 a.d2 a.d3
    let g125 := b0_g_125 base g sp fl V a.d0 a.d1 b.d0 b.d1 b.d2 b.d3 a.d2 a.d3
    let u : Limbs4 := ⟨g122[8], g122[10], g125[8], g125[9]⟩
    u.val % feP = (q0.toNat + q1.toNat * 2 ^ 64 + q2.toNat * 2 ^ 128 + q3.toNat * 2 ^ 192 +
      chi.toNat * feC) % feP := by
  dsimp only
  obtain ⟨v112, h113_15, hn112⟩ := mul_step_madd0 (b0_g_112 base g sp fl V a.d0 a.d1 b.d0 b.d1 b.d2 b.d3 a.d2 a.d3) 17 10 15 10 17 15 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hchi h17
  have hg113_10 : (b0_g_113 base g sp fl V a.d0 a.d1 b.d0 b.d1 b.d2 b.d3 a.d2 a.d3)[10] = chi := (mul_set_ne_of (by decide) (by decide) hchi)
  have hg113_17 : (b0_g_113 base g sp fl V a.d0 a.d1 b.d0 b.d1 b.d2 b.d3 a.d2 a.d3)[17] = mulC64 := (mul_set_ne_of (by decide) (by decide) h17)
  obtain ⟨v113, h114_10, hn113, hle113⟩ := mul_step_umulh (b0_g_113 base g sp fl V a.d0 a.d1 b.d0 b.d1 b.d2 b.d3 a.d2 a.d3) 17 10 10 10 17 10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hg113_10 hg113_17
  have hfe113 : v113.toNat < 2 ^ 33 := by rw [hn113]; exact mul_hi_feC_lt_nat chi
  have hpair113 : v112.toNat + v113.toNat * 2 ^ 64 = chi.toNat * mulC64.toNat := mul_pair_nat hn112 hn113
  have hprod113 : chi.toNat * mulC64.toNat ≤ (2 ^ 64 - 1) * (2 ^ 64 - 1) := mul_prod_le chi mulC64
  have hg114_15 : (b0_g_114 base g sp fl V a.d0 a.d1 b.d0 b.d1 b.d2 b.d3 a.d2 a.d3)[15] = v112 := (mul_set_ne_of (by decide) (by decide) h113_15)
  have hg114_8 : (b0_g_114 base g sp fl V a.d0 a.d1 b.d0 b.d1 b.d2 b.d3 a.d2 a.d3)[8] = q0 := (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) hq0))
  obtain ⟨v114, c114, h115_8, hfl115, hc114, hn114⟩ := mul_step_adds (b0_g_114 base g sp fl V a.d0 a.d1 b.d0 b.d1 b.d2 b.d3 a.d2 a.d3) 8 15 8 15 8 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hg114_15 hg114_8
  have hg115_10 : (b0_g_115 base g sp fl V a.d0 a.d1 b.d0 b.d1 b.d2 b.d3 a.d2 a.d3)[10] = v113 := (mul_set_ne_of (by decide) (by decide) h114_10)
  obtain ⟨v115, h116_15, hn115⟩ := mul_step_csinc64 (pcAt base 115) (b0_g_115 base g sp fl V a.d0 a.d1 b.d0 b.d1 b.d2 b.d3 a.d2 a.d3) (b0_sp_1 base g sp fl V a.d0 a.d1 b.d0 b.d1 b.d2 b.d3 a.d2 a.d3) (b0_fl_115 base g sp fl V a.d0 a.d1 b.d0 b.d1 b.d2 b.d3 a.d2 a.d3) 10 15 10 15 (by decide) (by decide) (by decide) (by decide) hg115_10 hc114 hfl115 hle113
  have hlt115 : v115.toNat < 2 ^ 34 := mul_lt33_add_le1 hfe113 hc114 hn115
  have hg116_12 : (b0_g_116 base g sp fl V a.d0 a.d1 b.d0 b.d1 b.d2 b.d3 a.d2 a.d3)[12] = q1 := (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) hq1))))
  have hg116_10 : (b0_g_116 base g sp fl V a.d0 a.d1 b.d0 b.d1 b.d2 b.d3 a.d2 a.d3)[10] = v113 := (mul_set_ne_of (by decide) (by decide) hg115_10)
  obtain ⟨v116, c116, hfl117, hc116, hn116⟩ := mul_step_adcs_xzr (b0_g_116 base g sp fl V a.d0 a.d1 b.d0 b.d1 b.d2 b.d3 a.d2 a.d3) (b0_fl_115 base g sp fl V a.d0 a.d1 b.d0 b.d1 b.d2 b.d3 a.d2 a.d3) 10 12 12 10 (by decide) (by decide) (by decide) (by decide) hg116_12 hg116_10 hc114 hfl115
  have hg117_9 : (b0_g_117 base g sp fl V a.d0 a.d1 b.d0 b.d1 b.d2 b.d3 a.d2 a.d3)[9] = q2 := (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) hq2)))))
  obtain ⟨v117, c117, hfl118, hc117, hn117⟩ := mul_step_adcs_zz (b0_g_117 base g sp fl V a.d0 a.d1 b.d0 b.d1 b.d2 b.d3 a.d2 a.d3) (b0_fl_117 base g sp fl V a.d0 a.d1 b.d0 b.d1 b.d2 b.d3 a.d2 a.d3) 9 9 (by decide) (by decide) hg117_9 hc116 hfl117
  have hg118_14 : (b0_g_118 base g sp fl V a.d0 a.d1 b.d0 b.d1 b.d2 b.d3 a.d2 a.d3)[14] = q3 := (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) hq3))))))
  obtain ⟨v118, c118, hfl119, hc118, hn118⟩ := mul_step_adcs_zz (b0_g_118 base g sp fl V a.d0 a.d1 b.d0 b.d1 b.d2 b.d3 a.d2 a.d3) (b0_fl_118 base g sp fl V a.d0 a.d1 b.d0 b.d1 b.d2 b.d3 a.d2 a.d3) 14 14 (by decide) (by decide) hg118_14 hc117 hfl118
  have hg119_17 : (b0_g_119 base g sp fl V a.d0 a.d1 b.d0 b.d1 b.d2 b.d3 a.d2 a.d3)[17] = mulC64 := (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) hg113_17))))))
  obtain ⟨v119, h120_10, hn119⟩ := mul_step_csel (pcAt base 119) (b0_g_119 base g sp fl V a.d0 a.d1 b.d0 b.d1 b.d2 b.d3 a.d2 a.d3) (b0_sp_1 base g sp fl V a.d0 a.d1 b.d0 b.d1 b.d2 b.d3 a.d2 a.d3) (b0_fl_119 base g sp fl V a.d0 a.d1 b.d0 b.d1 b.d2 b.d3 a.d2 a.d3) hg119_17 hc118 hfl119
  have hg120_8 : (b0_g_120 base g sp fl V a.d0 a.d1 b.d0 b.d1 b.d2 b.d3 a.d2 a.d3)[8] = v114 := (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) h115_8)))))
  obtain ⟨v120, c120, h121_8, hfl121, hc120, hn120⟩ := mul_step_adds (b0_g_120 base g sp fl V a.d0 a.d1 b.d0 b.d1 b.d2 b.d3 a.d2 a.d3) 8 10 8 10 8 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h120_10 hg120_8
  have hg121_15 : (b0_g_121 base g sp fl V a.d0 a.d1 b.d0 b.d1 b.d2 b.d3 a.d2 a.d3)[15] = v115 := (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) h116_15)))))
  have hg121_12 : (b0_g_121 base g sp fl V a.d0 a.d1 b.d0 b.d1 b.d2 b.d3 a.d2 a.d3)[12] = q1 := (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) hg116_12)))))
  obtain ⟨v121, c121, h122_10, hfl122, hc121, hn121⟩ := mul_step_adcs (b0_g_121 base g sp fl V a.d0 a.d1 b.d0 b.d1 b.d2 b.d3 a.d2 a.d3) (b0_fl_121 base g sp fl V a.d0 a.d1 b.d0 b.d1 b.d2 b.d3 a.d2 a.d3) 12 15 10 15 12 10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hg121_15 hg121_12 hc120 hfl121
  have hg122_9 : (b0_g_122 base g sp fl V a.d0 a.d1 b.d0 b.d1 b.d2 b.d3 a.d2 a.d3)[9] = q2 := (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) hg117_9)))))
  obtain ⟨v123, c123, h124_8, hfl124, hc123, hn123⟩ := mul_step_adcs_z (b0_g_122 base g sp fl V a.d0 a.d1 b.d0 b.d1 b.d2 b.d3 a.d2 a.d3) (b0_fl_122 base g sp fl V a.d0 a.d1 b.d0 b.d1 b.d2 b.d3 a.d2 a.d3) 9 8 9 8 (by decide) (by decide) (by decide) (by decide) hg122_9 hc121 hfl122
  have hg124_11 : (b0_g_124 base g sp fl V a.d0 a.d1 b.d0 b.d1 b.d2 b.d3 a.d2 a.d3)[11] = x11 := (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) hx11)))))))))))
  have hg124_13 : (b0_g_124 base g sp fl V a.d0 a.d1 b.d0 b.d1 b.d2 b.d3 a.d2 a.d3)[13] = x13 := (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) hx13)))))))))))
  obtain ⟨v124, c124, h125_9, hn124⟩ := mul_step_adc (b0_g_124 base g sp fl V a.d0 a.d1 b.d0 b.d1 b.d2 b.d3 a.d2 a.d3) (b0_fl_124 base g sp fl V a.d0 a.d1 b.d0 b.d1 b.d2 b.d3 a.d2 a.d3) 13 11 9 11 13 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hg124_11 hg124_13 hc123 hfl124
  have hg125_8 : (b0_g_125 base g sp fl V a.d0 a.d1 b.d0 b.d1 b.d2 b.d3 a.d2 a.d3)[8] = v123 := (mul_set_ne_of (by decide) (by decide) h124_8)
  have hg125_10 : (b0_g_125 base g sp fl V a.d0 a.d1 b.d0 b.d1 b.d2 b.d3 a.d2 a.d3)[10] = v121 := (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) h122_10))
  have hg125_9 : (b0_g_125 base g sp fl V a.d0 a.d1 b.d0 b.d1 b.d2 b.d3 a.d2 a.d3)[9] = v124 := h125_9
  have hfe : mulC64.toNat = feC := by decide
  have hchic : v112.toNat + v113.toNat * 2 ^ 64 = chi.toNat * feC := by rw [← hfe]; exact hpair113
  have hg122_8 : (b0_g_122 base g sp fl V a.d0 a.d1 b.d0 b.d1 b.d2 b.d3 a.d2 a.d3)[8] = v120 :=
    mul_set_ne_of (by decide) (by decide) h121_8
  have hg122_10 : (b0_g_122 base g sp fl V a.d0 a.d1 b.d0 b.d1 b.d2 b.d3 a.d2 a.d3)[10] = v121 := h122_10
  rw [hg122_8, hg122_10, hg125_8, hg125_9]
  exact mul_nat_part5 q0.toNat q1.toNat q2.toNat q3.toNat chi.toNat x11.toNat x13.toNat
    v112.toNat v113.toNat v114.toNat c114 v115.toNat v116.toNat c116 v117.toNat c117 v118.toNat c118
    v119.toNat v120.toNat c120 v121.toNat c121 v123.toNat c123 v124.toNat c124
    hchi_lt hq3_eq hchic hn114 hn115 hn116 hn117 hn118 hn119 hn120 hn121 hn123 hn124 hc118
    q0.isLt q1.isLt q2.isLt q3.isLt v114.isLt v116.isLt v117.isLt v118.isLt v120.isLt v121.isLt v123.isLt v124.isLt

private theorem mul_pres_x0_0 (base : BitVec 64) (g : Vector (BitVec 64) 31) (sp : BitVec 64)
    (fl : Option (BitVec 4)) (V : Bytes) (a b : Limbs4) :
    (b0_g_29 base g sp fl V a.d0 a.d1 b.d0 b.d1 b.d2 b.d3 a.d2 a.d3)[0] = g[0] := (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) rfl))))))))))))))))))))))))))))
private theorem mul_pres_x0_1 (base : BitVec 64) (g : Vector (BitVec 64) 31) (sp : BitVec 64)
    (fl : Option (BitVec 4)) (V : Bytes) (a b : Limbs4) :
    (b0_g_54 base g sp fl V a.d0 a.d1 b.d0 b.d1 b.d2 b.d3 a.d2 a.d3)[0] = (b0_g_29 base g sp fl V a.d0 a.d1 b.d0 b.d1 b.d2 b.d3 a.d2 a.d3)[0] := (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) rfl))))))))))))))))))))))))))
private theorem mul_pres_x0_2 (base : BitVec 64) (g : Vector (BitVec 64) 31) (sp : BitVec 64)
    (fl : Option (BitVec 4)) (V : Bytes) (a b : Limbs4) :
    (b0_g_79 base g sp fl V a.d0 a.d1 b.d0 b.d1 b.d2 b.d3 a.d2 a.d3)[0] = (b0_g_54 base g sp fl V a.d0 a.d1 b.d0 b.d1 b.d2 b.d3 a.d2 a.d3)[0] := (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) rfl)))))))))))))))))))))))))
private theorem mul_pres_x0_3 (base : BitVec 64) (g : Vector (BitVec 64) 31) (sp : BitVec 64)
    (fl : Option (BitVec 4)) (V : Bytes) (a b : Limbs4) :
    (b0_g_104 base g sp fl V a.d0 a.d1 b.d0 b.d1 b.d2 b.d3 a.d2 a.d3)[0] = (b0_g_79 base g sp fl V a.d0 a.d1 b.d0 b.d1 b.d2 b.d3 a.d2 a.d3)[0] := (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) rfl)))))))))))))))))))))))))
private theorem mul_pres_x0_4 (base : BitVec 64) (g : Vector (BitVec 64) 31) (sp : BitVec 64)
    (fl : Option (BitVec 4)) (V : Bytes) (a b : Limbs4) :
    (b0_g_125 base g sp fl V a.d0 a.d1 b.d0 b.d1 b.d2 b.d3 a.d2 a.d3)[0] = (b0_g_104 base g sp fl V a.d0 a.d1 b.d0 b.d1 b.d2 b.d3 a.d2 a.d3)[0] := (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) rfl))))))))))))))))))))
private theorem mul_pres_cal_0 (base : BitVec 64) (g : Vector (BitVec 64) 31) (sp : BitVec 64)
    (fl : Option (BitVec 4)) (V : Bytes) (a b : Limbs4) (reg : Nat) (hr : reg < 31) (h25 : 25 ≤ reg) (h29 : reg < 29) :
    (b0_g_29 base g sp fl V a.d0 a.d1 b.d0 b.d1 b.d2 b.d3 a.d2 a.d3)[reg] = g[reg] := by
  have hne : ∀ d : Nat, d < 25 ∨ d ≥ 29 → reg ≠ d := fun d hd => by omega
  exact (mul_set_ne_of hr (hne 16 (by omega)) (mul_set_ne_of hr (hne 14 (by omega)) (mul_set_ne_of hr (hne 16 (by omega)) (mul_set_ne_of hr (hne 8 (by omega)) (mul_set_ne_of hr (hne 13 (by omega)) (mul_set_ne_of hr (hne 3 (by omega)) (mul_set_ne_of hr (hne 2 (by omega)) (mul_set_ne_of hr (hne 16 (by omega)) (mul_set_ne_of hr (hne 4 (by omega)) (mul_set_ne_of hr (hne 19 (by omega)) (mul_set_ne_of hr (hne 4 (by omega)) (mul_set_ne_of hr (hne 2 (by omega)) (mul_set_ne_of hr (hne 18 (by omega)) (mul_set_ne_of hr (hne 7 (by omega)) (mul_set_ne_of hr (hne 18 (by omega)) (mul_set_ne_of hr (hne 4 (by omega)) (mul_set_ne_of hr (hne 13 (by omega)) (mul_set_ne_of hr (hne 21 (by omega)) (mul_set_ne_of hr (hne 18 (by omega)) (mul_set_ne_of hr (hne 6 (by omega)) (mul_set_ne_of hr (hne 13 (by omega)) (mul_set_ne_of hr (hne 9 (by omega)) (mul_set_ne_of hr (hne 12 (by omega)) (mul_set_ne_of hr (hne 10 (by omega)) (mul_set_ne_of hr (hne 11 (by omega)) (mul_set_ne_of hr (hne 29 (by omega)) (mul_set_ne_of hr (hne 15 (by omega)) (mul_set_ne_of hr (hne 14 (by omega)) rfl))))))))))))))))))))))))))))
private theorem mul_pres_cal_1 (base : BitVec 64) (g : Vector (BitVec 64) 31) (sp : BitVec 64)
    (fl : Option (BitVec 4)) (V : Bytes) (a b : Limbs4) (reg : Nat) (hr : reg < 31) (h25 : 25 ≤ reg) (h29 : reg < 29) :
    (b0_g_54 base g sp fl V a.d0 a.d1 b.d0 b.d1 b.d2 b.d3 a.d2 a.d3)[reg] = (b0_g_29 base g sp fl V a.d0 a.d1 b.d0 b.d1 b.d2 b.d3 a.d2 a.d3)[reg] := by
  have hne : ∀ d : Nat, d < 25 ∨ d ≥ 29 → reg ≠ d := fun d hd => by omega
  exact (mul_set_ne_of hr (hne 5 (by omega)) (mul_set_ne_of hr (hne 16 (by omega)) (mul_set_ne_of hr (hne 18 (by omega)) (mul_set_ne_of hr (hne 16 (by omega)) (mul_set_ne_of hr (hne 6 (by omega)) (mul_set_ne_of hr (hne 14 (by omega)) (mul_set_ne_of hr (hne 21 (by omega)) (mul_set_ne_of hr (hne 2 (by omega)) (mul_set_ne_of hr (hne 4 (by omega)) (mul_set_ne_of hr (hne 1 (by omega)) (mul_set_ne_of hr (hne 2 (by omega)) (mul_set_ne_of hr (hne 24 (by omega)) (mul_set_ne_of hr (hne 14 (by omega)) (mul_set_ne_of hr (hne 14 (by omega)) (mul_set_ne_of hr (hne 15 (by omega)) (mul_set_ne_of hr (hne 23 (by omega)) (mul_set_ne_of hr (hne 22 (by omega)) (mul_set_ne_of hr (hne 19 (by omega)) (mul_set_ne_of hr (hne 4 (by omega)) (mul_set_ne_of hr (hne 14 (by omega)) (mul_set_ne_of hr (hne 5 (by omega)) (mul_set_ne_of hr (hne 14 (by omega)) (mul_set_ne_of hr (hne 17 (by omega)) (mul_set_ne_of hr (hne 20 (by omega)) (mul_set_ne_of hr (hne 16 (by omega)) (mul_set_ne_of hr (hne 19 (by omega)) rfl))))))))))))))))))))))))))
private theorem mul_pres_cal_2 (base : BitVec 64) (g : Vector (BitVec 64) 31) (sp : BitVec 64)
    (fl : Option (BitVec 4)) (V : Bytes) (a b : Limbs4) (reg : Nat) (hr : reg < 31) (h25 : 25 ≤ reg) (h29 : reg < 29) :
    (b0_g_79 base g sp fl V a.d0 a.d1 b.d0 b.d1 b.d2 b.d3 a.d2 a.d3)[reg] = (b0_g_54 base g sp fl V a.d0 a.d1 b.d0 b.d1 b.d2 b.d3 a.d2 a.d3)[reg] := by
  have hne : ∀ d : Nat, d < 25 ∨ d ≥ 29 → reg ≠ d := fun d hd => by omega
  exact (mul_set_ne_of hr (hne 15 (by omega)) (mul_set_ne_of hr (hne 9 (by omega)) (mul_set_ne_of hr (hne 16 (by omega)) (mul_set_ne_of hr (hne 12 (by omega)) (mul_set_ne_of hr (hne 17 (by omega)) (mul_set_ne_of hr (hne 17 (by omega)) (mul_set_ne_of hr (hne 4 (by omega)) (mul_set_ne_of hr (hne 11 (by omega)) (mul_set_ne_of hr (hne 10 (by omega)) (mul_set_ne_of hr (hne 1 (by omega)) (mul_set_ne_of hr (hne 3 (by omega)) (mul_set_ne_of hr (hne 11 (by omega)) (mul_set_ne_of hr (hne 2 (by omega)) (mul_set_ne_of hr (hne 5 (by omega)) (mul_set_ne_of hr (hne 2 (by omega)) (mul_set_ne_of hr (hne 17 (by omega)) (mul_set_ne_of hr (hne 5 (by omega)) (mul_set_ne_of hr (hne 3 (by omega)) (mul_set_ne_of hr (hne 18 (by omega)) (mul_set_ne_of hr (hne 5 (by omega)) (mul_set_ne_of hr (hne 4 (by omega)) (mul_set_ne_of hr (hne 20 (by omega)) (mul_set_ne_of hr (hne 5 (by omega)) (mul_set_ne_of hr (hne 7 (by omega)) (mul_set_ne_of hr (hne 16 (by omega)) rfl)))))))))))))))))))))))))
private theorem mul_pres_cal_3 (base : BitVec 64) (g : Vector (BitVec 64) 31) (sp : BitVec 64)
    (fl : Option (BitVec 4)) (V : Bytes) (a b : Limbs4) (reg : Nat) (hr : reg < 31) (h25 : 25 ≤ reg) (h29 : reg < 29) :
    (b0_g_104 base g sp fl V a.d0 a.d1 b.d0 b.d1 b.d2 b.d3 a.d2 a.d3)[reg] = (b0_g_79 base g sp fl V a.d0 a.d1 b.d0 b.d1 b.d2 b.d3 a.d2 a.d3)[reg] := by
  have hne : ∀ d : Nat, d < 25 ∨ d ≥ 29 → reg ≠ d := fun d hd => by omega
  exact (mul_set_ne_of hr (hne 13 (by omega)) (mul_set_ne_of hr (hne 12 (by omega)) (mul_set_ne_of hr (hne 16 (by omega)) (mul_set_ne_of hr (hne 10 (by omega)) (mul_set_ne_of hr (hne 2 (by omega)) (mul_set_ne_of hr (hne 9 (by omega)) (mul_set_ne_of hr (hne 13 (by omega)) (mul_set_ne_of hr (hne 1 (by omega)) (mul_set_ne_of hr (hne 8 (by omega)) (mul_set_ne_of hr (hne 12 (by omega)) (mul_set_ne_of hr (hne 16 (by omega)) (mul_set_ne_of hr (hne 15 (by omega)) (mul_set_ne_of hr (hne 9 (by omega)) (mul_set_ne_of hr (hne 2 (by omega)) (mul_set_ne_of hr (hne 1 (by omega)) (mul_set_ne_of hr (hne 10 (by omega)) (mul_set_ne_of hr (hne 1 (by omega)) (mul_set_ne_of hr (hne 18 (by omega)) (mul_set_ne_of hr (hne 12 (by omega)) (mul_set_ne_of hr (hne 1 (by omega)) (mul_set_ne_of hr (hne 17 (by omega)) (mul_set_ne_of hr (hne 15 (by omega)) (mul_set_ne_of hr (hne 17 (by omega)) (mul_set_ne_of hr (hne 15 (by omega)) (mul_set_ne_of hr (hne 10 (by omega)) rfl)))))))))))))))))))))))))
private theorem mul_pres_cal_4 (base : BitVec 64) (g : Vector (BitVec 64) 31) (sp : BitVec 64)
    (fl : Option (BitVec 4)) (V : Bytes) (a b : Limbs4) (reg : Nat) (hr : reg < 31) (h25 : 25 ≤ reg) (h29 : reg < 29) :
    (b0_g_125 base g sp fl V a.d0 a.d1 b.d0 b.d1 b.d2 b.d3 a.d2 a.d3)[reg] = (b0_g_104 base g sp fl V a.d0 a.d1 b.d0 b.d1 b.d2 b.d3 a.d2 a.d3)[reg] := by
  have hne : ∀ d : Nat, d < 25 ∨ d ≥ 29 → reg ≠ d := fun d hd => by omega
  exact (mul_set_ne_of hr (hne 9 (by omega)) (mul_set_ne_of hr (hne 8 (by omega)) (mul_set_ne_of hr (hne 10 (by omega)) (mul_set_ne_of hr (hne 8 (by omega)) (mul_set_ne_of hr (hne 10 (by omega)) (mul_set_ne_of hr (hne 31 (by omega)) (mul_set_ne_of hr (hne 31 (by omega)) (mul_set_ne_of hr (hne 31 (by omega)) (mul_set_ne_of hr (hne 15 (by omega)) (mul_set_ne_of hr (hne 8 (by omega)) (mul_set_ne_of hr (hne 10 (by omega)) (mul_set_ne_of hr (hne 15 (by omega)) (mul_set_ne_of hr (hne 10 (by omega)) (mul_set_ne_of hr (hne 14 (by omega)) (mul_set_ne_of hr (hne 13 (by omega)) (mul_set_ne_of hr (hne 9 (by omega)) (mul_set_ne_of hr (hne 10 (by omega)) (mul_set_ne_of hr (hne 11 (by omega)) (mul_set_ne_of hr (hne 14 (by omega)) (mul_set_ne_of hr (hne 9 (by omega)) rfl))))))))))))))))))))
private theorem mul_pres_x1_39_0 (base : BitVec 64) (g : Vector (BitVec 64) 31) (sp : BitVec 64)
    (fl : Option (BitVec 4)) (V : Bytes) (a b : Limbs4) :
    (b0_g_29 base g sp fl V a.d0 a.d1 b.d0 b.d1 b.d2 b.d3 a.d2 a.d3)[1] = g[1] := (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) rfl))))))))))))))))))))))))))))
private theorem mul_pres_x1_39_1 (base : BitVec 64) (g : Vector (BitVec 64) 31) (sp : BitVec 64)
    (fl : Option (BitVec 4)) (V : Bytes) (a b : Limbs4) :
    (b0_g_39 base g sp fl V a.d0 a.d1 b.d0 b.d1 b.d2 b.d3 a.d2 a.d3)[1] = (b0_g_29 base g sp fl V a.d0 a.d1 b.d0 b.d1 b.d2 b.d3 a.d2 a.d3)[1] := (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) rfl))))))))))

private theorem mul_pres_x0_all (base : BitVec 64) (g : Vector (BitVec 64) 31) (sp : BitVec 64)
    (fl : Option (BitVec 4)) (V : Bytes) (a b : Limbs4) :
    (b0_g_125 base g sp fl V a.d0 a.d1 b.d0 b.d1 b.d2 b.d3 a.d2 a.d3)[0] = g[0] := by
  rw [mul_pres_x0_4]; rw [mul_pres_x0_3]; rw [mul_pres_x0_2]; rw [mul_pres_x0_1]; rw [mul_pres_x0_0];

private theorem mul_pres_x0_122 (base : BitVec 64) (g : Vector (BitVec 64) 31) (sp : BitVec 64)
    (fl : Option (BitVec 4)) (V : Bytes) (a b : Limbs4) :
    (b0_g_122 base g sp fl V a.d0 a.d1 b.d0 b.d1 b.d2 b.d3 a.d2 a.d3)[0] = g[0] := by
  have h := mul_pres_x0_all base g sp fl V a b
  rw [b0_g_125, mul_set_ne (by decide) (by decide : 0 ≠ 9),
    b0_g_124, mul_set_ne (by decide) (by decide : 0 ≠ 8)] at h
  exact h

private theorem mul_pres_cal_all (base : BitVec 64) (g : Vector (BitVec 64) 31) (sp : BitVec 64)
    (fl : Option (BitVec 4)) (V : Bytes) (a b : Limbs4)
    (reg : Nat) (hr : reg < 31) (h25 : 25 ≤ reg) (h29 : reg < 29) :
    (b0_g_125 base g sp fl V a.d0 a.d1 b.d0 b.d1 b.d2 b.d3 a.d2 a.d3)[reg] = g[reg] := by
  rw [mul_pres_cal_4 _ _ _ _ _ _ _ _ hr h25 h29]; rw [mul_pres_cal_3 _ _ _ _ _ _ _ _ hr h25 h29]; rw [mul_pres_cal_2 _ _ _ _ _ _ _ _ hr h25 h29]; rw [mul_pres_cal_1 _ _ _ _ _ _ _ _ hr h25 h29]; rw [mul_pres_cal_0 _ _ _ _ _ _ _ _ hr h25 h29];

private theorem mul_pres_x1_39_all (base : BitVec 64) (g : Vector (BitVec 64) 31) (sp : BitVec 64)
    (fl : Option (BitVec 4)) (V : Bytes) (a b : Limbs4) :
    (b0_g_39 base g sp fl V a.d0 a.d1 b.d0 b.d1 b.d2 b.d3 a.d2 a.d3)[1] = g[1] := by
  rw [mul_pres_x1_39_1]; rw [mul_pres_x1_39_0];

private theorem mul_mod_chain {uVal qLo chi pLo pHi ab : Nat}
    (h5 : uVal % feP = (qLo + chi * feC) % feP)
    (h4 : qLo + chi * 2 ^ 256 = pLo + pHi * feC)
    (h3 : pLo + pHi * 2 ^ 256 = ab) :
    uVal % feP = ab % feP := by
  have hmod_fold : ∀ x y : Nat, (x + y * feC) % feP = (x + y * 2 ^ 256) % feP := by
    intro x y
    rw [← feP_add_feC, Nat.mul_add, Nat.add_comm (y * feP), ← Nat.add_assoc,
      Nat.add_mul_mod_self_right]
  rw [h5, hmod_fold, h4, hmod_fold, h3]

/-- Master algebraic theorem for `CtFeMulBlocks.block0`: the 4 limbs stored to `rPtr`
by steps 122 and 125 satisfy `feNorm u = feMul a b`. -/
private theorem mul_block0_alg (base : BitVec 64) (g : Vector (BitVec 64) 31) (sp : BitVec 64)
    (fl : Option (BitVec 4)) (V : Bytes) (a b : Limbs4) :
    let g122 := b0_g_122 base g sp fl V a.d0 a.d1 b.d0 b.d1 b.d2 b.d3 a.d2 a.d3
    let g125 := b0_g_125 base g sp fl V a.d0 a.d1 b.d0 b.d1 b.d2 b.d3 a.d2 a.d3
    let u : Limbs4 := ⟨g122[8], g122[10], g125[8], g125[9]⟩
    feNorm u = feMul a b := by
  dsimp only
  have h1 := mul_alg_part1 base g sp fl V a b
  have h2 := mul_alg_part2 base g sp fl V a b _ _ _ _ _ _ _ _
    rfl rfl rfl rfl rfl rfl rfl rfl h1.2.2.2.1 h1.2.2.2.2.1 h1.2.2.2.2.2.1 h1.2.2.2.2.2.2.1
    h1.2.2.2.2.2.2.2.1 h1.2.2.2.2.2.2.2.2 h1.1 h1.2.1 h1.2.2.1
  have h3 := mul_alg_part3 base g sp fl V a b _ _ _ _ _ _ _ _ _
    rfl rfl rfl rfl rfl rfl rfl rfl rfl h2.2.2.2.1 h2.2.2.2.2.1 h2.2.2.2.2.2.1 h2.2.2.2.2.2.2
    h2.1 h2.2.1 h2.2.2.1
  rcases h3 with ⟨p4, hp_eq, hp4c, hp5c_h, hp5c_lt, h17_94⟩
  have h4 := mul_alg_part4 base g sp fl V a b _ _ _ _ p4 _ _ _ _ _ _
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl h17_94 hp4c hp5c_h hp5c_lt
  have h5 := mul_alg_part5 base g sp fl V a b _ _ _ _ _ _ _
    rfl rfl rfl rfl rfl rfl rfl h4.2.2.2 h4.2.1 h4.2.2.1
  exact Limbs4.eq_of_val_eq (by rw [feNorm_val, feMul_val]; exact mul_mod_chain h5 h4.1 hp_eq)

/-! ### 5. Main contract for `ct_fe_mul` -/

/-- Entry precondition for `ct_fe_mul(r, a, b)` at `pcAt base 0` (`SP = sp1 + 64#64`). -/
structure MulEntry (E : Env) (rPtr aPtr bPtr sp1 : BitVec 64) (a b : Limbs4)
    (s₀ s : State) : Prop where
  eq : s = s₀
  x0 : s.regs.gpr[0] = rPtr
  x1 : s.regs.gpr[1] = aPtr
  x2 : s.regs.gpr[2] = bPtr
  sp : s.regs.SP_EL0 = sp1 + 64#64
  stk : CalleeFrame.StackBudget E s sp1 64
  aRead : FeReadAccess s aPtr
  bRead : FeReadAccess s bPtr
  rRead : FeReadAccess s rPtr
  rWrite : FeWriteAccess E s rPtr
  ha : FeMemAt s aPtr a
  hb : FeMemAt s bPtr b
  disjSA : ∀ j < 32, ¬ InFoot sp1 64 (aPtr + BitVec.ofNat 64 j)
  disjSB : ∀ j < 32, ¬ InFoot sp1 64 (bPtr + BitVec.ofNat 64 j)
  disjRS : ∀ j < 64, ¬ InFoot rPtr 32 (sp1 + BitVec.ofNat 64 j)

/-- Callee-contract shape for `ct_fe_norm` called from `ct_fe_mul` (64B stack frame),
stated as a genuine `Region.Contract` from `normTarget` to `retPC` (through `ret`). -/
def MulNormCalleeContract (E : Env) (normTarget retPC rPtr sp1 : BitVec 64)
    (x : Limbs4) (s₀ : State) : Prop :=
  Contract E normTarget retPC
    (fun u =>
      u.regs.gpr[0] = rPtr ∧ u.regs.gpr[30] = retPC ∧ u.regs.SP_EL0 = sp1 ∧
      (∀ reg (hr : reg < 31), 25 ≤ reg → reg < 29 → u.regs.gpr[reg] = s₀.regs.gpr[reg]) ∧
      Word64At u sp1 s₀.regs.gpr[29] ∧ Word64At u (sp1 + 8#64) s₀.regs.gpr[30] ∧
      Word64At u (sp1 + 16#64) s₀.regs.gpr[24] ∧ Word64At u (sp1 + 24#64) s₀.regs.gpr[23] ∧
      Word64At u (sp1 + 32#64) s₀.regs.gpr[22] ∧ Word64At u (sp1 + 40#64) s₀.regs.gpr[21] ∧
      Word64At u (sp1 + 48#64) s₀.regs.gpr[20] ∧ Word64At u (sp1 + 56#64) s₀.regs.gpr[19] ∧
      CalleeFrame.StackBudget E u sp1 64 ∧ FeReadAccess u rPtr ∧ FeWriteAccess E u rPtr ∧
      FeMemAt u rPtr x ∧
      (∀ q : BitVec 64, Untagged q → ¬ InFoot rPtr 32 q → ¬ InFoot sp1 64 q →
        el0ReadByte? u q = el0ReadByte? s₀ q))
    (fun t =>
      t.regs.SP_EL0 = sp1 ∧
      (∀ reg (hr : reg < 31), 25 ≤ reg → reg < 29 → t.regs.gpr[reg] = s₀.regs.gpr[reg]) ∧
      Word64At t sp1 s₀.regs.gpr[29] ∧ Word64At t (sp1 + 8#64) s₀.regs.gpr[30] ∧
      Word64At t (sp1 + 16#64) s₀.regs.gpr[24] ∧ Word64At t (sp1 + 24#64) s₀.regs.gpr[23] ∧
      Word64At t (sp1 + 32#64) s₀.regs.gpr[22] ∧ Word64At t (sp1 + 40#64) s₀.regs.gpr[21] ∧
      Word64At t (sp1 + 48#64) s₀.regs.gpr[20] ∧ Word64At t (sp1 + 56#64) s₀.regs.gpr[19] ∧
      CalleeFrame.StackBudget E t sp1 64 ∧ FeReadAccess t rPtr ∧ FeWriteAccess E t rPtr ∧
      FeMemAt t rPtr (feNorm x) ∧
      (∀ q : BitVec 64, Untagged q → ¬ InFoot rPtr 32 q → ¬ InFoot sp1 64 q →
        el0ReadByte? t q = el0ReadByte? s₀ q))

/-- Exit postcondition for `ct_fe_mul(r, a, b)` at `pcAt base 131` (just before `ret`). -/
structure MulExit (E : Env) (rPtr sp1 : BitVec 64) (a b : Limbs4) (s₀ t : State) : Prop where
  sp : t.regs.SP_EL0 = sp1 + 64#64
  callee : ∀ reg (hr : reg < 31), 19 ≤ reg → t.regs.gpr[reg] = s₀.regs.gpr[reg]
  stk : CalleeFrame.StackBudget E t sp1 64
  rRead : FeReadAccess t rPtr
  rWrite : FeWriteAccess E t rPtr
  res : FeMemAt t rPtr (feMul a b)
  memFrame : ∀ q : BitVec 64, Untagged q → ¬ InFoot rPtr 32 q → ¬ InFoot sp1 64 q →
    el0ReadByte? t q = el0ReadByte? s₀ q

/-- Binary-to-math functional correctness contract for `ct_fe_mul` (`0 .. 131`, up to `ret`):
given arbitrary 256-bit `a` at `aPtr`, `b` at `bPtr` (aliasing with `rPtr` allowed, e.g.
`ct_fe_mul(a, a, a)` for `ct_fe_sqr`; 64B stack `[sp1, sp1 + 64)` disjoint from `aPtr`,
`bPtr`, `rPtr`), and an abstract `ct_fe_norm` callee contract at `normTarget`, execution
writes `feMul a b` (canonical!) to `rPtr`, restores `SP` and all callee-saved `x19..x30`,
and preserves all untagged memory outside `rPtr[0..32)` and `[sp1, sp1 + 64)`. -/
theorem ct_fe_mul_contract (E : Env) (good : E.Safe) (hdet : FE.CodeDet E)
    (base normTarget rPtr aPtr bPtr sp1 : BitVec 64) (a b : Limbs4)
    (blWord : BitVec 32) (blImm : BitVec 26) (s₀ : State)
    (hcode : CodeAt E base)
    (hbl : CalleeFrame.BlSite E (pcAt base 126) normTarget blWord blImm)
    (hnorm : ∀ x : Limbs4, feNorm x = feMul a b →
             MulNormCalleeContract E normTarget (pcAt base 127) rPtr sp1 x s₀) :
    Contract E (pcAt base 0) (pcAt base (count - 1))
      (MulEntry E rPtr aPtr bPtr sp1 a b s₀)
      (MulExit E rPtr sp1 a b s₀) := by
  intro s hAt hEnt
  rcases hEnt.eq.symm with rfl
  let g := s₀.regs.gpr
  let V₀ : Bytes := fun q => el0ReadByte? (seeReset s₀) q
  let g122 := b0_g_122 base g (sp1 + 64#64) none V₀ a.d0 a.d1 b.d0 b.d1 b.d2 b.d3 a.d2 a.d3
  let g125 := b0_g_125 base g (sp1 + 64#64) none V₀ a.d0 a.d1 b.d0 b.d1 b.d2 b.d3 a.d2 a.d3
  let uMul : Limbs4 := ⟨g122[8], g122[10], g125[8], g125[9]⟩
  have hfeNorm_eq : feNorm uMul = feMul a b :=
    mul_block0_alg base g (sp1 + 64#64) none V₀ a b
  have hsp1 : b0_sp_1 base g (sp1 + 64#64) none V₀ a.d0 a.d1 b.d0 b.d1 b.d2 b.d3 a.d2 a.d3 = sp1 :=
    mul_stpPre_off sp1
  have hg3_2 : (b0_g_3 base g (sp1 + 64#64) none V₀ a.d0 a.d1 b.d0 b.d1 b.d2 b.d3 a.d2 a.d3)[2] = bPtr :=
    mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) hEnt.x2))
  have hg4_2 : (b0_g_4 base g (sp1 + 64#64) none V₀ a.d0 a.d1 b.d0 b.d1 b.d2 b.d3 a.d2 a.d3)[2] = bPtr :=
    mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) hg3_2)
  have hg39_1 : (b0_g_39 base g (sp1 + 64#64) none V₀ a.d0 a.d1 b.d0 b.d1 b.d2 b.d3 a.d2 a.d3)[1] = aPtr := by
    rw [mul_pres_x1_39_all]; exact hEnt.x1
  have hg122_0 : g122[0] = rPtr := by rw [mul_pres_x0_122]; exact hEnt.x0
  have hg125_0 : g125[0] = rPtr := by rw [mul_pres_x0_all]; exact hEnt.x0
  have hg4_22 : (b0_g_4 base g (sp1 + 64#64) none V₀ a.d0 a.d1 b.d0 b.d1 b.d2 b.d3 a.d2 a.d3)[22] = g[22] :=
    mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) rfl))))
  have hg4_21 : (b0_g_4 base g (sp1 + 64#64) none V₀ a.d0 a.d1 b.d0 b.d1 b.d2 b.d3 a.d2 a.d3)[21] = g[21] :=
    mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) rfl))))
  have hg6_20 : (b0_g_6 base g (sp1 + 64#64) none V₀ a.d0 a.d1 b.d0 b.d1 b.d2 b.d3 a.d2 a.d3)[20] = g[20] :=
    mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) rfl))))))
  have hg6_19 : (b0_g_6 base g (sp1 + 64#64) none V₀ a.d0 a.d1 b.d0 b.d1 b.d2 b.d3 a.d2 a.d3)[19] = g[19] :=
    mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) rfl))))))
  have hg6_24 : (b0_g_6 base g (sp1 + 64#64) none V₀ a.d0 a.d1 b.d0 b.d1 b.d2 b.d3 a.d2 a.d3)[24] = g[24] :=
    mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) rfl))))))
  have hg6_23 : (b0_g_6 base g (sp1 + 64#64) none V₀ a.d0 a.d1 b.d0 b.d1 b.d2 b.d3 a.d2 a.d3)[23] = g[23] :=
    mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) (mul_set_ne_of (by decide) (by decide) rfl))))))
  have haddr4 : baseOf (b0_g_4 base g (sp1 + 64#64) none V₀ a.d0 a.d1 b.d0 b.d1 b.d2 b.d3 a.d2 a.d3)
      (b0_sp_1 base g (sp1 + 64#64) none V₀ a.d0 a.d1 b.d0 b.d1 b.d2 b.d3 a.d2 a.d3) 31#5 +
      StpOffset.offset ⟨1, 4, 21, 31, 22⟩ = sp1 + 32#64 := by
    rw [baseOf, ite_eq_left (by decide), hsp1, show StpOffset.offset ⟨1, 4, 21, 31, 22⟩ = 32#64 by decide]
  have haddr6 : baseOf (b0_g_6 base g (sp1 + 64#64) none V₀ a.d0 a.d1 b.d0 b.d1 b.d2 b.d3 a.d2 a.d3)
      (b0_sp_1 base g (sp1 + 64#64) none V₀ a.d0 a.d1 b.d0 b.d1 b.d2 b.d3 a.d2 a.d3) 31#5 +
      StpOffset.offset ⟨1, 6, 19, 31, 20⟩ = sp1 + 48#64 := by
    rw [baseOf, ite_eq_left (by decide), hsp1, show StpOffset.offset ⟨1, 6, 19, 31, 20⟩ = 48#64 by decide]
  have haddr7 : baseOf (b0_g_6 base g (sp1 + 64#64) none V₀ a.d0 a.d1 b.d0 b.d1 b.d2 b.d3 a.d2 a.d3)
      (b0_sp_1 base g (sp1 + 64#64) none V₀ a.d0 a.d1 b.d0 b.d1 b.d2 b.d3 a.d2 a.d3) 31#5 +
      StpOffset.offset ⟨1, 2, 23, 31, 24⟩ = sp1 + 16#64 := by
    rw [baseOf, ite_eq_left (by decide), hsp1, show StpOffset.offset ⟨1, 2, 23, 31, 24⟩ = 16#64 by decide]
  have haddr122 : baseOf g122
      (b0_sp_1 base g (sp1 + 64#64) none V₀ a.d0 a.d1 b.d0 b.d1 b.d2 b.d3 a.d2 a.d3) 0#5 +
      StpOffset.offset ⟨1, 0, 10, 0, 8⟩ = rPtr := by
    rw [baseOf, ite_eq_right (by decide), mul_rd64G_lt _ 0#5 0 (by decide) (by decide), hg122_0,
      show StpOffset.offset ⟨1, 0, 10, 0, 8⟩ = 0#64 by decide, BitVec.add_zero]
  have haddr125 : baseOf g125
      (b0_sp_1 base g (sp1 + 64#64) none V₀ a.d0 a.d1 b.d0 b.d1 b.d2 b.d3 a.d2 a.d3) 0#5 +
      StpOffset.offset ⟨1, 2, 9, 0, 8⟩ = rPtr + 16#64 := by
    rw [baseOf, ite_eq_right (by decide), mul_rd64G_lt _ 0#5 0 (by decide) (by decide), hg125_0,
      show StpOffset.offset ⟨1, 2, 9, 0, 8⟩ = 16#64 by decide]
  have hNotS_sub : ∀ {q : BitVec 64} {k : Nat}, k < 4 → ¬ InFoot sp1 64 q →
      ¬ InFoot (sp1 + BitVec.ofNat 64 (16 * k)) 16 q := by
    intro q k hk hnot h
    exact hnot (inFoot_sub (by omega : 16 * k + 16 ≤ 64) h)
  have hV1_miss : ∀ {q : BitVec 64}, ¬ InFoot sp1 64 q →
      b0_V_1 base g (sp1 + 64#64) none V₀ a.d0 a.d1 b.d0 b.d1 b.d2 b.d3 a.d2 a.d3 q = V₀ q := by
    intro q hnot; unfold b0_V_1; rw [mul_stpPre_off]
    exact mul_patch_miss (fun ⟨i, hi, heq⟩ => hnot ⟨i, by omega, heq⟩)
  have hV5_miss : ∀ {q : BitVec 64}, ¬ InFoot sp1 64 q →
      b0_V_5 base g (sp1 + 64#64) none V₀ a.d0 a.d1 b.d0 b.d1 b.d2 b.d3 a.d2 a.d3 q = V₀ q := by
    intro q hnot; unfold b0_V_5; rw [haddr4, mul_patch_miss (hNotS_sub (k := 2) (by decide) hnot)]
    exact hV1_miss hnot
  have hV8_miss : ∀ {q : BitVec 64}, ¬ InFoot sp1 64 q →
      b0_V_8 base g (sp1 + 64#64) none V₀ a.d0 a.d1 b.d0 b.d1 b.d2 b.d3 a.d2 a.d3 q = V₀ q := by
    intro q hnot; unfold b0_V_8; rw [haddr7, mul_patch_miss (hNotS_sub (k := 1) (by decide) hnot)]
    unfold b0_V_7; rw [haddr6, mul_patch_miss (hNotS_sub (k := 3) (by decide) hnot)]
    exact hV5_miss hnot
  -- 1. Discharge Block0Ok and run CtFeMulBlocks.block0 (0 .. 126)
  have hOk0 : Block0Ok E s₀ base g (sp1 + 64#64) none V₀ a.d0 a.d1 b.d0 b.d1 b.d2 b.d3 a.d2 a.d3 := {
    hSp_0 := hEnt.stk.alignBits 4 (by decide)
    hWr_0 := by rw [mul_stpPre_off]; exact by simpa using hEnt.stk.write16 (k := 0) (by decide)
    hAl_0 := by rw [mul_stpPre_off]; exact hEnt.stk.alignBot
    hRead_1 := by
      have haddr : baseOf g (b0_sp_1 base g (sp1 + 64#64) none V₀ a.d0 a.d1 b.d0 b.d1 b.d2 b.d3 a.d2 a.d3) 1#5 +
          LdpOffset.offset ⟨1, 0, 15, 1, 14⟩ = aPtr := by
        rw [baseOf, ite_eq_right (by decide), mul_rd64G_lt _ 1#5 1 (by decide) (by decide), hEnt.x1,
          show LdpOffset.offset ⟨1, 0, 15, 1, 14⟩ = 0#64 by decide, BitVec.add_zero]
      rw [haddr]
      exact mul_readOK_pair
        (fun j hj => by rw [hV1_miss (hEnt.disjSA j (by omega))]; change el0ReadByte? (seeReset s₀) _ = _; rw [el0ReadByte_seeReset]; exact hEnt.ha.1 j hj)
        (fun j hj => by
          have ha8 := mul_off_add aPtr 8 j
          rw [ha8, hV1_miss (hEnt.disjSA (8 + j) (by omega)), ← ha8]
          change el0ReadByte? (seeReset s₀) _ = _; rw [el0ReadByte_seeReset]; exact hEnt.ha.2.1 j hj)
        (fun j hj => hEnt.aRead.normal j (by omega))
        (by have := hEnt.aRead.low; omega)
    hRead_3 := by
      have haddr : baseOf (b0_g_3 base g (sp1 + 64#64) none V₀ a.d0 a.d1 b.d0 b.d1 b.d2 b.d3 a.d2 a.d3)
          (b0_sp_1 base g (sp1 + 64#64) none V₀ a.d0 a.d1 b.d0 b.d1 b.d2 b.d3 a.d2 a.d3) 2#5 +
          LdpOffset.offset ⟨1, 0, 10, 2, 11⟩ = bPtr := by
        rw [baseOf, ite_eq_right (by decide), mul_rd64G_lt _ 2#5 2 (by decide) (by decide), hg3_2,
          show LdpOffset.offset ⟨1, 0, 10, 2, 11⟩ = 0#64 by decide, BitVec.add_zero]
      rw [haddr]
      exact mul_readOK_pair
        (fun j hj => by rw [hV1_miss (hEnt.disjSB j (by omega))]; change el0ReadByte? (seeReset s₀) _ = _; rw [el0ReadByte_seeReset]; exact hEnt.hb.1 j hj)
        (fun j hj => by
          have ha8 := mul_off_add bPtr 8 j
          rw [ha8, hV1_miss (hEnt.disjSB (8 + j) (by omega)), ← ha8]
          change el0ReadByte? (seeReset s₀) _ = _; rw [el0ReadByte_seeReset]; exact hEnt.hb.2.1 j hj)
        (fun j hj => hEnt.bRead.normal j (by omega))
        (by have := hEnt.bRead.low; omega)
    hWr_4 := by rw [haddr4]; exact hEnt.stk.writeNormal16 (k := 2) (by decide)
    hAl_4 := by rw [haddr4]; exact mul_isAligned8_of16 hEnt.stk.alignBot 2
    hSp_4 := fun _ => by rw [hsp1]; exact by simpa using hEnt.stk.alignBits 0 (by decide)
    hRead_5 := by
      have haddr : baseOf (b0_g_4 base g (sp1 + 64#64) none V₀ a.d0 a.d1 b.d0 b.d1 b.d2 b.d3 a.d2 a.d3)
          (b0_sp_1 base g (sp1 + 64#64) none V₀ a.d0 a.d1 b.d0 b.d1 b.d2 b.d3 a.d2 a.d3) 2#5 +
          LdpOffset.offset ⟨1, 2, 9, 2, 12⟩ = bPtr + 16#64 := by
        rw [baseOf, ite_eq_right (by decide), mul_rd64G_lt _ 2#5 2 (by decide) (by decide), hg4_2,
          show LdpOffset.offset ⟨1, 2, 9, 2, 12⟩ = 16#64 by decide]
      rw [haddr]
      exact mul_readOK_pair
        (fun j hj => by
          have ha16 := mul_off_add bPtr 16 j
          rw [ha16, hV5_miss (hEnt.disjSB (16 + j) (by omega)), ← ha16]
          change el0ReadByte? (seeReset s₀) _ = _; rw [el0ReadByte_seeReset]; exact hEnt.hb.2.2.1 j hj)
        (fun j hj => by
          have ha24 := mul_off_add2 bPtr 16 8 j
          have ha24' := mul_off_add bPtr 24 j
          rw [ha24, ha24', hV5_miss (hEnt.disjSB (24 + j) (by omega)), ← ha24']
          change el0ReadByte? (seeReset s₀) _ = _; rw [el0ReadByte_seeReset]; exact hEnt.hb.2.2.2 j hj)
        (fun j hj => by rw [mul_off_add bPtr 16 j]; exact hEnt.bRead.normal (16 + j) (by omega))
        (by have := hEnt.bRead.low; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
    hWr_6 := by rw [haddr6]; exact hEnt.stk.writeNormal16 (k := 3) (by decide)
    hAl_6 := by rw [haddr6]; exact mul_isAligned8_of16 hEnt.stk.alignBot 3
    hSp_6 := fun _ => by rw [hsp1]; exact by simpa using hEnt.stk.alignBits 0 (by decide)
    hWr_7 := by rw [haddr7]; exact hEnt.stk.writeNormal16 (k := 1) (by decide)
    hAl_7 := by rw [haddr7]; exact mul_isAligned8_of16 hEnt.stk.alignBot 1
    hSp_7 := fun _ => by rw [hsp1]; exact by simpa using hEnt.stk.alignBits 0 (by decide)
    hRead_39 := by
      have haddr : baseOf (b0_g_39 base g (sp1 + 64#64) none V₀ a.d0 a.d1 b.d0 b.d1 b.d2 b.d3 a.d2 a.d3)
          (b0_sp_1 base g (sp1 + 64#64) none V₀ a.d0 a.d1 b.d0 b.d1 b.d2 b.d3 a.d2 a.d3) 1#5 +
          LdpOffset.offset ⟨1, 2, 15, 1, 23⟩ = aPtr + 16#64 := by
        rw [baseOf, ite_eq_right (by decide), mul_rd64G_lt _ 1#5 1 (by decide) (by decide), hg39_1,
          show LdpOffset.offset ⟨1, 2, 15, 1, 23⟩ = 16#64 by decide]
      rw [haddr]
      exact mul_readOK_pair
        (fun j hj => by
          have ha16 := mul_off_add aPtr 16 j
          rw [ha16, hV8_miss (hEnt.disjSA (16 + j) (by omega)), ← ha16]
          change el0ReadByte? (seeReset s₀) _ = _; rw [el0ReadByte_seeReset]; exact hEnt.ha.2.2.1 j hj)
        (fun j hj => by
          have ha24 := mul_off_add2 aPtr 16 8 j
          have ha24' := mul_off_add aPtr 24 j
          rw [ha24, ha24', hV8_miss (hEnt.disjSA (24 + j) (by omega)), ← ha24']
          change el0ReadByte? (seeReset s₀) _ = _; rw [el0ReadByte_seeReset]; exact hEnt.ha.2.2.2 j hj)
        (fun j hj => by rw [mul_off_add aPtr 16 j]; exact hEnt.aRead.normal (16 + j) (by omega))
        (by have := hEnt.aRead.low; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
    hWr_122 := by rw [haddr122]; exact ⟨⟨by simpa using hEnt.rWrite.w16 0 (by decide), fun q hq => hEnt.rWrite.inW16 (k := 0) (by decide) (by simpa using hq)⟩, fun j hj => hEnt.rRead.normal j (by omega)⟩
    hAl_122 := by rw [haddr122]; exact hEnt.rWrite.align
    hWr_125 := by rw [haddr125]; exact ⟨⟨by simpa using hEnt.rWrite.w16 1 (by decide), fun q hq => hEnt.rWrite.inW16 (k := 1) (by decide) (by simpa using hq)⟩, fun j hj => by rw [mul_off_add rPtr 16 j]; exact hEnt.rRead.normal (16 + j) (by omega)⟩
    hAl_125 := by rw [haddr125]; exact isAligned8_add16 hEnt.rWrite.align 1
  }
  have hStart : atState s₀ g (sp1 + 64#64) none V₀ s₀ :=
    ⟨.refl _, rfl, hEnt.sp, trivial, fun _ _ => rfl⟩
  obtain ⟨n0, s126, hRun0, hAt126, hWalk126, hGpr126, hSp126, _, hView126⟩ :=
    block0 E good hdet s₀ base g (sp1 + 64#64) none V₀ a.d0 a.d1 b.d0 b.d1 b.d2 b.d3 a.d2 a.d3
      hcode hOk0 s₀ hAt hStart
  have hSp126' : s126.regs.SP_EL0 = sp1 := hSp126.trans hsp1
  have hsd : ∀ (gv : Vector (BitVec 64) 31) (r : BitVec 5) (i : Nat) (h : r.toNat = i) (hi : i < 31),
      IsaWitness.Forms.Impl.LdstKit.storeData 64 r (IsaWitness.Release.Export.KitL1.onGpr gv) = gv[i] := by
    intro gv r i h hi
    change (if r.toNat = 31 then 0#64 else gv[r.toNat]?.getD 0) = gv[i]
    subst h; simp [Nat.ne_of_lt hi, hi]
  have hR_disj : ∀ j < 16, ¬ InFoot (rPtr + 16#64) 16 (rPtr + BitVec.ofNat 64 j) := by
    intro j hj ⟨i, hi, heq⟩
    have ha : (rPtr + BitVec.ofNat 64 j).toNat < 2 ^ 55 := by
      have := hEnt.rWrite.low; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    have hb : (rPtr + 16#64 + BitVec.ofNat 64 i).toNat < 2 ^ 55 := by
      have := hEnt.rWrite.low; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    have hn := tagEq_low_toNat ha hb heq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at hn; omega
  have hfe126 : FeMemAt s126 rPtr uMul := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro j hj
      rw [← el0ReadByte_seeReset, hView126 _ (CertiFFI.Card.Rules.Release.Export.KitMem.Untagged.of_lt (by have := hEnt.rWrite.low; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))]
      unfold block0_out; dsimp only; unfold b0_V_126; rw [haddr125, mul_patch_miss (hR_disj j (by omega))]
      unfold b0_V_123; rw [haddr122, mul_patch_hit (by omega) (by decide)]
      rw [hsd _ 8#5 8 (by decide) (by decide), hsd _ 10#5 10 (by decide) (by decide), stpLE_extractLsb_lo _ _ hj]
    · intro j hj
      have ha8 := mul_off_add rPtr 8 j
      rw [← el0ReadByte_seeReset, hView126 _ (CertiFFI.Card.Rules.Release.Export.KitMem.Untagged.of_lt (by rw [ha8]; have := hEnt.rWrite.low; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))]
      unfold block0_out; dsimp only; unfold b0_V_126; rw [haddr125, ha8, mul_patch_miss (hR_disj (8 + j) (by omega))]
      unfold b0_V_123; rw [haddr122, mul_patch_hit (by omega) (by decide)]
      rw [hsd _ 8#5 8 (by decide) (by decide), hsd _ 10#5 10 (by decide) (by decide), stpLE_extractLsb_hi _ _ hj]
    · intro j hj
      rw [← el0ReadByte_seeReset, hView126 _ (CertiFFI.Card.Rules.Release.Export.KitMem.Untagged.of_lt (by have := hEnt.rWrite.low; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))]
      unfold block0_out; dsimp only; unfold b0_V_126; rw [haddr125, mul_patch_hit (by omega) (by decide)]
      rw [hsd _ 8#5 8 (by decide) (by decide), hsd _ 9#5 9 (by decide) (by decide), stpLE_extractLsb_lo _ _ hj]
    · intro j hj
      have ha24 : rPtr + 24#64 + BitVec.ofNat 64 j = rPtr + 16#64 + BitVec.ofNat 64 (8 + j) := by
        rw [mul_off_add rPtr 24 j, mul_off_add rPtr 16 (8 + j), show 16 + (8 + j) = 24 + j by omega]
      rw [← el0ReadByte_seeReset, hView126 _ (CertiFFI.Card.Rules.Release.Export.KitMem.Untagged.of_lt (by have := hEnt.rWrite.low; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))]
      unfold block0_out; dsimp only; unfold b0_V_126; rw [haddr125, ha24, mul_patch_hit (by omega) (by decide)]
      rw [hsd _ 8#5 8 (by decide) (by decide), hsd _ 9#5 9 (by decide) (by decide), stpLE_extractLsb_hi _ _ hj]
  have hS_disj_off : ∀ {k2 off : Nat}, k2 < 4 → off < 64 → (off < 16 * k2 ∨ 16 * k2 + 16 ≤ off) →
      ¬ InFoot (sp1 + BitVec.ofNat 64 (16 * k2)) 16 (sp1 + BitVec.ofNat 64 off) := by
    intro k2 off hk2 hoff hsep ⟨i, hi, heq⟩
    have ha : (sp1 + BitVec.ofNat 64 off).toNat < 2 ^ 55 := by
      have := hEnt.stk.low; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    have hb : (sp1 + BitVec.ofNat 64 (16 * k2) + BitVec.ofNat 64 i).toNat < 2 ^ 55 := by
      have := hEnt.stk.low; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    have hn := tagEq_low_toNat ha hb heq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at hn; omega
  have hS_view126 : ∀ j < 64,
      el0ReadByte? s126 (sp1 + BitVec.ofNat 64 j) =
      b0_V_8 base g (sp1 + 64#64) none V₀ a.d0 a.d1 b.d0 b.d1 b.d2 b.d3 a.d2 a.d3 (sp1 + BitVec.ofNat 64 j) := by
    intro j hj
    rw [← el0ReadByte_seeReset, hView126 _ (CertiFFI.Card.Rules.Release.Export.KitMem.Untagged.of_lt (by have := hEnt.stk.low; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))]
    unfold block0_out; dsimp only; unfold b0_V_126; rw [haddr125]
    rw [mul_patch_miss (fun h => hEnt.disjRS j hj (inFoot_sub (by omega : 16 + 16 ≤ 32) h))]
    unfold b0_V_123; rw [haddr122]
    rw [mul_patch_miss (fun ⟨i, hi, heq⟩ => hEnt.disjRS j hj ⟨i, by omega, heq⟩)]
  have hw29_126 : Word64At s126 sp1 s₀.regs.gpr[29] := fun j hj => by
    rw [hS_view126 j (by omega)]
    unfold b0_V_8; rw [haddr7, mul_patch_miss (hS_disj_off (k2 := 1) (by decide) (by omega) (by omega))]
    unfold b0_V_7; rw [haddr6, mul_patch_miss (hS_disj_off (k2 := 3) (by decide) (by omega) (by omega))]
    unfold b0_V_5; rw [haddr4, mul_patch_miss (hS_disj_off (k2 := 2) (by decide) (by omega) (by omega))]
    unfold b0_V_1; rw [mul_stpPre_off, mul_patch_hit (by omega) (by decide)]
    rw [hsd _ 29#5 29 (by decide) (by decide), hsd _ 30#5 30 (by decide) (by decide), stpLE_extractLsb_lo _ _ hj]
  have hw30_126 : Word64At s126 (sp1 + 8#64) s₀.regs.gpr[30] := fun j hj => by
    rw [mul_off_add sp1 8 j, hS_view126 (8 + j) (by omega)]
    unfold b0_V_8; rw [haddr7, mul_patch_miss (hS_disj_off (k2 := 1) (by decide) (by omega) (by omega))]
    unfold b0_V_7; rw [haddr6, mul_patch_miss (hS_disj_off (k2 := 3) (by decide) (by omega) (by omega))]
    unfold b0_V_5; rw [haddr4, mul_patch_miss (hS_disj_off (k2 := 2) (by decide) (by omega) (by omega))]
    unfold b0_V_1; rw [mul_stpPre_off, mul_patch_hit (by omega) (by decide)]
    rw [hsd _ 29#5 29 (by decide) (by decide), hsd _ 30#5 30 (by decide) (by decide), stpLE_extractLsb_hi _ _ hj]
  have hw24_126 : Word64At s126 (sp1 + 16#64) s₀.regs.gpr[24] := fun j hj => by
    rw [mul_off_add sp1 16 j, hS_view126 (16 + j) (by omega), ← mul_off_add sp1 16 j]
    unfold b0_V_8; rw [haddr7, mul_patch_hit (by omega) (by decide)]
    rw [hsd _ 24#5 24 (by decide) (by decide), hsd _ 23#5 23 (by decide) (by decide), hg6_24, hg6_23, stpLE_extractLsb_lo _ _ hj]
  have hw23_126 : Word64At s126 (sp1 + 24#64) s₀.regs.gpr[23] := fun j hj => by
    have ha : sp1 + 24#64 + BitVec.ofNat 64 j = sp1 + 16#64 + BitVec.ofNat 64 (8 + j) := by
      rw [mul_off_add sp1 24 j, mul_off_add sp1 16 (8 + j), show 16 + (8 + j) = 24 + j by omega]
    rw [mul_off_add sp1 24 j, hS_view126 (24 + j) (by omega), ← mul_off_add sp1 24 j, ha]
    unfold b0_V_8; rw [haddr7, mul_patch_hit (by omega) (by decide)]
    rw [hsd _ 24#5 24 (by decide) (by decide), hsd _ 23#5 23 (by decide) (by decide), hg6_24, hg6_23, stpLE_extractLsb_hi _ _ hj]
  have hw22_126 : Word64At s126 (sp1 + 32#64) s₀.regs.gpr[22] := fun j hj => by
    rw [mul_off_add sp1 32 j, hS_view126 (32 + j) (by omega)]
    unfold b0_V_8; rw [haddr7, mul_patch_miss (hS_disj_off (k2 := 1) (by decide) (by omega) (by omega))]
    unfold b0_V_7; rw [haddr6, mul_patch_miss (hS_disj_off (k2 := 3) (by decide) (by omega) (by omega))]
    rw [← mul_off_add sp1 32 j]
    unfold b0_V_5; rw [haddr4, mul_patch_hit (by omega) (by decide)]
    rw [hsd _ 22#5 22 (by decide) (by decide), hsd _ 21#5 21 (by decide) (by decide), hg4_22, hg4_21, stpLE_extractLsb_lo _ _ hj]
  have hw21_126 : Word64At s126 (sp1 + 40#64) s₀.regs.gpr[21] := fun j hj => by
    have ha : sp1 + 40#64 + BitVec.ofNat 64 j = sp1 + 32#64 + BitVec.ofNat 64 (8 + j) := by
      rw [mul_off_add sp1 40 j, mul_off_add sp1 32 (8 + j), show 32 + (8 + j) = 40 + j by omega]
    rw [mul_off_add sp1 40 j, hS_view126 (40 + j) (by omega)]
    unfold b0_V_8; rw [haddr7, mul_patch_miss (hS_disj_off (k2 := 1) (by decide) (by omega) (by omega))]
    unfold b0_V_7; rw [haddr6, mul_patch_miss (hS_disj_off (k2 := 3) (by decide) (by omega) (by omega))]
    rw [← mul_off_add sp1 40 j, ha]
    unfold b0_V_5; rw [haddr4, mul_patch_hit (by omega) (by decide)]
    rw [hsd _ 22#5 22 (by decide) (by decide), hsd _ 21#5 21 (by decide) (by decide), hg4_22, hg4_21, stpLE_extractLsb_hi _ _ hj]
  have hw20_126 : Word64At s126 (sp1 + 48#64) s₀.regs.gpr[20] := fun j hj => by
    rw [mul_off_add sp1 48 j, hS_view126 (48 + j) (by omega)]
    unfold b0_V_8; rw [haddr7, mul_patch_miss (hS_disj_off (k2 := 1) (by decide) (by omega) (by omega))]
    rw [← mul_off_add sp1 48 j]
    unfold b0_V_7; rw [haddr6, mul_patch_hit (by omega) (by decide)]
    rw [hsd _ 20#5 20 (by decide) (by decide), hsd _ 19#5 19 (by decide) (by decide), hg6_20, hg6_19, stpLE_extractLsb_lo _ _ hj]
  have hw19_126 : Word64At s126 (sp1 + 56#64) s₀.regs.gpr[19] := fun j hj => by
    have ha : sp1 + 56#64 + BitVec.ofNat 64 j = sp1 + 48#64 + BitVec.ofNat 64 (8 + j) := by
      rw [mul_off_add sp1 56 j, mul_off_add sp1 48 (8 + j), show 48 + (8 + j) = 56 + j by omega]
    rw [mul_off_add sp1 56 j, hS_view126 (56 + j) (by omega)]
    unfold b0_V_8; rw [haddr7, mul_patch_miss (hS_disj_off (k2 := 1) (by decide) (by omega) (by omega))]
    rw [← mul_off_add sp1 56 j, ha]
    unfold b0_V_7; rw [haddr6, mul_patch_hit (by omega) (by decide)]
    rw [hsd _ 20#5 20 (by decide) (by decide), hsd _ 19#5 19 (by decide) (by decide), hg6_20, hg6_19, stpLE_extractLsb_hi _ _ hj]
  have hFrame126 : ∀ q : BitVec 64, Untagged q → ¬ InFoot rPtr 32 q → ¬ InFoot sp1 64 q →
      el0ReadByte? s126 q = el0ReadByte? s₀ q := by
    intro q hlo hnotR hnotS
    rw [← el0ReadByte_seeReset, hView126 q hlo]
    unfold block0_out; dsimp only; unfold b0_V_126; rw [haddr125]
    rw [mul_patch_miss (fun h => hnotR (inFoot_sub (by omega : 16 + 16 ≤ 32) h))]
    unfold b0_V_123; rw [haddr122]
    rw [mul_patch_miss (fun ⟨i, hi, heq⟩ => hnotR ⟨i, by omega, heq⟩)]
    rw [hV8_miss hnotS]
    exact el0ReadByte_seeReset _ _
  -- 2. Step bl ct_fe_norm (126 -> 127) via CalleeFrame.compose_bl_call + hnorm
  have hBlContract : Contract E (pcAt base 126) (pcAt base 127)
      (fun u => u = s126)
      (fun t =>
        t.regs.SP_EL0 = sp1 ∧
        (∀ reg (hr : reg < 31), 25 ≤ reg → reg < 29 → t.regs.gpr[reg] = s₀.regs.gpr[reg]) ∧
        Word64At t sp1 s₀.regs.gpr[29] ∧ Word64At t (sp1 + 8#64) s₀.regs.gpr[30] ∧
        Word64At t (sp1 + 16#64) s₀.regs.gpr[24] ∧ Word64At t (sp1 + 24#64) s₀.regs.gpr[23] ∧
        Word64At t (sp1 + 32#64) s₀.regs.gpr[22] ∧ Word64At t (sp1 + 40#64) s₀.regs.gpr[21] ∧
        Word64At t (sp1 + 48#64) s₀.regs.gpr[20] ∧ Word64At t (sp1 + 56#64) s₀.regs.gpr[19] ∧
        CalleeFrame.StackBudget E t sp1 64 ∧ FeReadAccess t rPtr ∧ FeWriteAccess E t rPtr ∧
        FeMemAt t rPtr (feNorm uMul) ∧
        (∀ q : BitVec 64, Untagged q → ¬ InFoot rPtr 32 q → ¬ InFoot sp1 64 q →
          el0ReadByte? t q = el0ReadByte? s₀ q)) := by
    rw [← mul_pcAt_succ base 126]
    refine CalleeFrame.compose_bl_call good hdet hbl ?_ (mul_pcAt_succ base 126 ▸ hnorm uMul hfeNorm_eq) (fun t ht => ht)
    intro u v hpcU hu rv hw _
    rcases hu.symm with rfl
    have hframe : ∀ q : BitVec 64, q.getLsbD 55 = false → el0ReadByte? v q = el0ReadByte? (seeReset s126) q :=
      fun q _ => rv.frame q
    have hlow64 := hEnt.stk.low
    have hlowR := hEnt.rWrite.low
    refine ⟨
      by rw [rv.gpr, Vector.getElem_set]; change s126.regs.gpr[0] = rPtr; rw [hGpr126]; exact hg125_0,
      by rw [rv.gpr, Vector.getElem_set]; simp only [↓reduceIte, hpcU],
      rv.sp.trans hSp126',
      fun reg hreg h25 h29 => by
        rw [rv.gpr, Vector.getElem_set, ite_eq_right (by omega), hGpr126]
        exact mul_pres_cal_all base g (sp1 + 64#64) none V₀ a b reg hreg h25 h29,
      word64At_frame_of_noWrite hframe (by omega) hw29_126,
      word64At_frame_of_noWrite hframe (by simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega) hw30_126,
      word64At_frame_of_noWrite hframe (by simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega) hw24_126,
      word64At_frame_of_noWrite hframe (by simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega) hw23_126,
      word64At_frame_of_noWrite hframe (by simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega) hw22_126,
      word64At_frame_of_noWrite hframe (by simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega) hw21_126,
      word64At_frame_of_noWrite hframe (by simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega) hw20_126,
      word64At_frame_of_noWrite hframe (by simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega) hw19_126,
      (hEnt.stk.carry hWalk126).carry hw,
      (hEnt.rRead.carry hWalk126).carry hw,
      (hEnt.rWrite.carry hWalk126).carry hw,
      ⟨word64At_frame_of_noWrite hframe (by omega) hfe126.1,
       word64At_frame_of_noWrite hframe (by simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega) hfe126.2.1,
       word64At_frame_of_noWrite hframe (by simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega) hfe126.2.2.1,
       word64At_frame_of_noWrite hframe (by simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega) hfe126.2.2.2⟩,
      fun q hlo hnotR hnotS => by rw [rv.frame q, el0ReadByte_seeReset, hFrame126 q hlo hnotR hnotS]⟩
  obtain ⟨n1, s127, hRun1, hAt127, hSp127, hCal127, hw29, hw30, hw24, hw23, hw22, hw21, hw20, hw19, hStk127, hRRead127, hRWrite127, hFe127, hFrame127⟩ :=
    hBlContract s126 hAt126 rfl
  -- 3. Run CtFeMulBlocks.block1 (127 .. 131) from s127
  let V127 : Bytes := fun q => el0ReadByte? (seeReset s127) q
  have hOk1 : Block1Ok E s127 base s127.regs.gpr sp1 none V127
      s₀.regs.gpr[20] s₀.regs.gpr[19] s₀.regs.gpr[22] s₀.regs.gpr[21]
      s₀.regs.gpr[24] s₀.regs.gpr[23] s₀.regs.gpr[29] s₀.regs.gpr[30] := {
    hRead_127 := by
      have haddr : baseOf s127.regs.gpr sp1 31#5 + LdpOffset.offset ⟨1, 6, 19, 31, 20⟩ = sp1 + 48#64 := by
        rw [baseOf, ite_eq_left (by decide), show LdpOffset.offset ⟨1, 6, 19, 31, 20⟩ = 48#64 by decide]
      rw [haddr]
      exact mul_readOK_pair
        (fun j hj => by change el0ReadByte? (seeReset s127) _ = _; rw [el0ReadByte_seeReset]; exact hw20 j hj)
        (fun j hj => by rw [mul_off_add2 sp1 48 8 j]; change el0ReadByte? (seeReset s127) _ = _; rw [el0ReadByte_seeReset]; exact hw19 j hj)
        (fun j hj => by rw [mul_off_add sp1 48 j]; exact hStk127.normal (48 + j) (by omega))
        (by have := hStk127.low; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
    hSp_127 := fun _ => by simpa using hStk127.alignBits 0 (by decide)
    hRead_128 := by
      have haddr : baseOf (b1_g_128 base s127.regs.gpr sp1 none V127 s₀.regs.gpr[20] s₀.regs.gpr[19]
          s₀.regs.gpr[22] s₀.regs.gpr[21] s₀.regs.gpr[24] s₀.regs.gpr[23] s₀.regs.gpr[29] s₀.regs.gpr[30]) sp1 31#5 +
          LdpOffset.offset ⟨1, 4, 21, 31, 22⟩ = sp1 + 32#64 := by
        rw [baseOf, ite_eq_left (by decide), show LdpOffset.offset ⟨1, 4, 21, 31, 22⟩ = 32#64 by decide]
      rw [haddr]
      exact mul_readOK_pair
        (fun j hj => by change el0ReadByte? (seeReset s127) _ = _; rw [el0ReadByte_seeReset]; exact hw22 j hj)
        (fun j hj => by rw [mul_off_add2 sp1 32 8 j]; change el0ReadByte? (seeReset s127) _ = _; rw [el0ReadByte_seeReset]; exact hw21 j hj)
        (fun j hj => by rw [mul_off_add sp1 32 j]; exact hStk127.normal (32 + j) (by omega))
        (by have := hStk127.low; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
    hSp_128 := fun _ => by simpa using hStk127.alignBits 0 (by decide)
    hRead_129 := by
      have haddr : baseOf (b1_g_129 base s127.regs.gpr sp1 none V127 s₀.regs.gpr[20] s₀.regs.gpr[19]
          s₀.regs.gpr[22] s₀.regs.gpr[21] s₀.regs.gpr[24] s₀.regs.gpr[23] s₀.regs.gpr[29] s₀.regs.gpr[30]) sp1 31#5 +
          LdpOffset.offset ⟨1, 2, 23, 31, 24⟩ = sp1 + 16#64 := by
        rw [baseOf, ite_eq_left (by decide), show LdpOffset.offset ⟨1, 2, 23, 31, 24⟩ = 16#64 by decide]
      rw [haddr]
      exact mul_readOK_pair
        (fun j hj => by change el0ReadByte? (seeReset s127) _ = _; rw [el0ReadByte_seeReset]; exact hw24 j hj)
        (fun j hj => by rw [mul_off_add2 sp1 16 8 j]; change el0ReadByte? (seeReset s127) _ = _; rw [el0ReadByte_seeReset]; exact hw23 j hj)
        (fun j hj => by rw [mul_off_add sp1 16 j]; exact hStk127.normal (16 + j) (by omega))
        (by have := hStk127.low; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
    hSp_129 := fun _ => by simpa using hStk127.alignBits 0 (by decide)
    hSp_130 := by simpa using hStk127.alignBits 0 (by decide)
    hRead_130 := mul_readOK_pair
      (fun j hj => by change el0ReadByte? (seeReset s127) _ = _; rw [el0ReadByte_seeReset]; exact hw29 j hj)
      (fun j hj => by change el0ReadByte? (seeReset s127) _ = _; rw [el0ReadByte_seeReset]; exact hw30 j hj)
      (fun j hj => hStk127.normal j (by omega))
      (by have := hStk127.low; omega)
  }
  have hStart127 : atState s127 s127.regs.gpr sp1 none V127 s127 :=
    ⟨.refl _, rfl, hSp127, trivial, fun _ _ => rfl⟩
  obtain ⟨n2, s131, hRun2, hAt131, hWalk131, hGpr131, hSp131, _, hView131⟩ :=
    block1 E good hdet s127 base s127.regs.gpr sp1 none V127
      s₀.regs.gpr[20] s₀.regs.gpr[19] s₀.regs.gpr[22] s₀.regs.gpr[21]
      s₀.regs.gpr[24] s₀.regs.gpr[23] s₀.regs.gpr[29] s₀.regs.gpr[30]
      hcode hOk1 s127 hAt127 hStart127
  -- 4. Compose runs & conclude MulExit
  refine ⟨n0 + n1 + n2, s131, (hRun0.append hRun1).append hRun2, hAt131, ?_⟩
  have hFe127' : FeMemAt s127 rPtr (feMul a b) := hfeNorm_eq ▸ hFe127
  have hViewEq : ∀ q : BitVec 64, Untagged q → el0ReadByte? s131 q = el0ReadByte? s127 q := by
    intro q hlo
    rw [← el0ReadByte_seeReset, hView131 q hlo]
    exact el0ReadByte_seeReset _ _
  have hlowR := hEnt.rWrite.low
  refine {
    sp := hSp131.trans (mul_ldpPost_off sp1)
    callee := fun reg hreg h19 => by
      rw [hGpr131]; unfold block1_out b1_g_131 b1_g_130 b1_g_129 b1_g_128; dsimp only
      by_cases h30 : reg = 30
      · subst h30; rw [mul_set_eq (by decide)]
      · rw [mul_set_ne hreg h30]
        by_cases h29 : reg = 29
        · subst h29; rw [mul_set_eq (by decide)]
        · rw [mul_set_ne hreg h29]
          by_cases h23 : reg = 23
          · subst h23; rw [mul_set_eq (by decide)]
          · rw [mul_set_ne hreg h23]
            by_cases h24 : reg = 24
            · subst h24; rw [mul_set_eq (by decide)]
            · rw [mul_set_ne hreg h24]
              by_cases h21 : reg = 21
              · subst h21; rw [mul_set_eq (by decide)]
              · rw [mul_set_ne hreg h21]
                by_cases h22 : reg = 22
                · subst h22; rw [mul_set_eq (by decide)]
                · rw [mul_set_ne hreg h22]
                  by_cases h19' : reg = 19
                  · subst h19'; rw [mul_set_eq (by decide)]
                  · rw [mul_set_ne hreg h19']
                    by_cases h20 : reg = 20
                    · subst h20; rw [mul_set_eq (by decide)]
                    · rw [mul_set_ne hreg h20]
                      exact hCal127 reg hreg (by omega) (by omega)
    stk := hStk127.carry hWalk131
    rRead := hRRead127.carry hWalk131
    rWrite := hRWrite127.carry hWalk131
    res := ⟨
      fun j hj => by rw [hViewEq _ (CertiFFI.Card.Rules.Release.Export.KitMem.Untagged.of_lt (by simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))]; exact hFe127'.1 j hj,
      fun j hj => by rw [hViewEq _ (CertiFFI.Card.Rules.Release.Export.KitMem.Untagged.of_lt (by simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))]; exact hFe127'.2.1 j hj,
      fun j hj => by rw [hViewEq _ (CertiFFI.Card.Rules.Release.Export.KitMem.Untagged.of_lt (by simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))]; exact hFe127'.2.2.1 j hj,
      fun j hj => by rw [hViewEq _ (CertiFFI.Card.Rules.Release.Export.KitMem.Untagged.of_lt (by simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))]; exact hFe127'.2.2.2 j hj⟩
    memFrame := fun q hlo hnotR hnotS => by
      rw [hViewEq q hlo, hFrame127 q hlo hnotR hnotS]
  }

end CertiFFI.Programs.Signer.Function.CTKernel.FE
end
