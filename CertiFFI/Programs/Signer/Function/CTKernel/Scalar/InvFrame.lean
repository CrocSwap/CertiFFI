/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.CTKernel.Scalar.CtScSqrN
public import CertiFFI.Programs.Signer.Function.CTKernel.Gen.CtScInvBlocks

open IsaWitness.Release.Export.SvebM1b (pair16)
@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Function.CTKernel.Scalar.CtScInv
open CertiFFI.Programs.Signer.Function.CTKernel.Gen.CtScInvBlocks
open CertiFFI.Programs.Signer.Function.CTKernel.Scalar.SnapEval
open CertiFFI.Programs.Signer.Function.CTKernel.Scalar.SimStep
open CertiFFI.Programs.Signer.Function.CTKernel.Scalar.Math
open CertiFFI.Programs.Signer.Function.CTKernel.Scalar.CtScMul (Disjoint64 patchLimbs4 patchStack48 ct_sc_mul_ret_contract)
open CertiFFI.Programs.Signer.Function.CTKernel.Scalar.CtScSqrN
open CertiFFI.Math.Limbs4
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep
open CertiFFI.Card.Rules.Release.Export
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView
open IsaWitness.Forms.Impl IsaWitness.Forms.Impl.Forms
open SvebM1b
set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 4000000

abbrev Regs := Vector (BitVec 64) 31
abbrev W := BitVec 64

/-- Slots are numbered in address order, starting at the post-prologue SP. -/
def slot (p : W) (i : Nat) := p + BitVec.ofNat 64 (32  *  i)

structure Reads (s : State) (V : Bytes) (p : W) (a : Limbs4) : Prop where
  lo : ReadOK s V p 16 (pair16 a.d0 a.d1)
  hi : ReadOK s V (p + 16#64) 16 (pair16 a.d2 a.d3)

structure Output (E : Env) (s : State) (p : W) : Prop where
  lo : WriteNormalOK E s p 16
  al : Mem.Store.isAligned p 8 = true
  hi : WriteNormalOK E s (p + 16#64) 16
  ah : Mem.Store.isAligned (p + 16#64) 8 = true

abbrev Budget (E : Env) (s : State) (p : W) :=
  CalleeFrame.StackBudget E s (p + (-112#64)) 512

variable {E : Env} {s : State} {p : W} {V U : Bytes}

theorem own (h : Budget E s p) : CalleeFrame.StackBudget E s p 400 := by
  have b := h.sub 7 400 (by decide)
  rwa [show p + (-112#64) + BitVec.ofNat 64 (16 * 7) = p by bv_omega] at b

theorem scratch (h : Budget E s p) : SqrNStackOK E s p := by
  apply SqrNStackOK.ofBudget
  have b := h.sub 0 112 (by decide)
  rwa [BitVec.add_zero] at b

theorem slotOut (h : Budget E s p) {i : Nat} (hi : i < 11) : Output E s (slot p i) := by
  have b := own h
  have l := b.writeNormal16 (k := 2 * i) (by omega)
  have r := b.writeNormal16 (k := 2 * i+1) (by omega)
  have a := b.align8_at (4 * i)
  have c := b.align8_at (4 * i+2)
  have e : slot p i + 16#64 = p + BitVec.ofNat 64 (32 * i+16) := by unfold slot; bv_omega
  rw [show 16 * (2 * i) = 32 * i by omega] at l
  rw [show 8 * (4 * i) = 32 * i by omega] at a
  rw [show 16 * (2 * i+1) = 32 * i+16 by omega, ← e] at r
  rw [show 8 * (4 * i+2) = 32 * i+16 by omega, ← e] at c
  exact ⟨l,a,r,c⟩

theorem separate {i j n m : Nat} (hi : i+n ≤ 512) (hj : j+m ≤ 512)
    (hd : i+n ≤ j ∨ j+m ≤ i) :
    Disjoint64 (p + BitVec.ofNat 64 i) n (p + BitVec.ofNat 64 j) m := by
  intro k hk
  bv_omega

theorem subDisj {a b : W} {n m i j l r : Nat}
    (h : Disjoint64 a n b m) (hi : i+l ≤ n) (hj : j+r ≤ m) :
    Disjoint64 (a + BitVec.ofNat 64 i) l (b + BitVec.ofNat 64 j) r := by
  intro k hk
  have := h (j+k) (by omega)
  bv_omega

theorem revDisj {a b : W} {n m : Nat} (h : Disjoint64 a n b m) : Disjoint64 b m a n := by
  intro k hk
  apply Nat.le_of_not_lt
  intro hlt
  have := h (a + BitVec.ofNat 64 k - b).toNat hlt
  rw [BitVec.ofNat_toNat] at this
  bv_omega

theorem below {i : Nat} (hi : i < 11) : Disjoint64 (p + (-112#64)) 112 (slot p i) 32 := by
  intro j hj
  unfold slot
  bv_omega

theorem patchRead {a : Limbs4} (h : Output E s p) :
    Reads s (patchLimbs4 V p a) p a := by
  refine ⟨readOK_patch_disjoint (readOK_patch_stp16 h.lo.normal h.lo.access.low) ?_,
    readOK_patch_stp16 h.hi.normal h.hi.access.low⟩
  intro j hj
  bv_omega

/-- The saved registers at offsets 352..399 and all bytes beyond the budget survive. -/
def Stable (p : W) (U V : Bytes) :=
  ∀ q, Disjoint64 (p + (-112#64)) 464 q 1 → V q = U q

def Outside (p : W) (U V : Bytes) :=
  ∀ q, Disjoint64 (p + (-112#64)) 112 q 1 → V q = U q

theorem byteDisj {a q : W} {n i m : Nat}
    (h : Disjoint64 a n q 1) (hi : i+m ≤ n) :
    Disjoint64 (a + BitVec.ofNat 64 i) m q 1 := by
  simpa only [BitVec.add_zero] using subDisj h hi (show 0+1 ≤ 1 by decide)

theorem stableStep {T : Bytes} {i : Nat} (hi : i < 11) (a : Limbs4)
    (h : Stable p U V) (ht : Outside p V T) :
    Stable p U (patchLimbs4 T (slot p i) a) := by
  intro q hq
  have d := byteDisj hq (show (112+32 * i)+16 ≤ 464 by omega)
  have f := byteDisj hq (show (128+32 * i)+16 ≤ 464 by omega)
  rw [show p + (-112#64) + BitVec.ofNat 64 (112+32 * i) = slot p i by unfold slot; bv_omega] at d
  rw [show p + (-112#64) + BitVec.ofNat 64 (128+32 * i) = slot p i + 16#64 by unfold slot; bv_omega] at f
  unfold patchLimbs4
  rw [patch_eq_of_disj f, patch_eq_of_disj d, ht q (fun j hj => Nat.le_trans (by decide) (hq j hj)), h q hq]

theorem carryRead {b : W} {m : Nat} {v : BitVec (m * 8)} (ht : Outside p V U)
    (h : ReadOK s V b m v) (hd : Disjoint64 (p + (-112#64)) 112 b m) : ReadOK s U b m v := by
  apply readOK_of_agree h
  intro j hj
  apply ht
  intro k hk
  have : k = 0 := by omega
  subst k
  rw [BitVec.add_zero]
  exact hd j hj

theorem keepSlot {i j : Nat} (hi : i < 11) (hj : j < 11) (hne : i ≠ j)
    {a b : Limbs4} (ht : Outside p V U) (h : Reads s V (slot p j) b) :
    Reads s (patchLimbs4 U (slot p i) a) (slot p j) b := by
  have d := separate (p := p) (show 32 * i+32 ≤ 512 by omega) (show 32 * j+32 ≤ 512 by omega) (by omega)
  have f := below (p := p) hj
  have x := show 0+16 ≤ 32 by decide
  have y := show 16+16 ≤ 32 by decide
  have z := show 0+112 ≤ 112 by decide
  have d00 := subDisj d x x
  have d01 := subDisj d x y
  have d10 := subDisj d y x
  have d11 := subDisj d y y
  have f0 := subDisj f z x
  have f1 := subDisj f z y
  simp only [BitVec.add_zero] at d00 d01 d10 f0 f1
  exact ⟨readOK_patch_disjoint (readOK_patch_disjoint (carryRead ht h.lo f0) d00) d10,
    readOK_patch_disjoint (readOK_patch_disjoint (carryRead ht h.hi f1) d01) d11⟩

end CertiFFI.Programs.Signer.Function.CTKernel.Scalar.CtScInv
end
