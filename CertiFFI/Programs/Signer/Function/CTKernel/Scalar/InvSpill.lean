/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.CTKernel.Scalar.InvSetup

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

def putPair (V : Bytes) (p a b : W) :=
  patch V p 16 (fun j => (IsaWitness.Release.Export.KitStp.stpLE a b).extractLsb' (8 * j) 8)

def saveLow (V : Bytes) (p : W) (g : Regs) (a : ScLimbs) :=
  putPair (putPair (putPair V (p + 384#64) g[20] g[19]) (p + 352#64) g[29] g[30])
    (p + 96#64) a.d0 a.d1

def savedBytes (V : Bytes) (p : W) (g : Regs) (a : ScLimbs) :=
  putPair (patch (saveLow V p g a) (p + 368#64) 8 (fun j => g[28].extractLsb' (8 * j) 8))
    (p + 112#64) a.d2 a.d3

def Beyond (p : W) (V T : Bytes) :=
  ∀ q, Disjoint64 (p + (-112#64)) 512 q 1 → T q = V q

structure Spill (s : State) (p : W) (V : Bytes) (g : Regs) : Prop where
  fp : ReadOK s V (p + 352#64) 16 (pair16 g[29] g[30])
  x28 : ReadOK s V (p + 368#64) 8 g[28]
  x20 : ReadOK s V (p + 384#64) 16 (pair16 g[20] g[19])

variable {E : Env} {s : State} {p : W} {V T : Bytes} {g : Regs} {a : ScLimbs}

theorem slice {b : W} {i j n m : Nat}
    (h : Disjoint64 (p + (-112#64)) 512 b 32) (hi : 112 + i+n ≤ 512) (hj : j+m ≤ 32) :
    Disjoint64 (p + BitVec.ofNat 64 i) n (b + BitVec.ofNat 64 j) m := by
  have e := subDisj h hi hj
  rwa [show p + (-112#64) + BitVec.ofNat 64 (112 + i) = p + BitVec.ofNat 64 i by bv_omega] at e

theorem readHigh {b : W} (h : Disjoint64 (p + (-112#64)) 512 b 32) (r : Reads s V b a) :
    ReadOK s (saveLow V p g a) (b + 16#64) 16 (pair16 a.d2 a.d3) := by
  unfold saveLow putPair
  exact readOK_patch_disjoint (readOK_patch_disjoint (readOK_patch_disjoint r.hi
    (slice (i := 384) (j := 16) h (by decide) (by decide)))
    (slice (i := 352) (j := 16) h (by decide) (by decide)))
    (slice (i := 96) (j := 16) h (by decide) (by decide))

theorem byteWindow {q : W} {i n : Nat} (h : Disjoint64 (p + (-112#64)) 512 q 1)
    (hi : 112 + i+n ≤ 512) : Disjoint64 (p + BitVec.ofNat 64 i) n q 1 := by
  have e := byteDisj h hi
  rwa [show p + (-112#64) + BitVec.ofNat 64 (112 + i) = p + BitVec.ofNat 64 i by bv_omega] at e

theorem savedBeyond : Beyond p V (savedBytes V p g a) := by
  intro q h
  unfold savedBytes saveLow putPair
  rw [patch_eq_of_disj (byteWindow (i := 112) (n := 16) h (by decide)),
      patch_eq_of_disj (byteWindow (i := 368) (n := 8) h (by decide)),
      patch_eq_of_disj (byteWindow (i := 96) (n := 16) h (by decide)),
      patch_eq_of_disj (byteWindow (i := 352) (n := 16) h (by decide)),
      patch_eq_of_disj (byteWindow (i := 384) (n := 16) h (by decide))]

theorem Beyond.combine (h : Beyond p V T) {U : Bytes} (ht : Stable p T U) : Beyond p V U :=
  fun q hq => (ht q (fun j hj => Nat.le_trans (by decide) (hq j hj))).trans (h q hq)

theorem liftSpill {i n : Nat} (hi : 352 ≤ i) (hj : i+n ≤ 400)
    {v : BitVec (n * 8)} (h : Stable p V T)
    (r : ReadOK s V (p + BitVec.ofNat 64 i) n v) : ReadOK s T (p + BitVec.ofNat 64 i) n v := by
  apply readOK_of_agree r
  intro j h₁
  apply h
  intro k h₂
  bv_omega

theorem Spill.carry (h : Spill s p V g) (ht : Stable p V T) : Spill s p T g :=
  ⟨liftSpill (i := 352) (by decide) (by decide) ht h.fp,
   liftSpill (i := 368) (by decide) (by decide) ht h.x28,
   liftSpill (i := 384) (by decide) (by decide) ht h.x20⟩

private theorem read8 {q v : W} (w : WriteNormalOK E s q 16) :
    ReadOK s (patch V q 8 (fun j => v.extractLsb' (8 * j) 8)) q 8 v where
  bytes := fun j hj => by
    unfold patch
    have hz : (q + BitVec.ofNat 64 j - q).toNat = j := by bv_omega
    simp only [hz, hj, ↓reduceIte]
  normal := fun j hj => w.normal j (by omega)
  low := Nat.le_trans (Nat.add_le_add_left (by decide : 8 ≤ 16) _) w.access.low

theorem savedReads (h : Budget E s p) :
    Spill s p (savedBytes V p g a) g ∧ Reads s (savedBytes V p g a) (slot p 3) a := by
  have b := own h
  have w352 := b.writeNormal16 (k := 22) (by decide)
  have w368 := b.writeNormal16 (k := 23) (by decide)
  have w384 := b.writeNormal16 (k := 24) (by decide)
  have w96 := b.writeNormal16 (k := 6) (by decide)
  have w112 := b.writeNormal16 (k := 7) (by decide)
  have eq : slot p 3 + 16#64 = p + 112#64 := by unfold slot; bv_omega
  unfold savedBytes saveLow putPair
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩⟩
  · exact readOK_patch_disjoint (readOK_patch_disjoint (readOK_patch_disjoint (readOK_patch_stp16 w352.normal w352.access.low)
      (separate (i := 96) (j := 352) (n := 16) (m := 16) (by decide) (by decide) (by decide)))
      (separate (i := 368) (j := 352) (n := 8) (m := 16) (by decide) (by decide) (by decide)))
      (separate (i := 112) (j := 352) (n := 16) (m := 16) (by decide) (by decide) (by decide))
  · exact readOK_patch_disjoint (read8 w368)
      (separate (i := 112) (j := 368) (n := 16) (m := 8) (by decide) (by decide) (by decide))
  · exact readOK_patch_disjoint (readOK_patch_disjoint (readOK_patch_disjoint (readOK_patch_disjoint (readOK_patch_stp16 w384.normal w384.access.low)
      (separate (i := 352) (j := 384) (n := 16) (m := 16) (by decide) (by decide) (by decide)))
      (separate (i := 96) (j := 384) (n := 16) (m := 16) (by decide) (by decide) (by decide)))
      (separate (i := 368) (j := 384) (n := 8) (m := 16) (by decide) (by decide) (by decide)))
      (separate (i := 112) (j := 384) (n := 16) (m := 16) (by decide) (by decide) (by decide))
  · exact readOK_patch_disjoint (readOK_patch_disjoint (readOK_patch_stp16 w96.normal w96.access.low)
      (separate (i := 368) (j := 96) (n := 8) (m := 16) (by decide) (by decide) (by decide)))
      (separate (i := 112) (j := 96) (n := 16) (m := 16) (by decide) (by decide) (by decide))
  · rw [eq]
    exact readOK_patch_stp16 w112.normal w112.access.low

end CertiFFI.Programs.Signer.Function.CTKernel.Scalar.CtScInv
end
