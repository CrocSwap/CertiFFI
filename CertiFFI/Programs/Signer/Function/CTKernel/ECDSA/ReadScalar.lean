/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.CTKernel.Scalar.CtScFromBytes
public import CertiFFI.Programs.Signer.Function.CTKernel.Scalar.Call

/-! Lift a byte buffer to the two actual LDP reads at a scalar import. -/
open IsaWitness.Release.Export.SvebM1b (pair16)
@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Function.CTKernel.ECDSA
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep
open CertiFFI.Card.Rules.Release.Export
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView
open Scalar.CtScFromBytes Scalar.Math SvebM1b
set_option autoImplicit false
set_option maxHeartbeats 800000

private theorem joinNat {m n : Nat} (x : BitVec m) (y : BitVec n) :
    (x +++ y).toNat = x.toNat * 2^n + y.toNat := by
  rw [BitVec.toNat_append, ← Nat.shiftLeft_add_eq_or_of_lt y.isLt, Nat.shiftLeft_eq]

private theorem byteOfWord (a b c d e f g h : BitVec 8) (i : Nat) (hi : i < 8) :
    (le64 a b c d e f g h).extractLsb' (8 * i) 8 = (#[a,b,c,d,e,f,g,h])[i]'hi := by
  have eq : le64 a b c d e f g h = (h +++ (g +++ (f +++ (e +++ (d +++ (c +++ (b +++ a))))))) := by
    apply BitVec.eq_of_toNat_eq
    rw [le64_toNat]
    simp only [joinNat]
    omega
  rw [eq]
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
  rcases this with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp only [BitVec.getLsbD_extractLsb',BitVec.getLsbD_append] <;>
    simp (disch := omega) only [ite_eq_left, ite_eq_right, decide_eq_true hj, Bool.true_and] <;> congr 1 <;> omega

private theorem pairLow (a b : BitVec 64) (i : Nat) (hi : i < 8) :
    (pair16 a b).extractLsb' (8 * i) 8 = a.extractLsb' (8 * i) 8 := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  simp only [pair16, BitVec.getLsbD_extractLsb', BitVec.getLsbD_cast, BitVec.getLsbD_append,
    ite_eq_left (show 8 * i+j < 64 by omega)]

private theorem pairHigh (a b : BitVec 64) (i : Nat) (hi : i < 8) :
    (pair16 a b).extractLsb' (8 * (8 + i)) 8 = b.extractLsb' (8 * i) 8 := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  simp only [pair16, BitVec.getLsbD_extractLsb', BitVec.getLsbD_cast, BitVec.getLsbD_append,
    ite_eq_right (show ¬ 8 * (8 + i)+j < 64 by omega),show 8 * (8 + i)+j-64 = 8 * i+j by omega]

def scalarWord (bs : Vector (BitVec 8) 32) (o : Nat) (ho : o + 8 ≤ 32) :=
  le64 (bs[o]'(by omega)) (bs[o+1]'(by omega)) (bs[o+2]'(by omega)) (bs[o+3]'(by omega))
    (bs[o+4]'(by omega)) (bs[o+5]'(by omega)) (bs[o+6]'(by omega)) (bs[o+7]'(by omega))

private theorem scalarWordByte (bs : Vector (BitVec 8) 32) (o : Nat) (ho : o + 8 ≤ 32)
    (i : Nat) (hi : i < 8) :
    (scalarWord bs o ho).extractLsb' (8 * i) 8 = bs[o + i]'(by omega) := by
  unfold scalarWord
  rw [byteOfWord _ _ _ _ _ _ _ _ _ hi]
  have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
  rcases this with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl

structure ScalarBuffer (s : State) (V : Bytes) (p : BitVec 64) (bs : Vector (BitVec 8) 32) : Prop where
  bytes : ∀ i (hi : i < 32), V (p + BitVec.ofNat 64 i) = some bs[i]
  normal : ∀ i < 32, IsaWitness.Release.Export.ReadReadyView.NormalLeaf (seeReset s) (p + BitVec.ofNat 64 i)
  low : p.toNat + 32 ≤ 2^55

theorem ScalarBuffer.pair {s : State} {V : Bytes} {p : BitVec 64} {bs : Vector (BitVec 8) 32}
    (buf : ScalarBuffer s V p bs) (o : Nat) (ho : o + 16 ≤ 32) :
    ReadOK s V (p + BitVec.ofNat 64 o) 16
      (pair16 (scalarWord bs o (by omega)) (scalarWord bs (o+8) (by omega))) := by
  constructor
  · intro j hj
    rw [BitVec.add_assoc,← BitVec.ofNat_add,buf.bytes _ (by omega)]
    by_cases h : j < 8
    · rw [pairLow _ _ j h,scalarWordByte _ _ _ _ h]
    · obtain ⟨i,hi,rfl⟩ : ∃ i < 8, j = 8 + i := ⟨j-8,by omega,by omega⟩
      rw [pairHigh _ _ i hi,scalarWordByte _ _ _ _ hi]
      simp only [Nat.add_assoc]
  · intro j hj
    rw [BitVec.add_assoc,← BitVec.ofNat_add]
    exact buf.normal _ (by omega)
  · have := buf.low
    rw [BitVec.toNat_add,BitVec.toNat_ofNat]
    omega

open Gen.CtScFromBytesBlocks in
theorem importScalar {E : Env} (good : E.Safe) (det : CodeDet E.code)
    {base pc r p : BitVec 64} {s : State} (v : StateSnap) (bs : Vector (BitVec 8) 32)
    (code : CodeAt E base)
    (site : ∃ w i, CalleeFrame.BlSite E pc (pcAt base 0) w i)
    (ret : CalleeFrame.RetSite E (pcAt base 40) (pc + 4#64))
    (h0 : v.g[0] = r) (h1 : v.g[1] = p)
    (src : ScalarBuffer s v.V p bs)
    (lo : WriteNormalOK E s r 16) (al : Mem.Store.isAligned r 8 = true)
    (hi : WriteNormalOK E s (r + 16#64) 16) (ah : Mem.Store.isAligned (r + 16#64) 8 = true) :
    ∃ u : StateSnap, Contract E pc (pc + 4#64) (atSnap s v) (atSnap s u) ∧
      u.g[0] = (scFromBytes bs).2 ∧ u.sp = v.sp ∧
      u.V = patchLimbs4 v.V r (scFromBytes bs).1 ∧
      (∀ i (hi : i < 30), 19 ≤ i → u.g[i]'(by omega) = v.g[i]'(by omega)) := by
  obtain ⟨w,i,bl⟩ := site
  let g := v.g.setIfInBounds 30 (pc + 4#64)
  have g0 : g[0] = r := by simp [g,h0]
  have g1 : g[1] = p := by simp [g,h1]
  obtain ⟨out,fl,ov,saved,body⟩ := ct_sc_from_bytes_contract E good det s base code
    g v.sp none v.V r p bs g0 g1 (by simpa [scalarWord] using (src.pair 0 (by decide))) (src.pair 16 (by decide)) lo al hi ah
  have lr : out[30] = pc + 4#64 := by rw [saved 30 (by decide) (by decide)]; simp [g]
  have full := Scalar.retSnap good det body ret lr
  refine ⟨⟨out,v.sp,none,patchLimbs4 v.V r (scFromBytes bs).1⟩,
    Scalar.callSnap good det bl rfl full,ov,rfl,rfl,?_⟩
  intro j hj lower
  change out[j]'(by omega) = _
  rw [saved j (by omega) lower]
  simp [g,show 30 ≠ j by omega]

end CertiFFI.Programs.Signer.Function.CTKernel.ECDSA
end
