/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.CTKernel.ECDSA.VerifyImports

/-! Memory effects of two paired stores in the verifier stack. -/
@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Function.CTKernel.ECDSA.Inner.V
open CertiFFI.Programs.Signer.Function.Card.EcdsaSign
open CertiFFI.Card KernelLayout Walk.OpStep Walk.WordResult
open CertiFFI.Card.Rules.Release.Export
open Gen.CtEcdsaVerifyKeyBlocks
open OSWitness.Machine IsaWitness.Std IsaWitness.Std.Cycle Walk.Region
open IsaWitness.Forms.Impl.Forms
open SHA.Next (moveX)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

open CertiFFI.Math.Limbs4 Scalar.Math Walk.CalleeFrame

variable {E : Env} {s : State} {sp q : BitVec 64} {v w : Walk.Bytes}
  {a : Limbs4} {i k n : Nat}

def Same (v w : Walk.Bytes) (p : BitVec 64) (n : Nat) :=
  ∀ j, j < n → w (p + BitVec.ofNat 64 j) = v (p + BitVec.ofNat 64 j)

theorem transfer {d : BitVec (n*8)} (h : ReadOK s v sp n d) (eq : Same v w sp n) :
    ReadOK s w sp n d :=
  ⟨fun j hj => (eq j hj).trans (h.bytes j hj),h.normal,h.low⟩

theorem Reads.move (h : Reads s v sp a) (eq : Same v w sp 32) :
    Reads s w sp a := by
  refine ⟨transfer h.lo (fun j hj => eq j (by omega)),transfer h.hi ?_⟩
  intro j hj
  rw [BitVec.add_assoc,← BitVec.ofNat_add]
  exact eq _ (by omega)

theorem pairHere (stack : ByteBudget E s sp 496) (i : Nat) (fit : i+16 ≤ 496)
    (v : Walk.Bytes) (a b : BitVec 64) :
    ReadOK s (putPair v (sp + BitVec.ofNat 64 i) a b) (sp + BitVec.ofNat 64 i) 16
      (IsaWitness.Release.Export.SvebM1b.pair16 a b) := by
  constructor
  · intro j hj
    unfold putPair Walk.patch
    rw [show sp + BitVec.ofNat 64 i + BitVec.ofNat 64 j - (sp + BitVec.ofNat 64 i) =
      BitVec.ofNat 64 j by bv_omega,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : j < 2^64),
      ite_eq_left hj]
    rfl
  · intro j hj
    rw [BitVec.add_assoc,← BitVec.ofNat_add]
    exact stack.normal _ (by omega)
  · have := stack.low
    rw [BitVec.toNat_add,BitVec.toNat_ofNat]
    omega

theorem offPair (a b : BitVec 64) (h : 16 ≤ (q-sp).toNat) :
    putPair v sp a b q = v q := by
  exact ite_eq_right (Nat.not_lt.mpr h)

theorem pairSeparate (v : Walk.Bytes) (sp a b : BitVec 64) (i k : Nat)
    (hi : i+16 ≤ 496) (hk : k+16 ≤ 496) (sep : i+16 ≤ k ∨ k+16 ≤ i) :
    Same v (putPair v (sp + BitVec.ofNat 64 k) a b) (sp + BitVec.ofNat 64 i) 16 := by
  intro j hj
  apply offPair
  rw [show sp + BitVec.ofNat 64 i + BitVec.ofNat 64 j - (sp + BitVec.ofNat 64 k) =
      BitVec.ofNat 64 (i+j) - BitVec.ofNat 64 k by rw [BitVec.ofNat_add]; bv_omega,
    BitVec.toNat_sub,BitVec.toNat_ofNat,BitVec.toNat_ofNat]
  omega

theorem putHere (stack : ByteBudget E s sp 496) (i : Nat) (fit : i+32 ≤ 496)
    (v : Walk.Bytes) (x : Limbs4) :
    Reads s (put v (sp + BitVec.ofNat 64 i) x) (sp + BitVec.ofNat 64 i) x := by
  constructor
  · refine transfer (pairHere stack i (by omega) v x.d0 x.d1) ?_
    intro j hj
    apply offPair
    rw [show sp + BitVec.ofNat 64 i + BitVec.ofNat 64 j - (sp + BitVec.ofNat 64 i + 16#64) =
      BitVec.ofNat 64 j - 16#64 by bv_omega,BitVec.toNat_sub,BitVec.toNat_ofNat]
    simp only [BitVec.toNat_ofNat]
    omega
  · unfold put
    rw [BitVec.add_assoc,← BitVec.ofNat_add]
    exact pairHere stack (i+16) (by omega) _ _ _

theorem offPut (a : Limbs4) (h : 32 ≤ (q-sp).toNat) :
    put v sp a q = v q := by
  unfold put
  rw [offPair _ _ (q := q) (sp := sp + 16#64),offPair _ _ (by omega)]
  rw [show q - (sp + 16#64) = (q-sp) - 16#64 by bv_omega,BitVec.toNat_sub]
  have := (q-sp).isLt
  simp only [BitVec.toNat_ofNat]
  omega

theorem putOther (v : Walk.Bytes) (sp : BitVec 64) (x : Limbs4)
    (k i n : Nat) (fit : k+32 ≤ 496) (endAt : i+n ≤ 496)
    (sep : i+n ≤ k ∨ k+32 ≤ i) :
    Same v (put v (sp + BitVec.ofNat 64 k) x) (sp + BitVec.ofNat 64 i) n := by
  intro j hj
  apply offPut
  rw [show sp + BitVec.ofNat 64 i + BitVec.ofNat 64 j - (sp + BitVec.ofNat 64 k) =
      BitVec.ofNat 64 (i+j) - BitVec.ofNat 64 k by rw [BitVec.ofNat_add]; bv_omega,
    BitVec.toNat_sub,BitVec.toNat_ofNat,BitVec.toNat_ofNat]
  omega

theorem outside (h : beyond sp q) (k n : Nat) (fit : k+n ≤ 496) :
    n ≤ (q - (sp - 496#64 + BitVec.ofNat 64 k)).toNat := by
  unfold beyond at h
  rw [show q - (sp - 496#64 + BitVec.ofNat 64 k) =
    (q - (sp - 3808#64)) - BitVec.ofNat 64 (3312+k) by rw [BitVec.ofNat_add]; bv_omega,
    BitVec.toNat_sub,BitVec.toNat_ofNat]
  have := (q - (sp - 3808#64)).isLt
  omega

theorem Saves.move {r : Vector (BitVec 64) 31} (h : Saves s v sp r)
    (eq : Same v w (sp + 432#64) 64) : Saves s w sp r := by
  have sub (k : Nat) (fit : k+16 ≤ 64) : Same v w (sp + BitVec.ofNat 64 (432+k)) 16 := by
    intro j hj
    rw [BitVec.ofNat_add,← BitVec.add_assoc,BitVec.add_assoc (sp + _),← BitVec.ofNat_add]
    exact eq _ (by omega)
  exact ⟨transfer h.fp (sub 0 (by decide)),transfer h.high (sub 16 (by decide)),
    transfer h.mid (sub 32 (by decide)),transfer h.low (sub 48 (by decide))⟩

end CertiFFI.Programs.Signer.Function.CTKernel.ECDSA.Inner.V
end
