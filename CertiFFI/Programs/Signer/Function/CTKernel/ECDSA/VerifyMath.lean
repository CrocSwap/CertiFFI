/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.CTKernel.ECDSA.VerifyMiddle

/-! Big-endian field export followed by scalar import, and the three validity checks. -/
@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Function.CTKernel.ECDSA.Inner.V
open CertiFFI.Programs.Signer.Function.Card.EcdsaSign
open EC.Secp256k1Table
open CertiFFI.Math.Limbs4 Scalar.Math EC CertiFFI.Math.WeierstrassJac FE
set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 800000


private theorem byteLimb (w : BitVec 64) (i : Nat) :
    BitVec.setWidth 8 (w >>> (8 * (7 - i))) = be64Byte w i := by
  apply BitVec.eq_of_toNat_eq
  simp [be64Byte, Nat.shiftRight_eq_div_pow]

private theorem roundTrip (x : Limbs4) :
    scFromBytesRaw (Vector.ofFn (fun i : Fin 32 => toBytes4 x i.val)) = x := by
  simp only [scFromBytesRaw,Vector.getElem_ofFn,toBytes4,byteLimb]
  change Limbs4.mk
    (be64 (be64Byte x.d0 0) (be64Byte x.d0 1) (be64Byte x.d0 2) (be64Byte x.d0 3) (be64Byte x.d0 4) (be64Byte x.d0 5) (be64Byte x.d0 6) (be64Byte x.d0 7))
    (be64 (be64Byte x.d1 0) (be64Byte x.d1 1) (be64Byte x.d1 2) (be64Byte x.d1 3) (be64Byte x.d1 4) (be64Byte x.d1 5) (be64Byte x.d1 6) (be64Byte x.d1 7))
    (be64 (be64Byte x.d2 0) (be64Byte x.d2 1) (be64Byte x.d2 2) (be64Byte x.d2 3) (be64Byte x.d2 4) (be64Byte x.d2 5) (be64Byte x.d2 6) (be64Byte x.d2 7))
    (be64 (be64Byte x.d3 0) (be64Byte x.d3 1) (be64Byte x.d3 2) (be64Byte x.d3 3) (be64Byte x.d3 4) (be64Byte x.d3 5) (be64Byte x.d3 6) (be64Byte x.d3 7))
    = x
  rw [be64_be64Bytes,be64_be64Bytes,be64_be64Bytes,be64_be64Bytes]

theorem encoded_val (x : Limbs4) : be32ToNat (encoded x) = (feToFp x).val := by
  rw [← scFromBytes_raw_toNat, ScLimbs.toNat_eq_val]
  change (scFromBytesRaw (Vector.ofFn (fun i : Fin 32 => toBytes4 (feNorm x) i.val))).val =
    x.val % secpP
  rw [roundTrip,feNorm_val,secpP_eq_feP]

theorem read_val (bs : Octets) :
    (scFromBytes bs).1.val = be32ToNat bs % scN := by
  rw [← ScLimbs.toNat_eq_val]
  exact (scFromBytes_spec bs).1

def flag (b : Bool) := if b then 1#64 else 0#64

def canonical (n : Nat) := decide (0 < n ∧ n < scN)

def valid (k r s : Nat) :=
  canonical k && canonical r && canonical s && decide (s ≤ scN / 2)

private theorem flags (b c : Bool) : flag b &&& flag c = flag (b && c) := by
  cases b <;> cases c <;> decide

private theorem checkScalar (n : Nat) :
    (1#64 - (if scN ≤ n then 1#64 else 0#64)) &&&
    (1#64 - (if n % scN = 0 then 1#64 else 0#64)) = flag (canonical n) := by
  by_cases h : n < scN
  · rw [Nat.mod_eq_of_lt h]
    by_cases z : n = 0
    · subst n; decide +kernel
    · simp [flag,canonical,h,z,Nat.not_le.mpr h,Nat.pos_of_ne_zero z]
  · simp [flag,canonical,h,Nat.le_of_not_lt h]

private theorem checkLow (n : Nat) :
    flag (canonical n) &&& (1#64 - (if n % scN > scH then 1#64 else 0#64)) =
    flag (canonical n && decide (n ≤ scN / 2)) := by
  by_cases h : n < scN
  · rw [Nat.mod_eq_of_lt h, show scH = scN / 2 by decide +kernel]
    by_cases lo : n ≤ scN / 2
    · simp [lo,Nat.not_lt.mpr lo,flag]
      split <;> decide
    · simp [lo,Nat.lt_of_not_le lo,flag]
  · simp [flag,canonical,h]

theorem valid_eq (d : Input) :
    d.valid = flag (valid (be32ToNat d.key) (be32ToNat d.r) (be32ToNat d.s)) := by
  unfold Input.valid
  rw [BitVec.and_comm (1#64 - (if (scFromBytes d.key).1.val = 0 then 1#64 else 0#64))]
  simp only [read_val,(scFromBytes_spec _).2.2,checkScalar,checkLow,flags,valid,Bool.and_assoc]

end CertiFFI.Programs.Signer.Function.CTKernel.ECDSA.Inner.V
end
