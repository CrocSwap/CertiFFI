/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.CTKernel.ECDSA.AttemptWrites
public import CertiFFI.Programs.Signer.Function.CTKernel.ECDSA.VerifyMath

/-! Compute the recovery identifier from the stored affine point and low-S choice. -/
@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Function.CTKernel.ECDSA.Inner.A
open CertiFFI.Programs.Signer.Function.Card.EcdsaSign
open CertiFFI.Card KernelLayout Walk.OpStep Walk.WordResult
open CertiFFI.Card.Rules.Release.Export
open Gen.CtEcdsaAttemptBlocks
open OSWitness.Machine IsaWitness.Std IsaWitness.Std.Cycle Walk.Region
open IsaWitness.Forms.Impl.Forms
open SHA.Next (moveX)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

open CertiFFI.Math.Limbs4 Scalar.Math Walk.CalleeFrame

variable {E : Env} {s : State} {v t u : StateSnap} {sp : BitVec 64} {base : BitVec 64}

open V (Reads Written writeResult Octets part source)
open CertiFFI.Programs.Signer.Function.Card.EcdsaSign (Bytes)
variable {sc : BitVec 64}

open EC FE CertiFFI.Math.WeierstrassJac
open V (Curve TableView Effect Affine encoded transfer)

variable {d k m : Octets} {i n : Nat} {a : GeVal}

open EC.Secp256k1Table

private theorem parity (z : Limbs4) (h : FeCanonical z) :
    z.d0.setWidth 1 = BitVec.ofNat 1 ((feToFp z).val % 2) := by
  change z.d0.setWidth 1 = BitVec.ofNat 1 ((z.val % secpP) % 2)
  change z.val < feP at h
  rw [secpP_eq_feP,Nat.mod_eq_of_lt h]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth,BitVec.toNat_ofNat]
  unfold Limbs4.val
  omega

private theorem bits (p : BitVec 1) (o hi : Bool) :
    ((((0#64 - 1#64).setWidth 2) &&&
      ((((if o then 1#64 else 0#64).setWidth 1) +++ p) ^^^
        (if hi then 1#64 else 0#64).setWidth 2)).setWidth 8) =
    ((p.toNat ^^^ (if hi then 1 else 0)) + (if o then 2 else 0)).toUInt8.toBitVec := by
  revert p o hi
  decide +kernel

theorem recoveryId (h : At76 s v d k m a t) (ca : GeCanonical a) (good : status t = 1#64) :
    recovery t (a.y.d0.setWidth 32) =
      (((feToFp a.y).val % 2 ^^^ (if scN / 2 < (rawS d k m a).val then 1 else 0)) +
        (if scN ≤ (feToFp a.x).val then 2 else 0)).toUInt8.toBitVec := by
  unfold recovery
  rw [good,h.ov,h.bit,highBit,(scFromBytes_spec _).2.2,V.encoded_val,
    show scH = scN / 2 by decide +kernel]
  simpa only [decide_eq_true_eq,BitVec.setWidth_setWidth_of_le _ (by decide : 1 ≤ 32),
    parity a.y ca.2,BitVec.toNat_ofNat,Nat.mod_mod] using
    bits (a.y.d0.setWidth 1) (decide (scN ≤ (feToFp a.x).val))
      (decide (scN / 2 < (rawS d k m a).val))

end CertiFFI.Programs.Signer.Function.CTKernel.ECDSA.Inner.A
end
