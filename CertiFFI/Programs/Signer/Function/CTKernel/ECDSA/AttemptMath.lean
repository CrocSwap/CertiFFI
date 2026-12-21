/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.CTKernel.ECDSA.AttemptStatus
public import CertiFFI.Programs.Signer.Function.CTKernel.ECDSA.VerifyMath

/-! Match the machine scalar computations to the signed arithmetic on successful attempts. -/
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

private theorem mul (a b : Limbs4) : (scMul a b).val = a.val * b.val % scN := by
  simpa only [ScLimbs.toNat_eq_val] using (scMul_spec a b).1

private theorem inv (a : Limbs4) :
    (Scalar.CtScInv.inverse a).val = a.val ^ (scN - 2) % scN := by
  simpa only [ScLimbs.toNat_eq_val] using (Scalar.CtScInv.inverse_spec a).1

theorem numeratorVal (key : be32ToNat d < scN) :
    (numerator d m a).val =
      (be32ToNat m % scN + (feToFp a.x).val % scN * be32ToNat d) % scN := by
  have h := (scAdd_spec (scMul_spec (scFromBytes (encoded a.x)).1 (scFromBytes d).1).2
    (scFromBytes_spec m).2.1).1
  simp only [ScLimbs.toNat_eq_val,mul,V.read_val,V.encoded_val,Nat.mod_eq_of_lt key] at h
  unfold numerator
  rw [h,Nat.mod_add_mod,Nat.add_comm]

theorem rawVal (ok : Success d k m a) :
    (rawS d k m a).val = be32ToNat k ^ (scN - 2) % scN *
      ((be32ToNat m % scN + (feToFp a.x).val % scN * be32ToNat d) % scN) % scN := by
  unfold rawS
  rw [mul,inv,V.read_val,Nat.mod_eq_of_lt ok.nonce.2,numeratorVal ok.key.2]

theorem lowVal (ok : Success d k m a) :
    (lowValue (rawS d k m a)).val =
      if scN / 2 < (rawS d k m a).val then scN - (rawS d k m a).val else (rawS d k m a).val := by
  have ca : ScLimbs.Canonical (rawS d k m a) :=
    (scMul_spec (Scalar.CtScInv.inverse (scFromBytes k).1) (numerator d m a)).2
  have neg := (scNeg_spec ca).1
  simp only [ScLimbs.toNat_eq_val] at neg
  have pos := ok.sig
  have lt : scN - (rawS d k m a).val < scN := by
    have : 0 < scN := by decide +kernel
    omega
  rw [Nat.mod_eq_of_lt lt] at neg
  unfold lowValue highBit
  rw [scCmov_spec,show scH = scN / 2 by decide +kernel]
  by_cases h : scN / 2 < (rawS d k m a).val <;> simp [h,neg]

theorem maskOn (b : BitVec 64) (h : b = 1#64) (x : Limbs4) :
    maskScalar x (0#64 - b) = x := by
  subst b
  cases x
  simp only [maskScalar, BitVec.and_allOnes, show 0#64 - 1#64 = BitVec.allOnes 64 by decide]

end CertiFFI.Programs.Signer.Function.CTKernel.ECDSA.Inner.A
end
