/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.CTKernel.ECDSA.AttemptId
public import CertiFFI.Programs.Signer.Function.CTKernel.ECDSA.VerifyKey

/-! Identify the successful attempt payload with the signed secp256k1 statement. -/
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

def response (t : StateSnap) (d k m : Octets) (a : GeVal) : Bytes 66 :=
  packet ((status t).setWidth 8)
    (scToBytes (maskScalar (scFromBytes (encoded a.x)).1 (0#64 - status t)))
    (scToBytes (maskScalar (lowValue (rawS d k m a)) (0#64 - status t)))
    (recovery t (a.y.d0.setWidth 32))

private theorem tagOf (tag : BitVec 8) (r x : Octets) (recov : BitVec 8) :
    ((packet tag r x recov).val.get! 0).toBitVec = tag := by
  rw [show (packet tag r x recov).val.get! 0 = byte (packet tag r x recov) 0 from byte_get _ 0]
  unfold byte packet
  dsimp only
  rw [ByteArray.getElem_append_left (by change 0 < 1; decide)]
  rfl

theorem inputVal (b : Bytes 32) : be32ToNat (input b) = Drbg.decode b := by
  rw [← SHA.Reduction.decode_vector]
  have h : input b = SHA.Reduction.octets b := by
    apply Vector.ext
    intro i hi
    simp [input,part,SHA.Reduction.octets]
  rw [h]
  rfl

theorem responsePayload (h : At76 s v d k m a t) (ca : GeCanonical a)
    (tag : (response t d k m a).val.get! 0 = 1) :
    Success d k m a ∧
    (payload65Of66 (response t d k m a)).val =
      let r := (feToFp a.x).val % scN
      let x := (rawS d k m a).val
      let high := scN / 2 < x
      let recov := ((feToFp a.y).val % 2 ^^^ (if high then 1 else 0)) +
        (if scN ≤ (feToFp a.x).val then 2 else 0)
      ((Drbg.encode r).val ++ (Drbg.encode (if high then scN - x else x)).val).push recov.toUInt8 := by
  unfold response at tag ⊢
  have bit := congrArg UInt8.toBitVec tag
  rw [tagOf] at bit
  obtain ⟨ok,one⟩ := success h bit
  have small : (lowValue (rawS d k m a)).val < scN := by
    have bound := boundOfCanonical
      (scMul_spec (Scalar.CtScInv.inverse (scFromBytes k).1) (numerator d m a)).2
    change (rawS d k m a).val < scN at bound
    have := ok.sig
    rw [lowVal ok]
    split <;> omega
  refine ⟨ok,?_⟩
  rw [payload,maskOn _ one,maskOn _ one,packScalar _ (boundOfCanonical
    (scFromBytes_spec (encoded a.x)).2.1),packScalar _ small,V.read_val,V.encoded_val,
    lowVal ok,recoveryId h ca one]

variable (hp : Secp.CoprimeP) (cl : Secp.Closed hp) (ha : Secp.Assoc hp)
  (hs : Secp.VerifyKeySound hp cl ha)

theorem valid {c : Call} {nonce : Bytes 32}
    (es : c.es = Secp.spec hp cl ha hs) (ca : GeCanonical a)
    (pt : a.toAffPt = Secp.embed (smul (Secp.M hp cl ha)
      (scFromBytes (input nonce)).1.val Secp.G))
    (h : At76 s v (input c.a.sk) (input nonce) (input c.a.msg) a t)
    (tag : (response t (input c.a.sk) (input nonce) (input c.a.msg) a).val.get! 0 = 1) :
    c.es.attemptValid c.a.ctx c.a.sk c.a.msg nonce
      (payload65Of66 (response t (input c.a.sk) (input nonce) (input c.a.msg) a)) := by
  obtain ⟨ok,pay⟩ := responsePayload h ca tag
  rw [V.read_val,Nat.mod_eq_of_lt ok.nonce.2] at pt
  have hn : Secp.n = scN := by decide +kernel
  simp only [es,Secp.spec,Secp.attemptValid,← inputVal,hn]
  refine ⟨ok.key.1,ok.key.2,ok.nonce.1,ok.nonce.2,feToFp a.x,feToFp a.y,
    pt.symm.trans ok.point,ok.r,?_,?_⟩
  · exact (rawVal ok) ▸ ok.sig
  · rw [rawVal ok] at pay
    exact pay

end CertiFFI.Programs.Signer.Function.CTKernel.ECDSA.Inner.A
end
