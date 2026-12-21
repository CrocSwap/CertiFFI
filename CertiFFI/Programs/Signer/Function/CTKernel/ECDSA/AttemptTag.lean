/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.CTKernel.ECDSA.AttemptReach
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

def GoodNonce (hp : Secp.CoprimeP) (cl : Secp.Closed hp) (ha : Secp.Assoc hp)
    (sk nonce msg : Bytes 32) : Prop :=
  ∀ a : GeVal, GeCanonical a →
    a.toAffPt = Secp.embed (smul (Secp.M hp cl ha) (scFromBytes (input nonce)).1.val Secp.G) →
    Success (input sk) (input nonce) (input msg) a

private theorem reducedNZ (x : Octets) (h : 0 < be32ToNat x ∧ be32ToNat x < scN) :
    1#64 - (scFromBytes x).2 = 1#64 ∧ nonzero (scFromBytes x).1 = 1#64 := by
  rw [(scFromBytes_spec x).2.2,ite_eq_right (Nat.not_le.mpr h.2)]
  unfold nonzero
  rw [V.read_val,Nat.mod_eq_of_lt h.2,ite_eq_right (Nat.ne_of_gt h.1)]
  decide

private theorem finiteMask (a : GeVal)
    (h : a.toAffPt = .pt (feToFp a.x) (feToFp a.y)) :
    (1#64 - a.inf) &&& 1#64 = 1#64 := by
  have low : a.inf.setWidth 1 = 0#1 := by
    rw [BitVec.setWidth_one]
    unfold GeVal.toAffPt at h
    rw [BitVec.and_one_eq_setWidth_ofBool_getLsbD] at h
    cases b : a.inf.getLsbD 0
    · rfl
    · rw [b] at h
      contradiction
  rw [BitVec.and_one_eq_setWidth_ofBool_getLsbD,← BitVec.setWidth_one]
  have bit : (1#64 - a.inf).setWidth 1 = 1#1 := by bv_omega
  rw [bit]
  rfl

theorem statusOne (h : At76 s v d k m a t) (ok : Success d k m a) : status t = 1#64 := by
  have dr := reducedNZ d ok.key
  have kr := reducedNZ k ok.nonce
  have r : nonzero (scFromBytes (encoded a.x)).1 = 1#64 := by
    unfold nonzero
    rw [V.read_val,V.encoded_val,ite_eq_right (Nat.ne_of_gt ok.r)]
    rfl
  have sn : nonzero (rawS d k m a) = 1#64 := by
    unfold nonzero
    rw [ite_eq_right (Nat.ne_of_gt ok.sig)]
    rfl
  unfold status
  rw [h.kRange,h.dRange,h.dNZ,h.kNZ,h.finite,h.rNZ,h.nz,dr.1,dr.2,kr.1,kr.2,r,sn,
    finiteMask a ok.point]
  rfl
private theorem packetHead (tag : BitVec 8) (r x : Octets) (recov : BitVec 8) :
    ((packet tag r x recov).val.get! 0).toBitVec = tag := by
  rw [show (packet tag r x recov).val.get! 0 = byte (packet tag r x recov) 0 from byte_get _ 0]
  unfold byte packet
  dsimp only
  rw [ByteArray.getElem_append_left (by change 0 < 1; decide)]
  rfl

theorem responseOne (h : At76 s v d k m a t) (ok : Success d k m a) :
    (response t d k m a).val.get! 0 = 1 := by
  apply UInt8.toBitVec_inj.mp
  unfold response
  rw [packetHead,statusOne h ok]
  rfl

theorem goodNonceOfPoint {hp : Secp.CoprimeP} {cl : Secp.Closed hp} {ha : Secp.Assoc hp}
    {sk nonce msg : Bytes 32} {x y : Fp}
    (key : 0 < Drbg.decode sk ∧ Drbg.decode sk < Secp.n)
    (kn : 0 < Drbg.decode nonce ∧ Drbg.decode nonce < Secp.n)
    (pt : Secp.embed (smul (Secp.M hp cl ha) (Drbg.decode nonce) Secp.G) = .pt x y)
    (r : 0 < x.val % Secp.n)
    (sig : 0 < Drbg.decode nonce ^ (Secp.n - 2) % Secp.n *
      ((Drbg.decode msg % Secp.n + x.val % Secp.n * Drbg.decode sk) % Secp.n) % Secp.n) :
    GoodNonce hp cl ha sk nonce msg := by
  intro a _ eq
  have hn : Secp.n = scN := by decide +kernel
  simp only [hn,← inputVal] at key kn pt r sig
  rw [V.read_val, Nat.mod_eq_of_lt kn.2, pt] at eq
  have finite : a.toAffPt = .pt (feToFp a.x) (feToFp a.y) := by
    unfold GeVal.toAffPt at eq ⊢
    split at eq
    · cases eq
    · rename_i h
      rw [ite_eq_right h]
  rw [finite] at eq
  cases eq
  refine ⟨key,kn,finite,r,?_⟩
  have mul := (scMul_spec (Scalar.CtScInv.inverse (scFromBytes (input nonce)).1)
    (numerator (input sk) (input msg) a)).1
  have inv := (Scalar.CtScInv.inverse_spec (scFromBytes (input nonce)).1).1
  simp only [ScLimbs.toNat_eq_val] at mul inv
  unfold rawS
  rw [mul,inv,V.read_val,Nat.mod_eq_of_lt kn.2,numeratorVal key.2]
  exact sig

end CertiFFI.Programs.Signer.Function.CTKernel.ECDSA.Inner.A
end
