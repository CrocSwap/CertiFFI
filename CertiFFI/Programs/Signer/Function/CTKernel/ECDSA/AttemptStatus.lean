/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.CTKernel.ECDSA.AttemptRun
public import CertiFFI.Programs.Signer.Function.CTKernel.ECDSA.VerifyMath

/-! Recover the successful attempt conditions from the low bit of the stored tag. -/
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

private theorem lowAnd (a b : BitVec 64) :
    (a &&& b).setWidth 1 = 1#1 ↔ a.setWidth 1 = 1#1 ∧ b.setWidth 1 = 1#1 := by
  rw [BitVec.setWidth_and]
  generalize a.setWidth 1 = x
  generalize b.setWidth 1 = z
  revert x z
  decide

private theorem nz (x : Limbs4) (h : (nonzero x).setWidth 1 = 1#1) : 0 < x.val := by
  apply Classical.byContradiction
  intro h'
  simp [nonzero,Nat.eq_zero_of_not_pos h'] at h

private theorem range (d : Octets)
    (h : (1#64 - (scFromBytes d).2).setWidth 1 = 1#1)
    (n : (nonzero (scFromBytes d).1).setWidth 1 = 1#1) :
    0 < be32ToNat d ∧ be32ToNat d < scN := by
  rw [(scFromBytes_spec d).2.2] at h
  have lt : be32ToNat d < scN := by
    apply Classical.byContradiction
    intro hh
    simp [Nat.le_of_not_lt hh] at h
  have pos := nz _ n
  rw [V.read_val,Nat.mod_eq_of_lt lt] at pos
  exact ⟨pos,lt⟩

private theorem finite (a : GeVal) (h : (1#64 - a.inf).setWidth 1 = 1#1) :
    a.toAffPt = .pt (feToFp a.x) (feToFp a.y) := by
  unfold GeVal.toAffPt
  apply ite_eq_right
  intro e
  have bit := congrArg (BitVec.setWidth 1) (eq_of_beq e)
  have val := ((lowAnd a.inf 1#64).mp bit).1
  bv_omega

structure Success (d k m : Octets) (a : GeVal) : Prop where
  key : 0 < be32ToNat d ∧ be32ToNat d < scN
  nonce : 0 < be32ToNat k ∧ be32ToNat k < scN
  point : a.toAffPt = .pt (feToFp a.x) (feToFp a.y)
  r : 0 < (feToFp a.x).val % scN
  sig : 0 < (rawS d k m a).val

theorem success (h : At76 s v d k m a t) (tag : (status t).setWidth 8 = 1#8) :
    Success d k m a ∧ status t = 1#64 := by
  have bit := congrArg (BitVec.setWidth 1) tag
  simp at bit
  change (status t).setWidth 1 = 1#1 at bit
  unfold status at bit
  simp only [lowAnd,h.kRange,h.dRange,h.dNZ,h.kNZ,h.finite,h.rNZ,h.nz] at bit
  obtain ⟨⟨⟨kr,dr⟩,dn,kn⟩,⟨fin,rn⟩,sn⟩ := bit
  have rp := nz _ rn
  rw [V.read_val,V.encoded_val] at rp
  have nk := range k kr kn
  refine ⟨⟨range d dr dn,nk,finite a fin,rp,nz _ sn⟩,?_⟩
  have hi : (status t).toNat ≤ 1 := by
    unfold status
    rw [h.kRange,(scFromBytes_spec k).2.2,ite_eq_right (Nat.not_le.mpr nk.2)]
    simp only [BitVec.toNat_and]
    exact Nat.le_trans Nat.and_le_left (Nat.le_trans
      Nat.and_le_left Nat.and_le_left)
  apply BitVec.eq_of_toNat_eq
  have eq := congrArg BitVec.toNat tag
  rw [BitVec.toNat_setWidth] at eq
  simp at eq ⊢
  omega

end CertiFFI.Programs.Signer.Function.CTKernel.ECDSA.Inner.A
end
