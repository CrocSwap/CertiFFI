/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.CTKernel.ECDSA.VerifyMath

/-! The machine bit is the verification predicate for the supplied curve carrier. -/
@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Function.CTKernel.ECDSA.Inner.V
open CertiFFI.Programs.Signer.Function.Card.EcdsaSign
open CertiFFI.Math.Limbs4 Scalar.Math EC CertiFFI.Math.WeierstrassJac FE
set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 800000


variable {α : Type} [FieldLaw Fp]

def total (curve : Curve α) (k z r s : Nat) : α :=
  let m := curve.law
  let q := smul m (k % scN) curve.G
  let w := (s % scN) ^ (scN - 2) % scN
  m.add (smul m (z % scN * w % scN) curve.G) (smul m (r % scN * w % scN) q)

def matchX (p : AffPt Fp) (r : Nat) : Bool :=
  match p with
  | .inf => false
  | .pt x _ => x.val % scN == r

def formula (curve : Curve α) (d : Input) :=
  let k := be32ToNat d.key
  let z := be32ToNat d.msg
  let r := be32ToNat d.r
  let s := be32ToNat d.s
  valid k r s && matchX (curve.embed (total curve k z r s)) r

omit [FieldLaw Fp] in
private theorem mul_val (a b : Limbs4) :
    (scMul a b).val = a.val * b.val % scN := by
  simpa only [ScLimbs.toNat_eq_val] using (scMul_spec a b).1

omit [FieldLaw Fp] in
private theorem inv_val (a : Limbs4) :
    (Scalar.CtScInv.inverse a).val = a.val ^ (scN - 2) % scN := by
  simpa only [ScLimbs.toNat_eq_val] using (Scalar.CtScInv.inverse_spec a).1

theorem sum_eq {d : Input} {a : Values} (c : Computes d a) (curve : Curve α) :
    curve.sum a = total curve (be32ToNat d.key) (be32ToNat d.msg)
      (be32ToNat d.r) (be32ToNat d.s) := by
  simp only [Curve.sum,Curve.left,Curve.right,Curve.pub,total,← c.left,← c.right,
    mul_val,← c.inv,inv_val,← c.key,← c.msg,← c.r,← c.snd,read_val]

omit [FieldLaw Fp] in
private theorem finiteBit (i : BitVec 64) :
    1#64 &&& (1#64 - i) = if (i &&& 1#64) == 1#64 then 0#64 else 1#64 := by
  rw [BitVec.and_comm]
  simp only [beq_iff_eq,← BitVec.toNat_inj]
  split <;>
    simp only [BitVec.toNat_and,BitVec.toNat_sub,BitVec.toNat_ofNat,Nat.reducePow,Nat.reduceMod,Nat.and_one_is_mod] at * <;>
    omega

omit [FieldLaw Fp] in
private theorem test (k r s z : Nat) (x : GeVal) :
    flag (valid k r s) &&& ((if z = r % scN then 1#64 else 0#64) &&& (1#64 - x.inf)) =
      flag (valid k r s && (if (x.inf &&& 1#64) == 1#64 then false else z == r)) := by
  cases h : valid k r s with
  | false => simp [flag]
  | true =>
    have hr : r < scN := by
      simp only [valid,canonical,Bool.and_eq_true,decide_eq_true_eq] at h
      exact h.1.1.2.2
    rw [Nat.mod_eq_of_lt hr]
    by_cases eq : z = r
    · rw [ite_eq_left eq,finiteBit]
      cases hi : (x.inf &&& 1#64 == 1#64) <;> simp [flag,eq]
    · simp [eq,flag]

theorem result {d : Input} {a : Values} (c : Computes d a) (curve : Curve α)
    (x : GeVal) (eq : x.toAffPt = curve.embed (curve.sum a)) :
    a.flag &&& ((if (scFromBytes (encoded x.x)).1.val = a.r.val then 1#64 else 0#64) &&&
      (1#64 - x.inf)) = flag (formula curve d) := by
  unfold formula
  dsimp only
  rw [← sum_eq c curve,← eq,← c.valid,valid_eq,← c.r,read_val,read_val,encoded_val,test]
  unfold GeVal.toAffPt
  split <;> rfl

end CertiFFI.Programs.Signer.Function.CTKernel.ECDSA.Inner.V
end
