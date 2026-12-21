/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.CTKernel.EC.TableBridge
public import CertiFFI.Programs.Signer.Function.Card.EcdsaSign.Drbg

/-! D3012 proposed mathematical premise heads. No machine state. -/
@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Function.CTKernel.ECDSA.Secp
open CertiFFI.Math.WeierstrassJac EC EC.Secp256k1Table
open CertiFFI.Programs.Signer.Function.Card.EcdsaSign
open CertiFFI.Programs.Signer.Spec.Secp256k1
set_option autoImplicit false

def CoprimeP : Prop :=
  ∀ a : Nat, 0 < a → a < secpP → Nat.gcd a secpP = 1

def FermatP : Prop :=
  ∀ x : Nat, x % FE.feP ≠ 0 → x ^ (FE.feP - 1) % FE.feP = 1

def OnCurve : AffPt Fp → Prop
  | .inf => True
  | .pt x y => y.val ^ 2 % secpP = (x.val ^ 3 + 7) % secpP

abbrev Point := {p : AffPt Fp // OnCurve p}
def embed (p : Point) := p.val
def plus (hp : CoprimeP) := @affAdd Fp (fpFieldLaw hp)

def Closed (hp : CoprimeP) : Prop :=
  ∀ a b : Point, OnCurve (plus hp (embed a) (embed b))

def Assoc (hp : CoprimeP) : Prop :=
  ∀ a b c : Point,
    plus hp (plus hp (embed a) (embed b)) (embed c) =
    plus hp (embed a) (plus hp (embed b) (embed c))

-- The carrier implementation belongs to isc-callee. These definitions show
-- exactly how the proposed hypotheses supply the two EC joins.
def M (hp : CoprimeP) (cl : Closed hp) (ha : Assoc hp) : AddMonoidLaw Point where
  zero := ⟨.inf,trivial⟩
  add a b := ⟨_,cl a b⟩
  add_zero := by rintro ⟨p,h⟩; cases p <;> rfl
  zero_add := by intro a; rfl
  add_assoc := fun a b c => Subtype.ext (ha a b c)

def G : Point := ⟨(ctGTableGeVal 1).toAffPt, by
  change secpGy ^ 2 % secpP = (secpGx ^ 3 + 7) % secpP
  decide +kernel⟩

/-- The accepted coprimality premise instantiates the field used by the EC contracts. -/
theorem compat (hp : CoprimeP) : FpCompat (fpFieldLaw hp) :=
  fpFieldLaw_compat hp

theorem hzero (hp : CoprimeP) (cl : Closed hp) (ha : Assoc hp) :
    embed (M hp cl ha).zero = .inf := rfl

theorem hadd (hp : CoprimeP) (cl : Closed hp) (ha : Assoc hp) (a b : Point) :
    embed ((M hp cl ha).add a b) = @affAdd Fp (fpFieldLaw hp) (embed a) (embed b) := rfl

theorem hG : embed G = (ctGTableGeVal 1).toAffPt := rfl

theorem embed_injective {a b : Point} (h : embed a = embed b) : a = b :=
  Subtype.ext h

end CertiFFI.Programs.Signer.Function.CTKernel.ECDSA.Secp
end
