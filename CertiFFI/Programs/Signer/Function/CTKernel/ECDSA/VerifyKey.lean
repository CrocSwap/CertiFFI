/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.CTKernel.ECDSA.VerifyProof
public import CertiFFI.Programs.Signer.Function.CTKernel.ECDSA.Secp
public import CertiFFI.Programs.Signer.Function.CTKernel.SHA.Reduction

/-! Instantiate the carrier and identify the two signature slices with the approved verifier. -/
@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Function.CTKernel.ECDSA.Inner.V
open CertiFFI.Programs.Signer.Function.Card.EcdsaSign
open CertiFFI.Math.Limbs4 Scalar.Math EC CertiFFI.Math.WeierstrassJac FE
set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 800000


open CertiFFI.Card KernelLayout Walk.OpStep
open OSWitness.Machine IsaWitness.Std IsaWitness.Std.Cycle Walk.Region
open Gen.CtEcdsaSignInnerBlocks

def secpCurve (hp : Secp.CoprimeP) (cl : Secp.Closed hp) (ha : Secp.Assoc hp) :
    @Curve Secp.Point (fpFieldLaw hp) :=
  letI := fpFieldLaw hp
  ⟨Secp.M hp cl ha,Secp.embed,Secp.hzero hp cl ha,Secp.hadd hp cl ha,Secp.G,Secp.hG⟩

private theorem whole (b : Bytes 32) :
    be32ToNat (part b 0 (by decide)) = Drbg.decode b := by
  rw [← SHA.Reduction.decode_vector]
  have h : part b 0 (by decide) = SHA.Reduction.octets b := by
    apply Vector.ext
    intro i hi
    simp [part,SHA.Reduction.octets]
  rw [h]
  rfl

private theorem slice (b : Bytes 64) (k : Nat) (fit : k+32 ≤ 64)
    (sz : (b.val.extract k (k+32)).size = 32) :
    be32ToNat (part b k fit) = Drbg.decode ⟨b.val.extract k (k+32),sz⟩ := by
  rw [← whole]
  apply congrArg be32ToNat
  apply Vector.ext
  intro i hi
  simp [part,byte,ByteArray.getElem_extract]

private theorem sameX (p : Secp.Point) (r : Nat) :
    matchX (Secp.embed p) r = Secp.matchX p r := by
  unfold matchX Secp.matchX
  rw [show scN = Secp.n by decide +kernel]
  cases Secp.embed p <;> rfl

variable (hp : Secp.CoprimeP) (cl : Secp.Closed hp) (ha : Secp.Assoc hp)
  (hs : Secp.VerifyKeySound hp cl ha)

theorem matchesSpec (c : Call) (sig : Bytes 64) :
    letI := fpFieldLaw hp
    Secp.verifyKeyOk hp cl ha c.a.sk c.a.msg sig = formula (secpCurve hp cl ha) (inputs c sig) := by
  letI := fpFieldLaw hp
  have hr : be32ToNat (part sig 0 (by decide)) = Secp.rOf sig :=
    slice sig 0 (by decide) (by have := sig.property; simp [ByteArray.size_extract]; omega)
  have hs : be32ToNat (part sig 32 (by decide)) = Secp.sOf sig :=
    slice sig 32 (by decide) (by have := sig.property; simp [ByteArray.size_extract]; omega)
  have hn : scN = Secp.n := by decide +kernel
  simp only [formula,inputs,whole,hr,hs,valid,canonical,total,secpCurve,sameX,hn]
  rfl

variable {E : Env} {base sc b fe : BitVec 64} {c : Call}

theorem verifyKey (m : @Machine E base sc b fe (fpFieldLaw hp))
    (tab : GeneratorTable c b) (es : c.es = Secp.spec hp cl ha hs) :
    Verified E base c := by
  letI := fpFieldLaw hp
  apply body (secpCurve hp cl ha) m tab
  intro sig
  rw [es]
  exact matchesSpec hp cl ha c sig

theorem verifyKeyCall (m : @Machine E base sc b fe (fpFieldLaw hp))
    (tab : GeneratorTable c b) (es : c.es = Secp.spec hp cl ha hs)
    (im : Image E base) (p : Permissions E c) (l : Links E base) :
    ∀ sig v, VerifyArgs c sig v → VerifyCall E (pcAt base 113) c.s₀ c.es c.a sig v :=
  (verifyKey hp cl ha hs m tab es).verifyCall im p l

end CertiFFI.Programs.Signer.Function.CTKernel.ECDSA.Inner.V
end
