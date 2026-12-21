/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.CTKernel.SHA.ScalarView
public import CertiFFI.Programs.Signer.Function.CTKernel.Scalar.Math
public import CertiFFI.Programs.Signer.Function.CTKernel.SHA.InitContract

/-! Use the scalar implementation specifications at the two normalization calls. -/
@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Function.CTKernel.SHA.Init
open CertiFFI.Programs.Signer.Function.Card.EcdsaSign
open CertiFFI.Card KernelLayout Walk.OpStep Walk.WordResult
open CertiFFI.Card.Rules.Release.Export
open Gen.CtRfc6979InitBlocks
open OSWitness.Machine IsaWitness.Std IsaWitness.Std.Cycle Walk.Region
open IsaWitness.Forms.Impl.Forms
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 650000


namespace ScalarView
open CertiFFI.Math.Limbs4 Scalar.Math
open CertiFFI.Programs.Signer.Spec.Secp256k1

theorem modulus : scN = Words.scalarModulus.toNat := by decide +kernel

theorem dec (b : Bytes 32) : be32ToNat (Reduction.octets b) = Drbg.decode b :=
  Reduction.decode_vector b

theorem vec (v : Vector (BitVec 8) 32) : Drbg.decode (bytes v) = be32ToNat v :=
  (dec (bytes v)).symm.trans (congrArg be32ToNat (octets v))

theorem modEq {a b c d : Nat} (p : a = b) (q : c = d) : a % c = b % d := by rw [p,q]

theorem reduced (v : Vector (BitVec 8) 32) :
    (scFromBytes v).1.val = be32ToNat v % scN :=
  (ScLimbs.toNat_eq_val (scFromBytes v).1).symm.trans (scFromBytes_spec v).1

theorem value (c : Call) : (scFromBytes (Reduction.octets c.msg)).1.val = c.scalar :=
  (reduced (Reduction.octets c.msg)).trans (modEq (dec c.msg) modulus)

theorem serialized (a : Limbs4) :
    Drbg.decode (bytes (scToBytes a)) = a.val % Words.scalarModulus.toNat :=
  (vec (scToBytes a)).trans ((scToBytes_spec a).trans
    (modEq (ScLimbs.toNat_eq_val a) modulus))

theorem resultBytes (c : Call) :
    Drbg.decode (bytes (scToBytes (scFromBytes (Reduction.octets c.msg)).1)) = c.scalar % Words.scalarModulus.toNat :=
  (serialized (scFromBytes (Reduction.octets c.msg)).1).trans (congrArg (· % Words.scalarModulus.toNat) (value c))

end ScalarView

end CertiFFI.Programs.Signer.Function.CTKernel.SHA.Init
end
