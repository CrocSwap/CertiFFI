/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Runtime.Proofs.LimbProjections
public import CertiFFI.Programs.Signer.Function.Runtime.Defs.IsCanonicalClaim
public import CertiFFI.Programs.Signer.Function.Card.IsCanonical.Witness
/-!
# CertiFFI.Programs.Signer.Runtime.IsCanonicalWitness (reviewer-3 A2)

The D2049-3 witness `CertiFFI.Programs.Signer.Function.Card.IsCanonical.Witness.isc_witness` is generic in the
argument type, with `ha : limbs a = limbsW`. This shows `ha` holds at the claim's own instance
(`Scalar`, `iscLimbs`), for the `Scalar` built by `Scalar.ofLimbs`. Kept out of
`IsCanonicalClaim` so the claim type's import closure does not include the witness.
-/
@[expose] public section
set_option autoImplicit false
namespace CertiFFI.Programs.Signer.Runtime

/-- The witness argument at the stub's instance (reviewer-3 A2): the `Scalar` with limb `l0` the
witness's seal LR and the others 0 has exactly the witness limbs, so `isc_witness`'s `ha` holds
for the claim's own `iscLimbs`. -/
theorem iscLimbs_witness :
    iscLimbs
        (CertiFFI.Programs.Signer.Spec.Secp256k1.Scalar.ofLimbs (UInt64.ofNat (0x48 + sealOff))
          0 0 0 0 0 0 0) =
      CertiFFI.Programs.Signer.Function.Card.IsCanonical.Witness.limbsW := by
  simp only [iscLimbs, CertiFFI.Programs.Signer.Spec.Secp256k1.Scalar.ofLimbs_l0,
    CertiFFI.Programs.Signer.Spec.Secp256k1.Scalar.ofLimbs_l1,
    CertiFFI.Programs.Signer.Spec.Secp256k1.Scalar.ofLimbs_l2,
    CertiFFI.Programs.Signer.Spec.Secp256k1.Scalar.ofLimbs_l3,
    CertiFFI.Programs.Signer.Spec.Secp256k1.Scalar.ofLimbs_l4,
    CertiFFI.Programs.Signer.Spec.Secp256k1.Scalar.ofLimbs_l5,
    CertiFFI.Programs.Signer.Spec.Secp256k1.Scalar.ofLimbs_l6,
    CertiFFI.Programs.Signer.Spec.Secp256k1.Scalar.ofLimbs_l7,
    CertiFFI.Programs.Signer.Function.Card.IsCanonical.Witness.limbsW]
  decide

/-- The generic isCanonical witness's seal hypothesis holds at the claim's seal offset (`sealOff`, the
generated `Facts.sealOff`; Doug D2177: the parameterized witness takes the offset as a parameter). -/
theorem iscSeal_at_sealOff :
    0x48#64 + BitVec.ofNat 64 sealOff = CertiFFI.Programs.Signer.Function.Card.IsCanonical.Witness.iscSealLR := by
  decide

end CertiFFI.Programs.Signer.Runtime
