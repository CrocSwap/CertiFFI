/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Spec.Interface

public section
namespace CertiFFI.Programs.Signer.Spec.Secp256k1
variable (l0 l1 l2 l3 l4 l5 l6 l7 : UInt64)
theorem Scalar.ofLimbs_l0 : (Scalar.ofLimbs l0 l1 l2 l3 l4 l5 l6 l7).l0 = l0 := by
  exact (Scalar.withLimbs l0 l1 l2 l3 l4 l5 l6 l7).property.1
theorem Scalar.ofLimbs_l1 : (Scalar.ofLimbs l0 l1 l2 l3 l4 l5 l6 l7).l1 = l1 := by
  exact (Scalar.withLimbs l0 l1 l2 l3 l4 l5 l6 l7).property.2.1
theorem Scalar.ofLimbs_l2 : (Scalar.ofLimbs l0 l1 l2 l3 l4 l5 l6 l7).l2 = l2 := by
  exact (Scalar.withLimbs l0 l1 l2 l3 l4 l5 l6 l7).property.2.2.1
theorem Scalar.ofLimbs_l3 : (Scalar.ofLimbs l0 l1 l2 l3 l4 l5 l6 l7).l3 = l3 := by
  exact (Scalar.withLimbs l0 l1 l2 l3 l4 l5 l6 l7).property.2.2.2.1
theorem Scalar.ofLimbs_l4 : (Scalar.ofLimbs l0 l1 l2 l3 l4 l5 l6 l7).l4 = l4 := by
  exact (Scalar.withLimbs l0 l1 l2 l3 l4 l5 l6 l7).property.2.2.2.2.1
theorem Scalar.ofLimbs_l5 : (Scalar.ofLimbs l0 l1 l2 l3 l4 l5 l6 l7).l5 = l5 := by
  exact (Scalar.withLimbs l0 l1 l2 l3 l4 l5 l6 l7).property.2.2.2.2.2.1
theorem Scalar.ofLimbs_l6 : (Scalar.ofLimbs l0 l1 l2 l3 l4 l5 l6 l7).l6 = l6 := by
  exact (Scalar.withLimbs l0 l1 l2 l3 l4 l5 l6 l7).property.2.2.2.2.2.2.1
theorem Scalar.ofLimbs_l7 : (Scalar.ofLimbs l0 l1 l2 l3 l4 l5 l6 l7).l7 = l7 := by
  exact (Scalar.withLimbs l0 l1 l2 l3 l4 l5 l6 l7).property.2.2.2.2.2.2.2

end CertiFFI.Programs.Signer.Spec.Secp256k1
