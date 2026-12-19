/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Rules.Release.Export.SvebCardKit

@[expose] public section
namespace CertiFFI.Programs.Signer.Function.Card.LessThanBit.CT0Run
open CertiFFI.Card.Rules.Release.Export.SvebM1b
set_option autoImplicit false

/-- Line indices are determined by their PCs. -/
theorem idx_inj {base : BitVec 64} {j j' : Nat} (hj : j < 35) (hj' : j' < 35)
    (h : base + BitVec.ofNat 64 (4 * j) = base + BitVec.ofNat 64 (4 * j')) : j = j' := by
  have e : (base + BitVec.ofNat 64 (4 * j) - base).toNat / 4 =
      (base + BitVec.ofNat 64 (4 * j') - base).toNat / 4 := by rw [h]
  rwa [idx_of (n := 35) (by decide) hj, idx_of (n := 35) (by decide) hj'] at e

end CertiFFI.Programs.Signer.Function.Card.LessThanBit.CT0Run
