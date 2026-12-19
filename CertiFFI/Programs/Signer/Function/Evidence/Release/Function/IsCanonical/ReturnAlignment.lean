/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Evidence.Release.Function.IsCanonical.Trajectory

@[expose] public section
namespace CertiFFI.Programs.Signer.Function.Evidence.Release.Function.IsCanonical
set_option autoImplicit false

/-- The caller's return address: 4-aligned and low (the early exit writes no memory). -/
def Ent.RetOk (e : Ent) : Prop :=
  e.g0[30].toNat % 4 = 0 ∧ e.g0[30].toNat + 4 ≤ 2 ^ 55

end CertiFFI.Programs.Signer.Function.Evidence.Release.Function.IsCanonical
