/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Deploy.ContractClaims
/-!
# CertiFFI.Deploy.RegionExactProof

`rangeOK_of_regionExact`, of l6-contract's OPEN claim type (`ContractClaims`; the P-side route,
D2133): on a permission-exact state, every window whose ranges lie in regions with the needed
permissions is `RangeOK` there.
-/
public section
set_option autoImplicit false

namespace CertiFFI.Programs.Signer.Function.Deploy
open IsaWitness.Std OSWitness.Machine

/-- **The reduction** (reviewer-2 ASK-1).
NOT CITABLE: D2049 full-window witness OPEN, AllocSmallIn OPEN. -/
theorem rangeOK_of_regionExact : rangeOK_of_regionExact_claim := by
  intro k s hX Rd Rx Rw hx hr hw
  refine ⟨fun va hva _ => ?_, fun va hva => ?_, fun va hva => ?_, fun va hva => ?_,
    fun va hva => ?_⟩
  · obtain ⟨r, hk, hp⟩ := hr va hva
    exact ((hX va r hk).1 hp).2.2
  · obtain ⟨r, hk, hp⟩ := hx va hva
    exact ((hX va r hk).2.2 hp).2 va rfl
  · obtain ⟨r, hk, hp⟩ := hr va hva
    exact ((hX va r hk).1 hp).1
  · obtain ⟨r, hk, hp⟩ := hx va hva
    exact ((hX va r hk).2.2 hp).1
  · obtain ⟨r, hk, hp⟩ := hw va hva
    exact (hX va r hk).2.1 hp

end CertiFFI.Programs.Signer.Function.Deploy
