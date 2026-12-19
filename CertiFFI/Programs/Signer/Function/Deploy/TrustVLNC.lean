/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Deploy.ContractClaims
/-!
# CertiFFI.Deploy.TrustVLNC

Contract claim 1 (phase C2): the cited `TrustVL` implies the non-call `TrustVLNC` (Doug D2: its
body only adds a `NoCallSince` hypothesis to clauses (2) and (3)). Sanity link: the contract-scope
weakening is a weakening.
-/
public section
set_option autoImplicit false

namespace CertiFFI.Programs.Signer.Function.Deploy
open CertiFFI.Programs.Signer.Function.Card.LessThanBit

/-- **Claim 1.** `TrustVL → TrustVLNC`. -/
theorem trustVLNC_of_trustVL : trustVLNC_of_trustVL_claim := by
  intro vvar vdso fa real _ D tidOf main F base lb img sealOff entryPC AtLaunch h x hx
  obtain ⟨k0, ys, ks, hV, hL, hB⟩ := h x hx
  refine ⟨k0, ys, ks, hV, hL, ?_⟩
  intro i0 s0 a0 a1 a2 a3 b0 b1 b2 b3 pa pb ret hs hel hE hS
  obtain ⟨h1, h2, h3⟩ := hB i0 s0 a0 a1 a2 a3 b0 b1 b2 b3 pa pb ret hs hel hE hS
  exact ⟨h1, fun i s hw hp he _ => h2 i s hw hp he,
    fun i s s' k k' hi hw hp hy hk hk' _ => h3 i s s' k k' hi hw hp hy hk hk'⟩

end CertiFFI.Programs.Signer.Function.Deploy
