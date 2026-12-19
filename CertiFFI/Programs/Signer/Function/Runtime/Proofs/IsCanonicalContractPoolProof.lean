/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Runtime.Defs.IsCanonicalContractPool
public import CertiFFI.Programs.Signer.Function.Card.IsCanonical.ContractRepackPoolProofs
public import CertiFFI.Programs.Signer.Function.Deploy.TrustVGNCProofs
public import CertiFFI.Programs.Signer.Function.Card.ContractRepackProofs
/-!
# CertiFFI.Programs.Signer.Runtime.IsCanonicalContractPoolProof (row V, route b2)

`trustVG_of_contract_pool`, of its claim's type: the family form of claim 2 at the pool family,
with isCanonical's pool repack and the card's repack.
-/
public section
set_option autoImplicit false

namespace CertiFFI.Programs.Signer.Runtime
open CertiFFI.Programs.Signer.Function.Deploy

/-- **Row V b2.** NOT CITABLE: D2049 full-window witness OPEN, AllocSmallIn OPEN. -/
theorem trustVG_of_contract_pool : trustVG_of_contract_pool_claim := by
  intro r real _ D L Pool hB hC
  refine trustVGNC_of_contract r.vvar r.vdso r.fa real D r.tidOf r.main L (iscPin r) r.base sealOff
    IscFam (iscEntryE r) iscRetE iscRdE (iscRxE r) (iscRwEP Pool) (iscFEP r Pool) (iscSysEP r Pool)
    ?_ (gAdmissible_of_behaviour _ _ _ _ _ _ _ L _ _ _ _ _ _ _ _ _ hB) hC
  intro e s hR hM hO
  cases e with
  | inl e =>
    exact CertiFFI.Programs.Signer.Function.Card.IsCanonical.iscSysP_of_contract _ iscDepth Pool e s hR hM hO
  | inr e => exact CertiFFI.Programs.Signer.Function.Card.ContractRepack.cardEntryS_of_contract _ _ _ s hR hM hO

end CertiFFI.Programs.Signer.Runtime
