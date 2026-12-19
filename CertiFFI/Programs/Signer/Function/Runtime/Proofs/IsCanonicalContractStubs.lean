/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Runtime.Defs.IsCanonicalContract
public import CertiFFI.Programs.Signer.Function.Card.ContractRepackProofs
public import CertiFFI.Programs.Signer.Function.Deploy.TrustVGNCProofs
/-!
# CertiFFI.Programs.Signer.Runtime.IsCanonicalContractStubs (row V: the consumer over OPEN stubs)

Row V's composition, compiled against the OPEN stubs (interface first): from the family form of
claim 2 (`trustVGNC_of_contract_claim`) and isCanonical's repack (`iscSys_of_contract_claim`), with
the card's PROVED repack (`cardEntryS_of_contract`), `trustVG_of_contract_claim` follows; and with
it and the proved `gAdmissible_of_behaviour`, a proof of `IsCanonicalV1TypeNC` gives
`IsCanonicalV1TypeC`. Both OPEN stubs are explicit hypotheses here (both are now proved; the
closed composition is `trustVG_of_contract` in `IsCanonicalContractProof`).
-/
public section
set_option autoImplicit false

namespace CertiFFI.Programs.Signer.Runtime
open CertiFFI.Programs.Signer.Function.Deploy

/-- The family's repack, from isCanonical's (OPEN) and the card's (proved). -/
theorem iscRepackE (hI : CertiFFI.Programs.Signer.Function.Card.IsCanonical.iscSys_of_contract_claim)
    (r : LaunchRecord) : GRepack iscRdE (iscRxE r) iscRwE (iscSysE r) := by
  intro e s hR hM hO
  cases e with
  | inl e => exact hI _ e s hR hM hO
  | inr e => exact CertiFFI.Programs.Signer.Function.Card.ContractRepack.cardEntryS_of_contract _ _ _ s hR hM hO

/-- **Row V, over the OPEN stubs.** -/
theorem trustVG_of_contract_of_stubs (h2 : trustVGNC_of_contract_claim)
    (hI : CertiFFI.Programs.Signer.Function.Card.IsCanonical.iscSys_of_contract_claim) :
    trustVG_of_contract_claim := by
  intro r real _ D L hA hC
  exact h2 r.vvar r.vdso r.fa real D r.tidOf r.main L (iscPin r) r.base sealOff IscFam
    (iscEntryE r) iscRetE iscRdE (iscRxE r) iscRwE (iscFE r) (iscSysE r) (iscRepackE hI r) hA hC

/-- **The consumer.** Row V turns the non-call claim into the contract-cited claim.
NOT CITABLE: D2049 full-window witness OPEN, AllocSmallIn OPEN. -/
theorem isCanonicalV1C_of_nc (hV : trustVG_of_contract_claim) (hNC : IsCanonicalV1TypeNC) :
    IsCanonicalV1TypeC := by
  intro r path fp F₀ E L hC hB hH
  exact hNC r path fp F₀ E (hV r Rat _ L (gAdmissible_of_behaviour _ _ _ _ _ _ _ L _ _ _ _ _ _ _
    _ _ hB) hC) hH

end CertiFFI.Programs.Signer.Runtime
