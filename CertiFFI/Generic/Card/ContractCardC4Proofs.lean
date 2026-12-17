/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Generic.Card.ContractCardProofs
public import CertiFFI.Generic.Card.ContractC4Proofs
/-!
# CertiFFI.Generic.Card.ContractCardC4Proofs

Contract phase C4: claim 4 (`card_v1C_contract_claim`), the program composition, as claim 2
(`trustVLNC_of_contract`) followed by claim 3 (`card_v1C'_launched_nc_closed`).
-/
public section
set_option autoImplicit false

namespace CertiFFI.Generic.Card.ContractCard

/-- **Claim 4.** `Contract` ∧ the program's facts and behaviour → the launched headline at the
program's card (claim 2, then claim 3; the footprint's low half is `FootprintOK.low`). -/
theorem card_v1C_contract : card_v1C_contract_claim := by
  intro vvar vdso fa D tidOf main L b P F hOk hL hF hB hC
  exact card_v1C'_launched_nc_closed vvar vdso fa D tidOf main F _ b _ P.sealOff _ _ hF.low
    (CertiFFI.Generic.Card.ContractRepack.trustVLNC_of_contract vvar vdso fa Rat D tidOf main L b
      P F hOk hL hF hB hC)

end CertiFFI.Generic.Card.ContractCard
