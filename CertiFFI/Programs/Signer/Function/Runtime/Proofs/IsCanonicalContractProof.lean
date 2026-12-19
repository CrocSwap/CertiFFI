/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Runtime.Proofs.IsCanonicalContractStubs
public import CertiFFI.Programs.Signer.Function.Deploy.TrustVGNCProofs
public import CertiFFI.Programs.Signer.Function.Card.IsCanonical.ContractRepackProofs
/-!
# CertiFFI.Programs.Signer.Runtime.IsCanonicalContractProof (row V, closed)

`trustVG_of_contract`, of its claim's type: the composition in `IsCanonicalContractStubs` at the
proved family form of claim 2 (`trustVGNC_of_contract`) and isCanonical's proved repack
(`iscSys_of_contract`).
-/
public section
set_option autoImplicit false

namespace CertiFFI.Programs.Signer.Runtime

/-- **Row V.** The contract with isCanonical's launch pin, and the program-side admissibility,
give the non-call trust premise `iscTrustNC`.
NOT CITABLE: D2049 full-window witness OPEN, AllocSmallIn OPEN. -/
theorem trustVG_of_contract : trustVG_of_contract_claim :=
  trustVG_of_contract_of_stubs CertiFFI.Programs.Signer.Function.Deploy.trustVGNC_of_contract
    CertiFFI.Programs.Signer.Function.Card.IsCanonical.iscSys_of_contract

end CertiFFI.Programs.Signer.Runtime
