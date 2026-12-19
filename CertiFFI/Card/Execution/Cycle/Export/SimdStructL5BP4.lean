/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Execution.Proof.Faults.WideErrorCalls
public import IsaWitness.Cycle.Export.UserFaultOrder

/-!
# [X] User Lane L5B PR4 (`M3`) general missing-rows Cycle exports (D1161)

Exports `WideErrorCalls` (248), `PairFaultOrder` (291), `SingleFaultOrder` (302),
`ExclusiveFaultOrder` (303), `SimdSingleFault` (314), and `OrderedFamilies` (315).
-/

namespace CertiFFI.Card.Execution.Cycle.Export.SimdStructL5BP4
open IsaWitness.Cycle.Proof.User.Faults
set_option autoImplicit false

public section
export CertiFFI.Card.Execution.Proof.Faults (
  wideCallKinds
  wide_not_partTakenTerm
  wideErrorCalls
)
export IsaWitness.Cycle.Proof.User.Faults (
  pairLoad_errorOrder
  pairStore_errorOrder
  pairStoreOrdered_errorOrder
  pairTwoRead_errorOrder
  singleLoad_errorOrder
  singleStore_errorOrder
  singleBumps_errorOrder
  exclLoad_errorOrder
  exclStore_errorOrder
  excl_profileOrder_of_errorOrder
  simdSingleLoad_errorOrder
  simdSingleStore_errorOrder
  orderedLoad_errorOrder
  orderedStore_errorOrder
  orderedAtomic_errorOrder
  orderedFamily_profileOrder
)
end

end CertiFFI.Card.Execution.Cycle.Export.SimdStructL5BP4
