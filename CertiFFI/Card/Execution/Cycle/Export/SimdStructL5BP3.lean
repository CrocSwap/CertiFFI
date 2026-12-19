/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Execution.Proof.Faults.L5BCensusSummary

/-!
# [X] User Lane L5B PR3 (`M3`) Cycle exports (D1124)

Exports the L5B PR3 Cycle proof kit: `Bti/Align/Access/Simple/Mem/Sys` ErrorCalls,
`ErrorCensusCore`, `ProfileCensusCore`, `FormErrorBridge`, `StoreLaneRun`,
`StructureStoreCycle`, and `L5BCensusSummary`.
-/

namespace CertiFFI.Card.Execution.Cycle.Export.SimdStructL5BP3
open IsaWitness.Cycle.Proof.User.Faults
set_option autoImplicit false

public section
export IsaWitness.Cycle.Proof.User.Faults (
  btiErrorCalls
  alignCallKinds
  alignErrorCalls
  accessCallKinds
  accessErrorCalls
  readCallKinds
  writeCallKinds
  atomicCallKinds
  memCallKinds
  memErrorCalls
  execInvP_projRegs_symm
  execInvP_trans_proj
  runOK2_exceptionTaken_E
  runOK2_nonTaken_Iw
  StoreLaneRun
  structureStore_allRegs_preserved
  cycle_store_exact_ec24
  structureStore_scalar_preserved
)
export CertiFFI.Card.Execution.Proof.Faults (
  SimpleErrorForm
  simpleErrorCalls
  simpleErrorForm_to_census
  auxCensusCallKinds
  censusCallKinds
  censusErrorCalls
  auxCensusCallKinds_not_excluded
  errorCensus_case
  profileCensus_case
  l5b_store_summary
  simpleErrorForm_to_profile
)
export IsaWitness.Cycle.Proof.User.Faults.StoreLaneRun (
  of_branchTail
  structureExitProg
  storeLane
  laneAgree_nil
  rangeTransfer
)
end

end CertiFFI.Card.Execution.Cycle.Export.SimdStructL5BP3
