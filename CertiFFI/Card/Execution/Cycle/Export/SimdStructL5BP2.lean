/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Cycle.Export.InstructionFacts.Proof.User.Faults.ErrorOrderComb
public import IsaWitness.Cycle.Export.InstructionFacts.Proof.User.Faults.ProfileOrderDefs
public import IsaWitness.Cycle.Export.InstructionFacts.Proof.User.Faults.ErrorCallsDefs
public import CertiFFI.Card.Execution.Proof.Faults.PreGuardSets
public import IsaWitness.Cycle.Export.InstructionFacts.Proof.User.Faults.BranchTail
public import IsaWitness.Cycle.Export.UserFaultOrder
public import IsaWitness.Cycle.Export.InstructionFacts.Proof.User.Faults.CensusFaultDefs
public import IsaWitness.Cycle.Export.InstructionFacts.Proof.User.Faults.StructureStoreExit

/-!
# [X] User Lane L5B PR2 (`M3`) Cycle exports (D1124)

Exports the L5B PR2 Cycle proof kit: `ErrorOrder` combinators, `ProfileOrder`,
`ErrorCalls`, `PreGuardSets`, `BranchTail`, `StoreAccessOrder`, `StoreWriteBounds`,
`CensusFaultDefs`, and `StructureStoreExit`.
-/

namespace CertiFFI.Card.Execution.Cycle.Export.SimdStructL5BP2
open IsaWitness.Cycle.Proof.User.Faults
set_option autoImplicit false

public section
export IsaWitness.Cycle.Proof.User.Faults (
  errorOrder_done
  errorOrder_raise
  errorOrder_peek
  errorOrder_test
  errorOrder_choose
  errorOrder_setRegs_of_returns
  errorOrder_setRegs_see
  errorOrder_call_nonterm
  errorOrder_call_term
  errorOrder_rangeTransfer
  ProfileOrder
  profileOrder_of_errorOrder
  profileOrder_of_writes
  ErrorCalls
  BranchTail
  errorOrder_storeStructureLane
  errorOrder_structureExitProg
  errorOrder_storeLaneLoop
  errorOrder_storeRegisters
  errorOrder_storeElements
  errorOrder_storeBaseAndExit
  storeStructureLane_projRegs_on_error
  storeStructureLane_laneAgree_nil
  structureExitProg_no_error
  censusExcludedCalls
  simpleErrorKinds
  CensusFaultForm
  ProfileFaultForm
  CheckedCensus
  CheckedProfile
  formsStructureStores_length
  structureStoreExit_combine
  allSimdStructureExit_combine
)
export IsaWitness.Cycle.Proof.User.Faults.ErrorCalls (
  nil
  cons
  append
  subset
)
export CertiFFI.Card.Execution.Proof.Faults (
  prog_preGuard_errorOrder
  prog_preGuard_errorQuiet
)
export IsaWitness.Cycle.Proof.User.Faults.BranchTail (
  run_ok
  errorOrder
  structureExitProg
)
export IsaWitness.Cycle.Proof.User.Faults.ProfileFaultForm (
  of_census
)
end

end CertiFFI.Card.Execution.Cycle.Export.SimdStructL5BP2
