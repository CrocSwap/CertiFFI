/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.SystemTable
public import IsaWitness.Release.Export.SystemTableDefs
public import CertiFFI.Card.Execution.Release.Export.CheckedTable
public import IsaWitness.Release.Export.SysCensusRest

open IsaWitness.Release.Export.SysCensusRest (systemSys)
open IsaWitness.Release.Export.SystemCases (systemCensusCandidates systemSupervisor systemTimedWait systemUserSys)
@[expose] public noncomputable section
open IsaWitness.Release.Export.FormInventory
open IsaWitness.Std IsaWitness.Std.Cycle.Proof
open IsaWitness.Release.Export.FormInventory IsaWitness.Release.Export.Retry CertiFFI.Card.Execution.Memory.Lanes
open IsaWitness.Release.Export.SysCensusRest
namespace CertiFFI.Card.Execution.Release.Export.SystemCases
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

theorem systemTable_lengths : systemCensusCandidates.length = 25 ∧ systemUserSys.length = 7 ∧
    systemSys.length = 6 ∧ systemSupervisor.length = 1 ∧ systemTimedWait.length = 2 := by
  decide +kernel

end CertiFFI.Card.Execution.Release.Export.SystemCases
