/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Cycle.Export.InstructionFacts.Proof.User.RegisterProjection
public import CertiFFI.Card.Execution.Proof.Faults.S3ProjQuietRun
public import IsaWitness.Cycle.Export.InstructionFacts.Proof.User.Faults.ErrorQuietWrites
public import IsaWitness.Release.Export.Proof.Faults.ErrorQuietSets
public import CertiFFI.Card.Execution.Proof.Faults.ErrorOrderAuto
public import IsaWitness.Cycle.Export.InstructionFacts.Proof.User.Faults.StructureStoreOrder
public import IsaWitness.Cycle.Export.InstructionFacts.Proof.User.Faults.StructureStoreProps

/-!
# [X] User Lane L5B PR1 (`M3`) exports (D1124)

Exports `S3ProjAgree`, `S3ProjQuietRun` (PreGuard), `ErrorQuietWrites`, `ErrorQuietSets`,
`ErrorOrderAuto`, `StructureStoreOrder`, `StructureStoreEncodings`, and `StructureStoreProps`.
-/

open IsaWitness.Release.Export.Proof.Faults (prog_errorQuiet_sets prog_runOK_projQuiet)
namespace CertiFFI.Card.Execution.Cycle.Export.SimdStructL5BP1
open IsaWitness.Cycle.Proof.User.Faults
set_option autoImplicit false

public section
export IsaWitness.Cycle.Proof.User.Faults (
  projRegs_of_agree
  ExecInvP
  execInvP_start
  projRegs_of_execInvP
  errorQuiet_of_writes
  errorOrder_fpTrap
  errorOrder_checkEL3
  errorOrder_checkCptr
  errorOrder_checkFpen
  errorOrder_enterStreamingTrap
  errorOrder_streamingTrap
  errorOrder_checkStreaming
  errorOrder_checkAdvSimd
  errorOrder_structureBaseProg
  errorOrder_speSIMDFPTail
  errorOrder_storeTripleLoop
  errorOrder_eodW
  errorOrder_btiDecodePrefix
  formsStructureStores
  formsStructureStores_disjoint_loads
  clearTop_st1Mult
  clearTop_st2Mult
  clearTop_st3Mult
  clearTop_st4Mult
  clearTop_st1MultPost
  clearTop_st2MultPost
  clearTop_st3MultPost
  clearTop_st4MultPost
  clearTop_st1Lane
  clearTop_st2Lane
  clearTop_st3Lane
  clearTop_st4Lane
  clearTop_st1LanePost
  clearTop_st2LanePost
  clearTop_st3LanePost
  clearTop_st4LanePost
  loadBit_st1Mult
  loadBit_st2Mult
  loadBit_st3Mult
  loadBit_st4Mult
  loadBit_st1MultPost
  loadBit_st2MultPost
  loadBit_st3MultPost
  loadBit_st4MultPost
  loadBit_st1Lane
  loadBit_st2Lane
  loadBit_st3Lane
  loadBit_st4Lane
  loadBit_st1LanePost
  loadBit_st2LanePost
  loadBit_st3LanePost
  loadBit_st4LanePost
)
export CertiFFI.Card.Execution.Proof.Faults (viewQuietTS_mono prog_errorOrder_sets prog_disjoint_writes_sets)
export IsaWitness.Release.Export.Proof.Faults (prog_runOK_projQuiet prog_errorQuiet_sets)
end

end CertiFFI.Card.Execution.Cycle.Export.SimdStructL5BP1
