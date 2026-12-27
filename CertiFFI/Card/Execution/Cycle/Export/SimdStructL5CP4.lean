/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Cycle.Export.InstructionFacts.Proof.User.Syndrome.EntryCycle387
public import IsaWitness.Cycle.Export.InstructionFacts.Proof.User.Syndrome.BTypeWriteProjection
public import CertiFFI.Card.Execution.Proof.Syndrome.SvcFlatRead
public import IsaWitness.Cycle.Export.UserExceptionProjections

/-!
# [X] User Lane L5C PR4 (`M3` A40) exports (D1126)

Exports `EntryCycle387` (`ExactFormExit`, `FormExitFP`, `ExactFormExit.fp`,
`exactFormExit_of_runOK2P`, `entryOffsetFP_of_entryOffset`), `BTypeWriteProjection`,
`SvcFlatRead`, `EntryLivenessKinds`, and `UndefinedProjectionCore`.
-/

open IsaWitness.Release.Export.Proof.Syndrome (memOf_eq_of_mem)
namespace CertiFFI.Card.Execution.Cycle.Export.SimdStructL5CP4
open IsaWitness.Cycle.Proof.User.Syndrome
set_option autoImplicit false

public section
export IsaWitness.Cycle.Proof.User.Syndrome (
  ExactFormExit
  FormExitFP
  exactFormExit_of_runOK2P
  entryOffsetFP_of_entryOffset
  btypeCompat_disjoint_projection
  errorQuiet_markCompatible
  not_partTakenTerm_mem
  not_partTakenTerm_exc
  not_partTakenTerm_barrier
  not_partTakenTerm_barrierExt
  partTakenTerm_sys_writePState
  undefined_entryOffset_of_proj
)
export IsaWitness.Cycle.Proof.User.Syndrome.ExactFormExit (
  fp
)
export CertiFFI.Card.Execution.Proof.Syndrome (readableLeaf_of_mem_cfg flatWordAt_congr)
export IsaWitness.Release.Export.Proof.Syndrome (memOf_eq_of_mem)
end

end CertiFFI.Card.Execution.Cycle.Export.SimdStructL5CP4
