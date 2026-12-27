/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Cycle.Export.InstructionFacts.Proof.User.Translation.AsyncReadOutside
public import CertiFFI.Card.Execution.Proof.Translation.AsyncCode
public import IsaWitness.Cycle.Export.InstructionFacts.Proof.User.Translation.AsyncDescWrites
public import IsaWitness.Release.Export.Proof.Translation.FlatCodeFrame
public import IsaWitness.Cycle.Export.InstructionFacts.Proof.User.Translation.FlatStoreRanges
public import IsaWitness.Cycle.Export.UserTranslationFacts

/-!
# [X] User Lane L3A PR2 exports (D1044)

Exports M8 AsyncFetch locality (`AsyncReadOutside`, `AsyncCode`, `AsyncDescWrites`,
`FlatCodeFrame`) and M5 FlatMemMap access-list algebra (`FlatAccessDefs`, `FlatAccessDisjoint`,
`FlatStoreRanges`, `FlatMixedCut`).
-/

open IsaWitness.Release.Export.Proof.Translation (chipPremises_of_regs_eq flatWordAt_congr)
open IsaWitness.Release.Export.Proof.Translation (CodeBytesKept WalkBytesKept)
open IsaWitness.Release.Export.Proof.Translation.CodeBytesKept (of_fold updated word)
open IsaWitness.Release.Export.Proof.Translation.WalkBytesKept (of_fold walk)
namespace CertiFFI.Card.Execution.Cycle.Export.MemFetchAsync
open IsaWitness.Cycle.Proof.User.Translation
set_option autoImplicit false

public section

export IsaWitness.Cycle.Proof.User.Translation (
  el0ReadPA?
  async_read_local
  async_walk_outside
  async_translate_writes
  async_inj_writes
  flatAccessBytes
  IncreasingStores
  flatAccessBytes_append
  flatAccessBytes_kind
  flatAccessBytes_store_noRead
  flatAccessBytes_load_noWrite
  noReadOfWrite_store
  noReadOfWrite_load
  noReadOfWrite_append
  noReadOfWrite_store_load
  noReadOfWrite_load_store
  storeRanges
  storeRanges_increasing
  storeRanges_separated
  storeRanges_length
  storeRanges_index
  storeRanges_nodup
  flatMixed_store_load
  flatMixed_load_store
)
export CertiFFI.Card.Execution.Proof.Translation (wordFetch357S_of_local)
export IsaWitness.Release.Export.Proof.Translation (flatWordAt_congr chipPremises_of_regs_eq)
export IsaWitness.Release.Export.Proof.Translation (WalkBytesKept CodeBytesKept)
export IsaWitness.Release.Export.Proof.Translation.WalkBytesKept (walk of_fold)
export IsaWitness.Release.Export.Proof.Translation.CodeBytesKept (of_fold updated word)
export IsaWitness.Cycle.Proof.User.Translation.IncreasingStores (
  nodup_writes
  separated
  append_loads
  loads_append
)

end

end CertiFFI.Card.Execution.Cycle.Export.MemFetchAsync
