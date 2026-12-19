/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Cycle.Export.InstructionFacts.Proof.User.Translation.FetchProjection
public import IsaWitness.Cycle.Export.UserTranslationFacts
public import CertiFFI.Card.Execution.Proof.Translation.AsyncWrites
public import CertiFFI.Card.Execution.Proof.Translation.AsyncFault

/-!
# [X] User Lane L3A PR3 exports (D1044)

Exports `FetchProjection` (`reachFetch_frame`, `projRegs_of_reachFetch`, `events_of_reachFetch`),
`DescInjAtFetch` (`descDisjoint_of_reachFetch`, `el0PAInjOn_of_reachFetch`),
`AsyncWrites`, `AsyncFault`, and `FlatStoreCut`.
-/

namespace CertiFFI.Card.Execution.Cycle.Export.MemFetchProj
open IsaWitness.Cycle.Proof.User.Translation
set_option autoImplicit false

public section

export IsaWitness.Cycle.Proof.User.Translation (
  reachFetch_frame
  projRegs_of_reachFetch
  events_of_reachFetch
  descDisjoint_of_reachFetch
  el0PAInjOn_of_reachFetch
  storeRanges_mem_iff
  storeRanges_disjoint_of_lt
)
export CertiFFI.Card.Execution.Proof.Translation (
  walkBytesKept_refl
  codeBytesKept_refl
  walkBytesKept_trans
  codeBytesKept_trans
  wordFetch357S_of_disjoint_writes
  wordFetch357S_of_disjoint_chain
  fault_of_walk_kept
  fault_of_disjoint_writes
)

end

end CertiFFI.Card.Execution.Cycle.Export.MemFetchProj
