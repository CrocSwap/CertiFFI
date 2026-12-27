/- SPDX-License-Identifier: Apache-2.0 -/
module
public import OSWitness.Deploy.Execution.Premises
public import IsaWitness.Cycle.Export.InstructionFacts.Proof.User.ReadableLeaf
public import IsaWitness.Release.Export.Proof.WordFromFlat
public import IsaWitness.Cycle.Export.InstructionFacts.Proof.User.TakenRegsFP
public import OSWitness.Deploy.Execution.PremisesApi
public import IsaWitness.Cycle.Export.InstructionFacts.Proof.User.SvcClassify

/-!
# [X] User Lane L1 core exports (D1040 L1-PR1)

Exports `ReadableLeaf.fetch_read`, `WordPremises.of_flat`, `TakenRegsFP` algebraic lemmas,
`L1CycleStartPremises` ↔ `S3HypFullG`, and `SvcClassify` (`classifyForm_svc`, `classify_form`).
-/

open OSWitness.Deploy.Execution.Proof (l1CycleStart357S_toL1 l1CycleStart357S_toS3HypFullG l1CycleStart_toS3HypFullG)
open IsaWitness.Release.Export.Proof (altWord_of_fetch flatWordAt_eq_fetch svcHost_of_hcr wordPremises_of_flat)
open OSWitness.Deploy.Execution.Assumptions
namespace CertiFFI.Card.Execution.Cycle.Export.Core
open IsaWitness.Cycle.Proof.User
set_option autoImplicit false

public section
export IsaWitness.Cycle.Proof.User (
  readableLeaf_fetch_read
  fpsrSets_refl
  fpsrSets_trans
  projRegsFP_refl
  projRegsFP_trans
  projEndFP_congr
  svc_disjoint_all
  matchesForm_svc_of_word
  classifyForm_svc
  classify_form
  classifyAbove_form
  classifyFormAbove_svc
)
export OSWitness.Deploy.Execution.Proof (l1CycleStart_toS3HypFullG l1CycleStart357S_toL1 l1CycleStart357S_toS3HypFullG)
export IsaWitness.Release.Export.Proof (altWord_of_fetch flatWordAt_eq_fetch wordPremises_of_flat svcHost_of_hcr)
end

end CertiFFI.Card.Execution.Cycle.Export.Core
