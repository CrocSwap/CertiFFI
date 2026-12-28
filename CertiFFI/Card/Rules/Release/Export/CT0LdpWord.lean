/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Rules.Release.TwoRun.LdpWord
public import IsaWitness.Release.Export.TwoRunLdpReadOk
public import CertiFFI.Card.Rules.Release.TwoRun.WalkNonPubFrame

/-!
# [X] `Release.Export.CT0LdpWord`: one rule for a card's signed-offset `LDP` words (D2122 E2)

* `ldpWord_spair` over the single-state closure record `LdpStepInv` (`Release.TwoRun.LdpWord`),
  with `walk_of_inv` (walk-register agreement from the record) and `walkNonPubEq_of_base`.
* `ldp_hcall_of_view` (`Release.TwoRun.LdpReadOk`): the rule's `hcall` from a readable view at the
  post-prefix registers.
* `Release.TwoRun.WalkNonPubFrame`: `WalkNonPubEq` reflexive, transitive, and kept by unchanged
  registers, a `SEE` write and an `X[d]` write (the record's `walkBase` frames).
Not a CT0 claim.
-/

open IsaWitness.Release.TwoRun.LdpReadOk (ldpAcc ldpVA ldp_hcall_of_view postSee seeI)
public section
open IsaWitness.Release.TwoRun.LdpReadOk
open CertiFFI.Card.Rules.Release.TwoRun.LdpWord
open CertiFFI.Card.Rules.Release.TwoRun.WalkNonPubFrame
export CertiFFI.Card.Rules.Release.TwoRun.LdpWord (LdpStepInv walk_of_inv walkNonPubEq_of_base ldpWord_spair)
export IsaWitness.Release.TwoRun.LdpReadOk (seeI ldpVA ldpAcc postSee ldp_hcall_of_view)
export CertiFFI.Card.Rules.Release.TwoRun.WalkNonPubFrame (walkNonPubEq_refl walkNonPubEq_trans walkNonPubEq_sameRegs walkNonPubEq_seeSet walkNonPubEq_writeX64 walkNonPubEq_seeSet' walkNonPubEq_writeX64')
