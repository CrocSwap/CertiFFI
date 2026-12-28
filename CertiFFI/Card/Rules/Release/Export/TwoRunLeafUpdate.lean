/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Rules.Release.TwoRun.LeafUpdateView

/-!
# [X] `Release.Export.TwoRunLeafUpdate`: EL0 views kept by one walk's leaf update

Exports `Release.TwoRun.LeafUpdateView`: a translation alternative's leaf update
(`upd s c alt`, the AF / dirty-flag write of a walk at `s`) is a one-step `TakenInv` with the same
registers, and keeps `cfgAt`, fetchability, Normal leaves, `ReadDescDisjoint` and, under
`ReadDescDisjoint s`, every EL0 read PA and byte and `CodeAtPC`;
and `StepReady`. For in-step invariant obligations
of the form `hYup` (`ldp_decodeExecute_spairWX`). Not a CT0 claim.
-/

open IsaWitness.Release.TwoRun.LeafUpdateView (cfgAt_leafUpdate codeAtPC_leafUpdate el0Read_leafUpdate fetchPA_leafUpdate normalLeaf_leafUpdate stepReady_leafUpdate takenInv_leafUpdate upd upd_none)
public section
export CertiFFI.Card.Rules.Release.TwoRun.LeafUpdateView (readDescDisjoint_leafUpdate)
export IsaWitness.Release.TwoRun.LeafUpdateView (upd upd_none takenInv_leafUpdate cfgAt_leafUpdate fetchPA_leafUpdate normalLeaf_leafUpdate el0Read_leafUpdate codeAtPC_leafUpdate stepReady_leafUpdate)
