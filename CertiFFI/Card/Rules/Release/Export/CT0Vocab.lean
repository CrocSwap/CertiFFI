/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Rules.Release.Export.TwoRunCycle

/-!
# [X] `Release.Export.CT0Vocab`: the statement vocabulary of the CT0 exports (D2122 T-voc)

Definitions only, re-exported as the SAME constants (no copies): the two-run labels and pair
relations (`SLab`, `SLab.drop`, `SLow`, `SPairM`), the ALU label `aluLab`, the profile invariant
`ProfInv`, the erased-event map `eraseValue`, the cycle public set `cyclePubE` and its premise
bundle `CyclePubOK`, the destination footprint `xFp`; and the two structural lemmas the card's
label rewiring uses (`SPairM.mono`, `SLab.Le.refl`). Not a CT0 claim.
-/

public section
export IsaWitness.Std.TwoRun (SLab SLow SPairM SInvOccIndep)
export IsaWitness.Std.TwoRun.SLab (drop Le)
export IsaWitness.Std.TwoRun.SPairM (mono)
export IsaWitness.Std.TwoRun.SLab.Le (refl)
export IsaWitness.Forms.TwoRun (aluLab ProfInv)
export IsaWitness.Std.Leak (eraseValue)
export IsaWitness.Release.TwoRun (cyclePubE CyclePubOK)
export IsaWitness.Std.LdstKit (xFp)
