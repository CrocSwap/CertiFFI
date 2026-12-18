/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.InstructionFacts.TwoRun.CoreFrame
public import IsaWitness.Release.Export.TwoRunWord
public import IsaWitness.Release.Export.InstructionFacts.TwoRun.ReadyCfgFrame
public import CertiFFI.Card.Rules.Release.TwoRun.CardFrameSame

/-!
# [X] `Release.Export.CT0Frame`: per-write-kind frames of the card scope's facts (D2122 E-frame)

For the three single-run updates inside a word's step (a `SEE` write, an `X[d]` write, an
unchanged-registers change such as a choice-occurrence update): `cfgAt` (`cfgAt_seeSet`,
`cfgAt_writeX64'`, `cfgAt_sameRegs`), the register facts (`featureAt`, `BttNotReset`,
`EdesrZero`, `QuietPend`, `ProfInv`, implementation parameters, census), `Debug.UserCtx`,
`Debug.Off`, `FetchReady`; `writeX64_eq` (an `X[d]` write changes only the GPR file). With
`CT0ViewDecode`'s `ViewKeep` (code, read and leaf views) these make a card scope's closure an
assembly. Not a CT0 claim.
-/

public section
open CertiFFI.Card.Rules.Release.TwoRun
export IsaWitness.Release.TwoRun (cfgAt_seeSet cfgAt_writeX64' cfgAt_sameRegs writeX64_eq featureAt_seeSet featureAt_writeX64 bttNotReset_seeSet bttNotReset_writeX64 edesrZero_seeSet edesrZero_writeX64 quietPend_seeSet quietPend_writeX64 profInv_seeSet profInv_writeX64 userCtx_seeSet userCtx_writeX64 debugOff_seeSet' debugOff_writeX64' fetchReady_seeSet fetchReady_writeX64 implParams_seeSet census_seeSet implParams_writeX64 census_writeX64)
export CertiFFI.Card.Rules.Release.TwoRun (userCtx_same debugOff_same)
