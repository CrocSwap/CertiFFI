/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Bridge.Release.TwoRun.RetWordDefs
public import CertiFFI.Card.Rules.Release.TwoRun.RetFrameKeep
public import CertiFFI.Card.Rules.Release.TwoRun.RetFrameKeep
public import CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.RetWordWitness

/-!
# [X] `Release.Export.CT0RetWord`: RET frame and closure record (D2122 E-ret)

* The historical pairing rule `retWord_spair` was superseded by `retWord_spairP` in
  `CT0RetWordP`. This module supplies the closure record and frame facts.
* E-frame for `RetFrame` (`Release.TwoRun.RetFrameKeep`): `retFrame_agree` (agreement off
  `retFp`), `featureAt`, `ProfInv`, `ProfOffInv`, implementation parameters, census, `QuietPend`,
  `cfgAt`, `ViewKeep`, `BrbeOffR`, `PSTATE` and the bank entries off `retFp` kept, the
  `StepReady` facts of the end state; `retBase_stepInv`, `RetStepInv.and`, `RetStepInv.of_parts`.
* D2049 (`Release.TwoRun.RetWordWitness`): `retBase_stK`, `retWord_nonvacuous` (word 34,
  `RET X30`, at `stK`).
Not a CT0 claim.
-/

open IsaWitness.Release.TwoRun.RetWord (RetBase retBase_stepInv retFrame_agree retFrame_bank128 retFrame_bank32 retFrame_bank64 retFrame_bankBool retFrame_bankIntId retFrame_bankSignal retFrame_bankVB32 retFrame_brbeOffR retFrame_census retFrame_cfgAt retFrame_featureAt retFrame_implParams retFrame_profInv retFrame_profOffInv retFrame_pstate retFrame_quietPend)
public section
export IsaWitness.Release.TwoRun.RetWord (retFp RetFrame RetStepInv)
export CertiFFI.Card.Rules.Release.TwoRun.RetWord (retFrame_viewKeep)
export IsaWitness.Release.TwoRun (RetWord.RetStepInv.userReady RetWord.RetFrame.stepReady RetWord.RetFrame.mem RetWord.RetFrame.off RetWord.RetFrame.user RetWord.RetFrame.btt RetWord.RetFrame.edesrZero RetWord.RetFrame.emulatorOff RetWord.RetStepInv.and RetWord.RetStepInv.of_parts)
export IsaWitness.Release.TwoRun.RetWord (retFrame_agree retFrame_featureAt retFrame_implParams retFrame_census retFrame_profInv retFrame_profOffInv retFrame_quietPend retFrame_cfgAt RetBase retBase_stepInv retFrame_brbeOffR retFrame_pstate retFrame_bank64 retFrame_bank32 retFrame_bank128 retFrame_bankVB32 retFrame_bankIntId retFrame_bankSignal retFrame_bankBool)
export CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.RetWordWitness (retBase_stK retWord_nonvacuous)
