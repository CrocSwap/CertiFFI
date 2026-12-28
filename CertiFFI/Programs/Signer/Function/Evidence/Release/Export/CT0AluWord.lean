/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Bridge.Release.TwoRun.AluWord
public import CertiFFI.Card.Rules.Release.TwoRun.PubFilter
public import CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.AluWordWitness

/-!
# [X] `Release.Export.CT0AluWord`: ALU word pairing, public filter (D2122 E-alu/E-frame/E-pub)

* E-alu (`Release.TwoRun.AluWord`): `aluWord_{add,sub,and,bic,orn,orr,ubfm}`, the decode pairing
  of an ALU/UBFM word from the closure record `AluStepInv I Rd` and `SEE = -1` at the start.
* E-frame: `aluBase_stepInv` (the readiness base `AluBase` is a record for every destination) and
  `AluStepInv.and` (conjoin a part closed under the three updates).
* E-pub (`Release.TwoRun.PubFilter`): `cyclePubOK_filterE`.
* D2049 (`Release.TwoRun.AluWordWitness`): `aluWord_orn_nonvacuous`, `aluBase_stK`, `pub_ok`.
Not a CT0 claim.
-/

open IsaWitness.Release.TwoRun.PubFilter (cyclePubOK_filterE)
public section
export IsaWitness.Release.TwoRun.AluWord (AluStepInv AluBase aluBase_stepInv AluStepInv.and
  aluWord_add aluWord_sub aluWord_and aluWord_bic aluWord_orn aluWord_orr aluWord_ubfm)
export IsaWitness.Release.TwoRun.PubFilter (cyclePubOK_filterE)
export CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.AluWordWitness (aluBase_stK aluWord_orn_nonvacuous pub_ok)
