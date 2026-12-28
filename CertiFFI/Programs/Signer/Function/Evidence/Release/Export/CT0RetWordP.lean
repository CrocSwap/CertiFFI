/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Rules.Release.TwoRun.RetBrbeF
public import CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.RetWordPWitness

/-!
# [X] `Release.Export.CT0RetWordP`: RET word pairing from RET's instance read set (D2122 E-ret)

Supersedes `retWord_spair` (`CT0RetWord`). That rule asks `RET.data.reads ⊆ P` and
`P ⟂ CycleAmbient`, and `_EDSCR` lies in both sets, so no `P` meets its premises.
* `sret_decode_pair_offP` (`Release.TwoRun.RetPrecise`): RET's decoder pair at the profiling-off
  label from what one instance reads. The BTI test and the GCS gate are false in both runs
  (`ProfInv`); `Rn` and `Forms.Branch.branchReads` are public.
* `ret_decodeExecute_spair_offSRP`, `retWord_spairP` (`RetWordP`): the decode-execute and E-ret
  forms, with `hRd` replaced by `hrn` and `hbr`.
* D2049 (`RetWordPWitness`): `retPubW_ok`, every public-set premise true at `retPubW` (`cyclePubP`
  without `x0`, `x8`..`x14`); `retWordP_witness`, the rule at `retPubW`, `RetBase`, `SEE = -1`,
  `RET X30`, with a state meeting its start label.
Not a CT0 claim.
-/

open IsaWitness.Release.TwoRun.RetWord (retWord_spairP ret_decodeExecute_spair_offSRP)
public section
export IsaWitness.Release.TwoRun (sret_decode_pair_offP)
export IsaWitness.Release.TwoRun.RetWord (ret_decodeExecute_spair_offSRP retWord_spairP)
export CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.RetWord (retPubW retX30 retPubW_ok retWordP_witness retWordP_pair)
