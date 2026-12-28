/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Rules.Release.TwoRun.LdpWordNs
public import CertiFFI.Card.Rules.Release.TwoRun.LdpReadFacts
public import CertiFFI.Card.Rules.Release.TwoRun.ViewKeepRead
public import CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.LdpReadFactsWitness

/-!
# [X] `Release.Export.CT0LdpWordNs`: the card `LDP` word rule with `SPESampleSubclass` secret

* `ldpWord_spairNs` (`Release.TwoRun.LdpWordNs`): `CT0LdpWord.ldpWord_spair` with `hsys` over
  `sysReadsNs` (every system read but `SPESampleSubclass`, which a card's public set cannot hold),
  the SPE tail excluded by the record's `noSPE`.
* `ldp_decodeExecute_spairWXHNs`: the underlying rule.
* `sysReadsNs`, the public-set premise's list.
* `LdpReadFacts` (`Release.TwoRun.LdpReadFacts`): the per-state facts of the paired read at the
  word's start state, their frames (same registers and memory, `choiceOcc`, `SEE`, `X[d]` with
  `d ≠ Rn`, a read walk's leaf update) and the rule's `hcall` from them.
* `readPAs_keep` (`Release.TwoRun.ViewKeepRead`): facts about every successful EL0 read PA move
  along `ViewKeep` (e.g. a card's limb PAs in its secret set, across a leaf update).
* `ldpReadFacts_stK`, `ldpReadFacts_nonvacuous`, `readPAs_keep_nonvacuous`
  (`Release.TwoRun.LdpReadFactsWitness`): D2049 witnesses at `LtbCt0Witness.stK k`.
Not a CT0 claim.
-/

open IsaWitness.Release.TwoRun.LdpReadFacts (LdpReadFacts bigEndPre_of_userCtx ldpVA_writeX64)
public section
export CertiFFI.Card.Rules.Release.TwoRun.LdpWordNs (ldpWord_spairNs ldp_decodeExecute_spairWXHNs)
export IsaWitness.Forms.TwoRun (sysReadsNs)
export CertiFFI.Card.Rules.Release.TwoRun.LdpReadFacts (ldpReadFacts_regs_mem ldpReadFacts_occ ldpReadFacts_seeSet ldpReadFacts_writeX64 ldpReadFacts_leafUpdate ldpReadFacts_hcall)
export IsaWitness.Release.TwoRun.LdpReadFacts (LdpReadFacts ldpVA_writeX64 bigEndPre_of_userCtx)
export CertiFFI.Card.Rules.Release.TwoRun.ViewKeepRead (rdAcc readOk_back readPAs_keep)
export CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.LdpReadFactsWitness (ldpReadFacts_stK ldpReadFacts_nonvacuous
  readPAs_keep_nonvacuous)
