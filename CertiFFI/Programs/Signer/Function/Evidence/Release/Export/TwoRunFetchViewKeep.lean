/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.FetchViewKeep
public import CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.FetchViewKeepWitness

/-!
# [X] `Release.Export.TwoRunFetchViewKeep`: the fetch's AF update keeps the EL0 views

Exports `Release.TwoRun.FetchViewKeep` (D2122 T6 (3) G1): a fetch at `s` whose walk has the single
allowed result `(pa, upd)`, ending in `t` (the fetch's registers, the leaf update applied to
memory), gives `ViewKeep s t` under `ReadDescDisjoint s` alone (`fetch_viewKeep`). Its witnesses
(`Release.TwoRun.FetchViewKeepWitness`): every hypothesis jointly at the real fetch from
`LtbCt0Witness.stK true` (`upd = none`, `stC_fetch_noUpd`) and at `IscVarWAF.stAF` (AF = 0, a real
AF write). Not a CT0 claim.
-/

public section
export CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.FetchViewKeep (fetch_viewKeep)
export CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.FetchViewKeepWitness (
  fetch_viewKeep_witness fetch_viewKeep_witness_af stC_fetch_noUpd fetch_viewKeep_joint)
