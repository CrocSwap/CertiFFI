/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.Push.Mem
/-!
# `Release.TwoRun.CalleeSummary.Push.Cases`: the single load/store forms' cases (D2309 C1)

`STR`, `LDR`, `STRB` (unsigned offset): the form data's cases are `BtiStep.cases` of the form's
`execSpec` at the form's SEE index (`rfl`; about 25 s each to elaborate, so kept in their own
module). These are the `hc` premises of the LDST kit step lemmas.
-/
@[expose] public section
open IsaWitness.Forms.Impl
namespace CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.Push
open CertiFFI.Card.Rules.Release.Export
open IsaWitness.Release.Export

theorem cases_str : ∃ ks, Forms.LoadStore.StrImmU.data.cases =
    BtiStep.cases Forms.LoadStore.StrImmU.execSpec Forms.LoadStore.StrImmU.form.seeIndex ks :=
  ⟨_, rfl⟩

theorem cases_ldr : ∃ ks, Forms.LoadStore.LdrImmU.data.cases =
    BtiStep.cases Forms.LoadStore.LdrImmU.execSpec Forms.LoadStore.LdrImmU.form.seeIndex ks :=
  ⟨_, rfl⟩

theorem cases_strb : ∃ ks, Forms.LoadStore.StrbImmU.data.cases =
    BtiStep.cases Forms.LoadStore.StrbImmU.execSpec Forms.LoadStore.StrbImmU.form.seeIndex ks :=
  ⟨_, rfl⟩

end CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.Push
