/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.FormInventory

@[expose] public noncomputable section
open IsaWitness.Release.Export.FormInventory

set_option autoImplicit false
namespace CertiFFI.Card.Rules.Release.Export.D2049.SvebKit24
open IsaWitness.Std IsaWitness.Forms.Impl

/-- `BC.cond`'s inventory witness. -/
abbrev wBC : FormWitness Forms.Branch.BCCond.form :=
  (fullInstance.valid Forms.Branch.BCCond.form Forms.Branch.BCCond.data rfl).toWitness

/-- Its `FEAT_BTI = false` case. -/
abbrev csOff : Case Forms.Branch.BCCond.Fields :=
  IsaWitness.Std.EodCases.caseB Forms.Branch.BCCond.body Forms.Branch.BCCond.form.seeIndex [] false

end CertiFFI.Card.Rules.Release.Export.D2049.SvebKit24
