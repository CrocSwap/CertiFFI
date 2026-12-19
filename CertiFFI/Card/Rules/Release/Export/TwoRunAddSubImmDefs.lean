/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Grades.Interface.Relation
public import IsaWitness.Forms.Export.InstructionData.AddSubImm.Data
public import IsaWitness.Forms.Export.InstructionData.TwoRun.Labels

public section
namespace CertiFFI.Card.Rules.Release.Export.TwoRunAddSubImm
open IsaWitness.Std IsaWitness.Std.TwoRun CertiFFI.Grades
open IsaWitness.Forms.Impl.Forms.AddSubImm IsaWitness.Forms.TwoRun
set_option autoImplicit false

variable (pub : List Loc) (pubMem : Nat → Prop) (x : Fields)

/-- The output policy: `pub` without the written footprint. -/
@[expose] def outPolicy (S : Bool) : SecPolicy :=
  SecPolicy.ofLocs ((aluLab pub pubMem).drop (resultFootprint S x)).pub pubMem

end CertiFFI.Card.Rules.Release.Export.TwoRunAddSubImm
