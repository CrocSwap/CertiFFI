/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Step.Interface.Observation
public import CertiFFI.Grades.Interface.Observer

/-! Relate the single-event write erasure to the architectural grade observer. -/
public section
namespace CertiFFI.Card.Rules.Release.TwoRun
open Sail Sail.ConcurrencyInterfaceV1 ArmFull IsaWitness.Std.Leak CertiFFI.Grades

theorem eraseValue_eq_gradeEraseValue (e : Event) : eraseValue e = gradeEraseValue e := by
  cases e <;> rfl

theorem gradeEraseValue_eq : gradeEraseValue = eraseValue :=
  (funext eraseValue_eq_gradeEraseValue).symm

end CertiFFI.Card.Rules.Release.TwoRun
