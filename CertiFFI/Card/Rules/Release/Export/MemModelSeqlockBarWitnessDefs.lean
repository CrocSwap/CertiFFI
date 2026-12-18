/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Rules.Release.Export.MemModelRunB
public import CertiFFI.Card.Rules.Release.Export.MemModelSeqlockRunWitnessDefs
public import CertiFFI.Card.Rules.Std.MemModel.Bridge.RunTrace
public import CertiFFI.Card.Rules.Std.MemModel.Interface.Run
public import IsaWitness.ModelIface.Core.Interface.S1

@[expose] public section
open CertiFFI.Card.Rules.Std.MemModel
open CertiFFI.Card.Rules.Release.Export.MemModelRunB

open CertiFFI.Card.Rules.Release.Export.MemModelRunB.SailStepB

open CertiFFI.Card.Rules.Std.MemModel.Bridge
open CertiFFI.Card.Rules.Std.MemModel.Bridge.RunAgent
open CertiFFI.Card.Rules.Std.MemModel.Bridge.RunStep
open CertiFFI.Card.Rules.Std.MemModel.Bridge.RunTrace
open CertiFFI.Card.Rules.Std.MemModel.Conformance
open CertiFFI.Card.Rules.Std.MemModel.Conformance.AtomicAgent
namespace CertiFFI.Card.Rules.Release.Export.MemModelSeqlockRunWitness.Bar
set_option autoImplicit false

open CertiFFI.Card.Rules.Release.Export.MemModelRunB

open CertiFFI.Card.Rules.Release.Export.MemModelSeqlockRunWitness

/-- A bridge step lifted to a `SailStepB` (cycle start state `s0`, hardware memory `∅`). -/
def lift (s0 : IsaWitness.Std.Kit.Closure.St) : RunStep → SailStepB
  | .cycle x => .cycle x s0 ∅
  | .atomic .os ws => .atomic .os ws
  | .atomic .env ws => .atomic .env ws

/-- The seqlock witness run as a `SailRunB`. -/
def runB : SailRunB := ⟨run.init, run.steps.map (lift default)⟩

/-- The executed runs: exactly the seqlock witness run with its thread map. -/
def Exec (R : SailRunB) (t : Nat → Nat) : Prop := R = runB ∧ t = thr

end CertiFFI.Card.Rules.Release.Export.MemModelSeqlockRunWitness.Bar
