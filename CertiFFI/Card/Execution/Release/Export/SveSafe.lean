/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Step.Export.InstructionFacts.Cycle.Internal.CycleSError
public import CertiFFI.Card.Execution.Release.Export.SveObserver
public import IsaWitness.Cycle.Export.SveV1.R
public import IsaWitness.Cycle.Export.InstructionFacts.Proof.SveV1.C.Body
public import IsaWitness.Cycle.Export.InstructionFacts.Proof.SveV1.C.Mid
public import IsaWitness.ModelIface.Step.Export.HalfA4
import IsaWitness.Release.Export.SveV1.Step
import IsaWitness.ModelIface.Core.Export.ModelFacts
import IsaWitness.ModelIface.Arch.Export.S4
import IsaWitness.ModelIface.Arch.Export.ArchFacts

public section
open CertiFFI.Card.Execution.Std.SveV1
open IsaWitness.Std
open IsaWitness.Std.SveV1
namespace CertiFFI.Card.Execution.Std.SveV1
open Sail ArmFull ArmFull.Functions IsaWitness.Std.Cycle IsaWitness.Std.UserView
set_option autoImplicit false
attribute [local instance] stepSupplier

theorem reachSafe {real : Type} [SailReal real] {s f x : State}
    {drawn : __InstrEnc × BitVec 32} {w : BitVec 32}
    (reach : ReachExec s f x drawn w) (off : Debug.Off s)
    (safe : AvoidsSErrorAt (do
      sailTryCatch (do
        __DecodeExecute (real := real) .__A64 w
        retireEvent) (execHandler drawn.1 drawn.2)
      userEnd : SailM Unit) x) :
    AvoidsSErrorAt (__TopLevel (real := real) ()) s := by
  intro b t
  rw [reachTopEq reach off]
  refine avoidsSErrorCatchAt (fun ex u ran => ?_) b t
  cases ex with
  | Error_SError a => exact False.elim (safe a u ran)
  | Error_ExceptionTaken _ => exact avoidsSErrorPureAt () u
  | _ => intro a v eq; cases eq

end CertiFFI.Card.Execution.Std.SveV1
