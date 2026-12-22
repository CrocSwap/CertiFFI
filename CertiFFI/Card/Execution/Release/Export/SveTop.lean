/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Step.Export.InstructionFacts.Cycle.Internal.CycleNoME
public import CertiFFI.Card.Execution.Release.Export.SveObserver
public import IsaWitness.Cycle.Export.SveV1.R
public import IsaWitness.Cycle.Export.InstructionFacts.Proof.SveV1.C.Body
public import IsaWitness.Cycle.Export.InstructionFacts.Proof.SveV1.C.Mid
public import IsaWitness.ModelIface.Step.Export.HalfA4
import IsaWitness.Release.Export.SveV1.Step
import IsaWitness.ModelIface.Core.Export.ModelFacts

public section
open CertiFFI.Card.Execution.Std.SveV1
open IsaWitness.Std
open IsaWitness.Std.SveV1
namespace CertiFFI.Card.Execution.Std.SveV1
open Sail ArmFull ArmFull.Functions IsaWitness.Std.Cycle IsaWitness.Std.UserView
set_option autoImplicit false
attribute [local instance] stepSupplier

theorem reachTop {real : Type} [SailReal real] {s f x : State}
    {drawn : __InstrEnc × BitVec 32} {w : BitVec 32}
    (reach : ReachExec s f x drawn w) (off : Debug.Off s)
    (clean : NoME (do
      sailTryCatch (do
        __DecodeExecute (real := real) .__A64 w
        retireEvent) (execHandler drawn.1 drawn.2)
      userEnd : SailM Unit) x)
    (safe : AvoidsSErrorAt (do
      sailTryCatch (do
        __DecodeExecute (real := real) .__A64 w
        retireEvent) (execHandler drawn.1 drawn.2)
      userEnd : SailM Unit) x) :
    NoME (__TopLevel (real := real) ()) s := by
  have good := noME_tryCatch (h := topHandler) clean fun ex t err =>
    topHandler_noME ex t fun b eq => safe b t (eq ▸ err)
  unfold NoME
  rw [reachTopEq reach off]
  exact good

/-- The queried floor may vary, provided at least one SVE row remains active. -/
theorem fetchQuery {w : BitVec 32} {k : DeltaKey} (hit : w &&& k.desc.mask = k.desc.value) :
    select w none = some (.extra k) ∧ select w (some (-1)) = some (.extra k) ∧
    ∀ floor, (∃ j, active w floor j = true) → select w floor = some (.extra k) := by
  have first := entryIff.mpr hit
  refine ⟨first, selectIff.mpr ⟨hit, by cases k <;> decide⟩, ?_⟩
  rintro floor ⟨j, hj⟩
  have act := activeHit hj
  have eq : k = j := Key.extra.inj (Option.some.inj (first.symm.trans (entryIff.mpr act.1)))
  subst j
  exact selectIff.mpr act

end CertiFFI.Card.Execution.Std.SveV1
