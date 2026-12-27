/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Rules.Std.MemModel.Bridge.RunLog

open IsaWitness.Std.MemModel.Bridge (RunStep RunTrace)
public section
namespace CertiFFI.Card.Rules.Std.MemModel.Bridge
open Sail Sail.ConcurrencyInterfaceV1
open IsaWitness.Std.MemModel IsaWitness.Std.MemModel.Bridge
open IsaWitness.Std.MemModel.Bridge.Thread
set_option autoImplicit false

/-- Byte observations list of one run step (for `.atomic`, writes ignore `obs`, so we carry the
written byte). -/
@[expose] def stepObsList : RunStep → List (BitVec 8)
  | .cycle x => List.ofFn x.obs
  | .atomic _ ws => ws.map Prod.snd

/-- Concatenated byte observations list of a run. -/
@[expose] def runObsList (R : RunTrace) : List (BitVec 8) :=
  R.steps.flatMap stepObsList

/-- The concatenated byte observations of a run, indexed by `Fin (runBs R).length`. -/
@[expose] def runObs (R : RunTrace) (i : Fin (runBs R).length) : BitVec 8 :=
  ((runObsList R)[i.val]?).getD 0

/-- The linearized single-thread `HwTrace` proof device for a run (`O-LINUX-B.md`).
Not what C2 is stated over; used by `linearize` + `obs_chain` (B3–B5). -/
@[expose] def asTrace (R : RunTrace) : HwTrace :=
  ⟨runLog R, R.init, runObs R, R.steps.all (fun | .cycle _ => true | .atomic _ _ => false) = true⟩

end CertiFFI.Card.Rules.Std.MemModel.Bridge
