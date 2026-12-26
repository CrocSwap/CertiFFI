/- SPDX-License-Identifier: Apache-2.0 -/
import Lean
import CertiFFI.Card.Entry.CallSafety.Joint
import CertiFFI.Card.Entry.CallSafety.JointBranch
import CertiFFI.Card.Entry.CallSafety.JointCall
import CertiFFI.Card.Entry.CallSafety.JointCallBlocks
import CertiFFI.Card.Entry.CallSafety.JointData
import CertiFFI.Card.Entry.CallSafety.JointFollow
import CertiFFI.Card.Entry.CallSafety.JointFrame
import CertiFFI.Card.Entry.CallSafety.JointJump
import CertiFFI.Card.Entry.CallSafety.JointLocal
import CertiFFI.Card.Entry.CallSafety.JointLocalStep
import CertiFFI.Card.Entry.CallSafety.JointLow
import CertiFFI.Card.Entry.CallSafety.JointMany
import CertiFFI.Card.Entry.CallSafety.JointPathAfter
import CertiFFI.Card.Entry.CallSafety.JointPathBlocks
import CertiFFI.Card.Entry.CallSafety.JointSecond
import CertiFFI.Card.Entry.CallSafety.JointSeveral
import CertiFFI.Card.Entry.CallSafety.JointStack
import CertiFFI.Card.Entry.CallSafety.JointUnnamed
import CertiFFI.Card.Entry.CallSafety.JointWrite
import CertiFFI.Card.Entry.CallSafety.WorksEnd

/-
What it checks: every constant that Lean lists in the 19 `Joint*` files and in `WorksEnd` stands on no axiom but `propext`, `Classical.choice` and
`Quot.sound`. It stops with an error if one more comes in, if a file is not there, or if a file has no constant.
What it does not check: whether these theorems say what they should. No other regression reads that.
-/
open Lean Elab Command

/-- The modules under test. -/
def joint : List String := ["Joint", "JointBranch", "JointCall", "JointCallBlocks", "JointData", "JointFollow", "JointFrame", "JointJump", "JointLocal",
  "JointLocalStep", "JointLow", "JointMany", "JointPathAfter", "JointPathBlocks", "JointSecond", "JointSeveral", "JointStack", "JointUnnamed", "JointWrite", "WorksEnd"]

run_cmd do
  let env ← getEnv
  let mut seen : Nat := 0
  for m in joint do
    let some i := env.getModuleIdx? (`CertiFFI.Card.Entry.CallSafety ++ m.toName) | throwError "{m} is not imported"
    let names := env.header.moduleData[i]!.constNames
    if names.isEmpty then throwError "{m} has no constant"
    for n in names do
      seen := seen + 1
      for a in (← liftCoreM (collectAxioms n)) do
        unless [``propext, ``Classical.choice, ``Quot.sound].contains a do throwError "{n} stands on the axiom {a}"
  if seen < 200 then throwError "only {seen} constants: the test does not see the library"
  logInfo m!"{seen} constants in {joint.length} modules"
