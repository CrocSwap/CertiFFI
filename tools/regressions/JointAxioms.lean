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
import CertiFFI.Card.Entry.CallSafety.JointJumpArrays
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
import CertiFFI.Card.Entry.CallSafety.LocalIndex
import CertiFFI.Card.Entry.CallSafety.WorksEnd

/-
What it checks: every constant that Lean lists in the 20 `Joint*` files, in `LocalIndex` and in `WorksEnd` stands on no axiom but `propext`, `Classical.choice` and
`Quot.sound`. It stops with an error if one more comes in, if a file is not there, or if a file has no constant.
It also checks that `KnownCall.tailOK`, on which every theorem about a jump at the end rests, holds for one target only.
What it does not check: whether these theorems say what they should. No other regression reads that.
-/
open Lean Elab Command

/-- The modules under test. -/
def joint : List String := ["Joint", "JointBranch", "JointCall", "JointCallBlocks", "JointData", "JointFollow", "JointFrame", "JointJump", "JointJumpArrays",
  "JointLocal",
  "JointLocalStep", "JointLow", "JointMany", "JointPathAfter", "JointPathBlocks", "JointSecond", "JointSeveral", "JointStack", "JointUnnamed", "JointWrite", "LocalIndex", "WorksEnd"]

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

/-! ## The target of a jump at the end -/
namespace JumpTarget
open CertiFFI.Card.Entry.CallSafety CertiFFI.Card.Walk

/-- Whatever the listing and its place: two targets of one jump are the same. -/
theorem only_one {base a b : BitVec 64} {t : Listing.Text} {i : Nat} (first : KnownCall.tailOK base t i a = true)
    (second : KnownCall.tailOK base t i b = true) : a = b := by
  unfold KnownCall.tailOK at first second
  cases h : t.op i <;> simp_all

/-- One instruction: a jump three instructions back. -/
noncomputable def listing : Listing.Text where
  entry := 0
  count := 1
  words _ := (Listing.Op.jump 67108861).encode
  op _ := .jump 67108861
  flow i := (Listing.Op.jump 67108861).indices i
theorem right : KnownCall.tailOK 0x8000000c#64 listing 0 0x80000000#64 = true := by decide +kernel
theorem next : KnownCall.tailOK 0x8000000c#64 listing 0 0x80000004#64 = false := by decide +kernel
theorem before : KnownCall.tailOK 0x8000000c#64 listing 0 0x7ffffffc#64 = false := by decide +kernel
theorem outside : KnownCall.tailOK 0x8000000c#64 listing 1 0x80000004#64 = false := by decide +kernel
end JumpTarget
