/- SPDX-License-Identifier: Apache-2.0 -/
import CertiFFI.Card.Tests.JointClaim.Pointed.OpenIt.Proof
/-! Wrong statements about the way to a function's address, each the header of `open_it` with one thing changed. Lean refuses them by the form of the header (`sound`).
`OpenIt.sound` says that the unchanged header is accepted. -/

noncomputable section
namespace CertiFFI.Card.Tests.Pointed.WrongPointers
open CertiFFI.Card.Entry.CallSafety.Claim CertiFFI.Card.Entry.CallSafety.Claim.Memory CertiFFI.Card.Entry.CallSafety.Claim.Joint
open OpenIt
set_option maxRecDepth 16000
set_option maxHeartbeats 4000000

def withBlocks (bs : List Block) : Header := { header with blocks := bs }
theorem unchanged : (withBlocks [b0, b1, b2, b3]).sound 528 = true := by decide +kernel
/-- WRONG: the struct in which the address stands is missing in `blocks`, so nothing says that it may be read. -/
theorem missing : (withBlocks [b0, b1, b2]).sound 528 = false := by decide +kernel
/-- WRONG: our function may change the variable through which the address is found. -/
theorem writable : (withBlocks [b0, { b1 with use := .update }, b2, b3]).sound 528 = false := by decide +kernel
/-- WRONG: the pointer to the last struct may be NULL, and the address is read behind it all the same. -/
theorem null : (withBlocks [b0, b1, b2, { b3 with null := true }]).sound 528 = false := by decide +kernel
end CertiFFI.Card.Tests.Pointed.WrongPointers
end
