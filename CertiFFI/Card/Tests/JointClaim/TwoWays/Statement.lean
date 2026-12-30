/- SPDX-License-Identifier: Apache-2.0 -/
import CertiFFI.Card.Entry.CallSafety.JointClaim
import CertiFFI.Card.Entry.CallSafety.LibraryByHand
import CertiFFI.Card.Tests.JointClaim.TwoWays.Code
import CertiFFI.Card.Tests.JointClaim.TwoWays.Paths
import CertiFFI.Card.Entry.CallSafety.TransferOps
import CertiFFI.Card.Entry.CallSafety.LoopScalar
/-! Our own example, `two_ways` (two_ways.c): ONE function, `tenfold`, assumed TWICE, each time with its own description and its own place. At the first call: only for 1, and the answer is 10. At the second: only for 2, and the answer is 20. two_ways() = 20.
Both entries begin at one address. The place of the call tells which description is meant, see `Header.Distinct`. -/
noncomputable section
namespace CertiFFI.Card.Tests.TwoWays
open CertiFFI.Card.Entry CertiFFI.Card.Entry.CallSafety IsaWitness.Release.Export.Entry.CallSafety
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep
open CertiFFI.Card.Walk.CalleeFrame CertiFFI.Card.Rules.Release.Export IsaWitness.Release.Export
open CertiFFI.Card.Entry.CallSafety.Claim CertiFFI.Card.Entry.CallSafety.Claim.Memory CertiFFI.Card.Entry.CallSafety.Claim.Joint
open IsaWitness.Std IsaWitness.Std.Cycle
open KitMem (InFootX Untagged)
set_option autoImplicit false

/-- `tenfold`, for ONE number `n` in w0. Nothing is said about any other number. -/
def says (n : BitVec 32) : Described := { inputs := [⟨0, 0, 32, []⟩], answer := .bits 0 0 32, allowed := fun c _ => (c.x 0).extractLsb' 0 32 = n }
def answer (n : BitVec 32) : Gives (says n).answer (says n).float (says n).blocks (says n).arrays (says n).vars (says n).errno := ⟨10#32 * n, (), ⟨(), (), (), (), (), ()⟩, []⟩
def model (n : BitVec 32) : (says n).Model := exactly fun _ _ => answer n
/-- 512 bytes of stack are the author's number. -/
def tenfold (n : BitVec 32) (place : Nat) : Assumption := { entry := .at_ 0x10000840, room := 512, calls := [place], says := .described (says n) }
abbrev header : Header := { code := fun _ => code, assumed := [tenfold 1 0x100007fc, tenfold 2 0x10000804], free18 := true, kept := 18, answer := .bits 0 0 32 }
def models : Models header.assumed := (model 1, model 2, ())
def value (_ : header.Seen) (_ : header.Held) : End header := .returns ⟨20#32, (), ⟨(), (), (), (), (), ()⟩, []⟩
theorem fair_one (n : BitVec 32) : Says.Fair (.described (says n)) (model n) := by
  refine ⟨fun _ h => absurd h List.not_mem_nil, fun _ _ _ => ⟨⟨_, rfl⟩, fun _ _ => ⟨trivial, trivial, trivial⟩⟩, ?_⟩
  intro c c' m m' a _ _ _ _ _ _
  have x0 : (c.x 0).extractLsb' 0 32 = (c'.x 0).extractLsb' 0 32 := a.1 ⟨0, 0, 32, []⟩ (List.mem_singleton.mpr rfl)
  exact ⟨rfl, by show ((c.x 0).extractLsb' 0 32 = n) = ((c'.x 0).extractLsb' 0 32 = n); rw [x0]⟩
end CertiFFI.Card.Tests.TwoWays
end
