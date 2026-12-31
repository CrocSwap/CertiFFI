/- SPDX-License-Identifier: Apache-2.0 -/
import OpenDoor.pick_next
import OpenDoor.pick_next.Paths
import OpenDoor.twice
import CertiFFI.Card.Entry.CallSafety.JointStack
import CertiFFI.Card.Entry.CallSafety.JointClaim
import CertiFFI.Card.Entry.CallSafety.AnywhereConstants
noncomputable section
namespace OpenDoor.pick_next
open CertiFFI.Card.Entry CertiFFI.Card.Entry.CallSafety CertiFFI.Card.Entry.CallSafety.Claim CertiFFI.Card.Entry.CallSafety.Claim.Memory CertiFFI.Card.Entry.CallSafety.Claim.Joint
set_option autoImplicit false

/-- The constant table: 3, 5, 7, 11, four bytes each. -/
def table : Constant := ⟨0x5f8, [3#8, 0#8, 0#8, 0#8, 5#8, 0#8, 0#8, 0#8, 7#8, 0#8, 0#8, 0#8, 11#8, 0#8, 0#8, 0#8]⟩
/-- `last`: one number of 32 bits. The function changes it. -/
def last : Variable := ⟨"last", 0x2000c, 4, [⟨0, 4, 1, []⟩], true⟩
abbrev header : Header := { code, reaches := fun base => [twice.code base], signs := true, data := [table], vars := [last], free18 := true, kept := 18, answer := .bits 0 0 32 }
def entry (x : BitVec 64) : BitVec 32 := if x.extractLsb' 0 2 = 0#2 then 3 else if x.extractLsb' 0 2 = 1#2 then 5 else if x.extractLsb' 0 2 = 2#2 then 7 else 11
/-- The answer is twice the entry and 1; `last` has grown by the entry. -/
def value (c : header.Seen) (m : header.Held) : End header :=
  .returns ⟨entry (c.x 0) + entry (c.x 0) + 1, (), ⟨(), (), ((#v[m.vars.1.1[0] + entry (c.x 0)], ()), ()), (), (), ()⟩, []⟩
end OpenDoor.pick_next
end
