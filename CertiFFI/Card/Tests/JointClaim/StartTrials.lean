/- SPDX-License-Identifier: Apache-2.0 -/
import CertiFFI.Card.Entry.CallSafety.SaidListed
import CertiFFI.Card.Entry.CallSafety.StartFacts
import CertiFFI.Card.Entry.CallSafety.StartKept
import CertiFFI.Card.Entry.CallSafety.JointHandedFrom
import CertiFFI.Card.Entry.CallSafety.JointHandedUnless

noncomputable section
namespace CertiFFI.Card.Entry.CallSafety.Claim.Joint.StartTrials
open CertiFFI.Card.Entry.CallSafety.Claim.Memory

def slot : Block := ⟨.start 8, 8, 8, [⟨0,8,1,[]⟩], .read, false, false⟩
def ptr : Place := .stored (.start 8) 0
def target : Block := { slot with place := ptr }
def good : Header where
  code := fun base => ⟨base, ⟨0, 1, fun _ => 0xd503201f, fun _ => .nop, fun _ => .next 1⟩, fun _ => 4⟩
  blocks := [slot, target]
  kept := 18
  answer := .void

def call (place : Entry) (bs : List Block) : Assumption where
  entry := place
  room := 0
  calls := [0]
  says := .described { blocks := bs, answer := .void, allowed := fun _ _ => True }

def test (b : Block) : Bool := ({ good with blocks := [b] } : Header).sound 0
def assume (a : Assumption) : Bool := ({ good with assumed := [a] } : Header).sound 0
def array (p : Place) (l : Length) : Bool :=
  ({ good with blocks := [slot], arrays := [⟨1, p, l, .read⟩] } : Header).sound 0

set_option maxRecDepth 4096
set_option maxHeartbeats 800000
theorem accepted : good.sound 0 = true := by decide
theorem control : assume (call (.at_ 16) []) = true := by decide
-- A called function whose address stands in the loader's table, or in a struct to which a pointer in the file leads, or one struct further.
def deep1 : Block := { slot with place := .stored ptr 0 }
def assumeIn (bs : List Block) (as_ : List Assumption) : Bool := ({ good with blocks := bs, assumed := as_ } : Header).sound 0
theorem table : assumeIn [slot] [call (.behind ptr) []] = true := by decide
theorem struct : assumeIn [slot, target] [call (.behind (.stored ptr 0)) []] = true := by decide
theorem deepBlock : assumeIn [slot, target, deep1] [] = true := by decide
theorem deepEntry : assumeIn [slot, target, deep1] [call (.behind (.stored (.stored ptr 0) 0)) []] = true := by decide
-- Wrong: the struct, or the 8 bytes in the file, are not in the header; a step is left out; no pointer stands there; the place in the file itself as code; one place twice.
theorem noStruct : assumeIn [slot] [call (.behind (.stored ptr 0)) []] = false := by decide
theorem noTable : assumeIn [] [call (.behind ptr) []] = false := by decide
theorem stepLeftOut : assumeIn [slot, deep1] [] = false := by decide
theorem tableOffset : assumeIn [slot] [call (.behind (.stored (.start 8) 8)) []] = false := by decide
theorem structOffset : assumeIn [slot, target] [call (.behind (.stored ptr 8)) []] = false := by decide
theorem placeItself : assumeIn [slot] [call (.behind (.start 8)) []] = false := by decide
theorem samePlaceTwice : assumeIn [slot] [call (.behind ptr) [], { call (.behind ptr) [] with calls := [4] }] = false := by decide
-- Wrong: the struct further on is written, or may be NULL; an array where the 8 bytes stand; a description that itself counts from the first instruction.
theorem deepWritten : assumeIn [slot, target, { deep1 with use := .update }] [] = false := by decide
theorem deepNull : assumeIn [slot, target, { deep1 with null := true }] [] = false := by decide
theorem deepArrayInTable : ({ good with blocks := [slot, target], arrays := [⟨1, .stored (.start 8) 8, .fixed 8, .read⟩] } : Header).sound 0 = false := by decide
theorem describedStill : assumeIn [slot] [call (.behind ptr) [slot]] = false := by decide
theorem handed : handedSound [slot] [(.stored (.start 8) 0, 8)] = false := by decide
theorem described : assume (call (.at_ 16) [slot]) = false := by decide
theorem update : test {slot with use := .update} = false := by decide
theorem fill : test {slot with use := .fill} = false := by decide
theorem scratch : test {slot with use := .scratch} = false := by decide
theorem wide : test {slot with size := 16} = false := by decide
theorem limit : test {slot with parts := [⟨0,8,1,[(1,32)]⟩]} = false := by decide
theorem storedOffset : ({good with blocks := [slot, {target with place := .stored (.start 8) 8}]} : Header).sound 0 = false := by decide
theorem afterOffset : test {slot with place := .after (.start 8) 8} = false := by decide
theorem slotArray : array (.start 8) (.fixed 8) = false := by decide
theorem defaultOff : Works.headerSound [slot] [] [] [] 18 .void [] 0 = false := by decide
theorem regLength : array ptr (.reg 0) = false := by decide
theorem givenLength : array ptr .given = false := by decide
theorem targetArray : array ptr (.fixed 8) = true := by decide
theorem length : array (.reg 1) (.computed (.stored (.start 8) 0 8 false) 0 1 1) = false := by decide
theorem deep : (Place.plus (.reg 1) (.before (.after ptr 8) 8) 0 8).startOK = false := by decide
theorem nullableSlot : test {slot with null := true} = false := by decide
theorem looseSlot : test {slot with loose := true} = false := by decide
theorem targetWrite : ({good with blocks := [slot,{target with use := .update}]} : Header).sound 0 = false := by decide
theorem meet : ({good with meet := [(1, 3, .any)], blocks := [slot, target, {target with place := .reg 0, use := .update}]} : Header).sound 0 = false := by decide
theorem unlessField : unlessSound [slot,target] [(.reg 0,8)] [(.reg 0,ptr,1)] = false := by decide
theorem key : handedFromSound good [.at_ ptr 8] = false := by decide
theorem computedField : handedFromSound good [.computed { pointer := .reg 0, size := { each := some (1, .field ⟨ptr,0,8⟩) } }] = false := by decide
#print axioms CertiFFI.Card.Entry.CallSafety.Claim.Joint.start_address
#print axioms CertiFFI.Card.Entry.CallSafety.Claim.Joint.start_there
#print axioms CertiFFI.Card.Entry.CallSafety.Claim.Joint.moving_old
#print axioms CertiFFI.Card.Entry.CallSafety.Claim.Joint.staying_old
#print axioms CertiFFI.Card.Entry.CallSafety.Claim.Joint.sound_old
#print axioms CertiFFI.Card.Entry.CallSafety.Claim.Joint.start_kept
#print axioms accepted
#print axioms control
#print axioms table
#print axioms struct
#print axioms deepBlock
#print axioms deepEntry
#print axioms noStruct
#print axioms noTable
#print axioms stepLeftOut
#print axioms tableOffset
#print axioms structOffset
#print axioms placeItself
#print axioms samePlaceTwice
#print axioms deepWritten
#print axioms deepNull
#print axioms deepArrayInTable
#print axioms describedStill
#print axioms handed
#print axioms described
#print axioms update
#print axioms fill
#print axioms scratch
#print axioms wide
#print axioms limit
#print axioms storedOffset
#print axioms afterOffset
#print axioms slotArray
#print axioms defaultOff
#print axioms CertiFFI.Card.Entry.CallSafety.Said.Listed.Path.noStart
#print axioms regLength
#print axioms givenLength
#print axioms targetArray
#print axioms length
#print axioms deep
#print axioms nullableSlot
#print axioms looseSlot
#print axioms targetWrite
#print axioms meet
#print axioms unlessField
#print axioms key
#print axioms computedField
end CertiFFI.Card.Entry.CallSafety.Claim.Joint.StartTrials
end
