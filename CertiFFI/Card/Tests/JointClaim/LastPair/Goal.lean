/- SPDX-License-Identifier: Apache-2.0 -/
import CertiFFI.Card.Entry.CallSafety.JointClaim
import CertiFFI.Card.Tests.JointClaim.LastPair.Code
import CertiFFI.Card.Tests.JointClaim.LastPair.SizeCode
/-! Our own example, `unsigned long last_pair(const unsigned char *p)`: a record that may begin at ANY byte. Its first two bytes hold its size, these two included. The function returns the last two bytes of the record as a number,
and 0 if nothing stands behind the size. Two loads of two bytes start at any address: one in `last_pair`, one in the called `record_size`. Nothing is assumed about a foreign function. (crypto-b87c) -/
noncomputable section
namespace CertiFFI.Card.Tests.LastPair
open CertiFFI.Card.Entry CertiFFI.Card.Entry.CallSafety CertiFFI.Card.Entry.CallSafety.Claim CertiFFI.Card.Entry.CallSafety.Claim.Memory CertiFFI.Card.Entry.CallSafety.Claim.Joint
set_option autoImplicit false

abbrev Bytes8 : Type := List (BitVec (1 * 8))
def byte (xs : Bytes8) (i : Nat) : Nat := (xs[i]?.map BitVec.toNat).getD 0
/-- Two bytes as a number, the lowest first. -/
def number16 (xs : Bytes8) (i : Nat) : Nat := byte xs i + 256 * byte xs (i + 1)
/-- How long the record is: its first two bytes say it. -/
def long (xs : Bytes8) : Option Nat := if xs.length < 2 then none else some (number16 xs 0)
/-- x0: the record. It is only read. -/
def record : CodedArg := ⟨.reg 0, long⟩
/-- The last two bytes as a number; 0 if there are not two bytes behind the size. -/
def last (xs : Bytes8) : BitVec 64 := if xs.length < 4 then 0#64 else BitVec.ofNat 64 (number16 xs (xs.length - 2))
/-- Six bytes: the size 6, then 1, 2, 3, 4. -/
def small : Bytes8 := [6, 0, 1, 2, 3, 4].map (BitVec.ofNat _)
theorem small_last : long small = some small.length ∧ last small = 0x0403#64 := by decide
/-- Nothing behind the size, and one byte behind it. -/
theorem short_last : long [2#8, 0#8] = some 2 ∧ last [2#8, 0#8] = 0#64 ∧ long [3#8, 0#8, 9#8] = some 3 ∧ last [3#8, 0#8, 9#8] = 0#64 := by decide
/-- A record that says 6 and has 5 bytes is not complete. -/
theorem cut_off : long (small.take 5) ≠ some (small.take 5).length := by decide

abbrev header : Header :=
  { code := fun base => code base, reaches := fun base => [Size.code base], coded := [record], free18 := true, kept := 18, answer := .bits 0 0 64 }
def value (_ : header.Seen) (m : header.Held) : End header := .returns ⟨last m.coded.1, (), ⟨(), (), (), (), (), ()⟩, []⟩
theorem sound : header.sound 16 = true := rfl
/-- THE STATEMENT, for every load address and every complete record of up to 65535 bytes. 16 bytes of stack. -/
def Statement : Prop := CertifiedJoint header (Choice := Unit) .anywhere .back (fun _ => ()) [] [] (fun _ _ => True) (fun _ _ => 16) 16 none (fun _ => exactly value)
/-- The alignments in version 8's form: with `coded`, the two loads may state 1. -/
theorem aligned8 : Load.All .anywhere fun base => alignedIn header.coded header.arrays (header.code base) (header.reaches base) = true := fun _ _ _ => by rfl
#print axioms aligned8
#print axioms small_last
end CertiFFI.Card.Tests.LastPair
end
