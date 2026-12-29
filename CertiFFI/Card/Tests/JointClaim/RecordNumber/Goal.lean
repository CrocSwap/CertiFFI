/- SPDX-License-Identifier: Apache-2.0 -/
import CertiFFI.Card.Entry.CallSafety.JointClaim
import CertiFFI.Card.Tests.JointClaim.RecordNumber.Code
import CertiFFI.Card.Tests.JointClaim.RecordNumber.SizeCode
/-! Our own example, `double record_number(const unsigned char *p)`: a record that may begin at ANY byte. Its first two bytes hold its size, these two included; behind them stands a text with a zero byte. The function returns what `strtod` makes of the text,
and 0 if the size is under 3. ASSUMED, NOT PROVED: what `strtod` does, by a description of ours. The statement holds for EVERY function of a text in its place. (crypto-b87c) -/
noncomputable section
namespace CertiFFI.Card.Tests.RecordNumber
open CertiFFI.Card.Entry CertiFFI.Card.Entry.CallSafety CertiFFI.Card.Entry.CallSafety.Claim CertiFFI.Card.Entry.CallSafety.Claim.Memory CertiFFI.Card.Entry.CallSafety.Claim.Joint
set_option autoImplicit false

abbrev Bytes8 : Type := List (BitVec (1 * 8))
def byte (xs : Bytes8) (i : Nat) : Nat := (xs[i]?.map BitVec.toNat).getD 0
/-- How long the record is: its first two bytes say it, the lowest first. -/
def long (xs : Bytes8) : Option Nat := if xs.length < 2 then none else some (byte xs 0 + 256 * byte xs 1)
/-- x0: the record. It is only read. -/
def record : CodedArg := ⟨.reg 0, long⟩
/-- There is no text, or a zero byte ends it inside the record. -/
def isRecord (xs : Bytes8) : Prop := xs.length < 3 ∨ 0#8 ∈ xs.drop 2
/-- The text up to its first zero byte, this one included. -/
def text (xs : Bytes8) : Bytes8 := (xs.drop 2).takeWhile (· != 0) ++ [0]
/-- The 64 bits of the double: `strtod` of the text, and the bits of 0.0 without one. -/
def number (strtod : Bytes8 → BitVec 64) (xs : Bytes8) : BitVec 64 := if xs.length < 3 then 0#64 else strtod (text xs)
/-- Five bytes: the size 5, then "42" and a zero byte. -/
def small : Bytes8 := [5, 0, 52, 50, 0].map (BitVec.ofNat _)
theorem small_text : long small = some small.length ∧ text small = [52#8, 50#8, 0#8] ∧ 0#8 ∈ small.drop 2 := by decide
/-- What stands behind the first zero byte is not read. -/
theorem behind_zero : text [7#8, 0#8, 52#8, 0#8, 57#8, 57#8, 0#8] = [52#8, 0#8] := by decide

/-- `double strtod(const char *text, char **end)` with `end` = NULL (x1 = 0): a number that depends on the text and on nothing else. It may set `errno` and change the library's own memory. In truth it depends on the locale, too: nobody calls `setlocale`. -/
def strtodSays : Described := { arrays := [⟨1, .reg 0, .upTo [(0, 0)] none, .read⟩], inputs := [⟨1, 0, 64, []⟩], library := true, answer := .void, float := some 64, allowed := fun c _ => c.x 1 = 0#64 }
def strtodModel (strtod : Bytes8 → BitVec 64) (_ : Seen []) (m : Held [] strtodSays.arrays [] false []) : Gives .void (some 64) [] strtodSays.arrays [] := ⟨(), strtod m.arrays.1, ⟨(), ((), ()), (), (), (), ()⟩, []⟩
/-- `strtod@plt`. 16384 bytes of stack; measured with glibc 2.39: at most 1328. -/
def strtod : Assumption := { entry := .at_ 0x600, room := 16384, calls := [0x7d4], says := .described strtodSays }
abbrev header : Header :=
  { code := fun base => code base, reaches := fun base => [Size.code base], coded := [record], vectors := .float [] (some 64), assumed := [strtod], free18 := true, kept := 18, answer := .void }
def models (f : Bytes8 → BitVec 64) : Models header.assumed := (exactly (strtodModel f), ())
def value (f : Bytes8 → BitVec 64) (_ : header.Seen) (m : header.Held) : End header := .returns ⟨(), number f m.coded.1, ⟨(), (), (), (), (), ()⟩, []⟩
theorem sound : header.sound 16400 = true := rfl
/-- THE STATEMENT, for every load address, every complete record with a text, and every function `strtod` of a text. 16 bytes of stack of its own, and those of `strtod`. -/
def Statement : Prop :=
  CertifiedJoint header (Choice := Bytes8 → BitVec 64) .anywhere .back models [] [] (fun _ m => isRecord m.coded.1) (fun _ _ => 16400) 16400 none (fun f => exactly (value f))
theorem aligned8 : Load.All .anywhere fun base => alignedIn header.coded header.arrays (header.code base) (header.reaches base) = true := fun _ _ _ => by rfl
#print axioms aligned8
#print axioms small_text
end CertiFFI.Card.Tests.RecordNumber
end
