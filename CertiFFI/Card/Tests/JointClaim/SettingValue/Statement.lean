/- SPDX-License-Identifier: Apache-2.0 -/
import CertiFFI.Card.Entry.CallSafety.JointClaim
import CertiFFI.Card.Tests.JointClaim.SettingValue.Code
/-! Our own example (settings.c): the value of the first entry with this name, or 0 if there is none. The list ends with an entry whose name is NULL. CONDITIONAL on `strcmp`: assumed, not proved.

    long setting_value(const struct setting *list, const char *name) {
      for (; list->name; list++)
        if (strcmp(list->name, name) == 0) return list->value;
      return 0;
    } -/
noncomputable section
namespace CertiFFI.Card.Tests.SettingValue
open CertiFFI.Card.Entry.CallSafety CertiFFI.Card.Entry.CallSafety.Claim CertiFFI.Card.Entry.CallSafety.Claim.Memory CertiFFI.Card.Entry.CallSafety.Claim.Joint
open IsaWitness.Std
set_option autoImplicit false

/-- x0: `struct setting { const char *name; long value; }`, 16 bytes, up to the first whose name is 0. Behind each name stands a text with its 0 byte. No tool compares this with the C type. -/
abbrev settings : StructArray := { first := ⟨.reg 0, 16, 8, [⟨0, 8, 1, []⟩, ⟨8, 8, 1, []⟩], .read, false, false⟩, count := .until 0 8 [(0, 0)], texts := [0] }
/-- x1: the name looked for, a text with its 0 byte. -/
abbrev key : ArrayArg := ⟨1, .reg 1, .upTo [(0, 0)] none, .read⟩
/-- `strcmp` at 0x10008880, called at 0x1000081c. 512 bytes of stack are the author's number. -/
abbrev strcmp : Assumption := { entry := .at_ 0x10008880, room := 512, calls := [0x1000081c], says := .library .strcmp }
abbrev header : Header :=
  { code := fun _ => code, arrays := [key], structs := [settings], assumed := [strcmp], free18 := true, kept := 18, answer := .bits 0 0 64 }
/-- The second field. -/
def valueOf (e : StructRow settings) : BitVec 64 := (show Vector (BitVec 64) 1 from e.fields.2.1)[0]
/-- What the function computes. Both texts with their 0 byte. -/
def first (key : List (BitVec 8)) : List (StructRow settings) → BitVec 64
  | [] => 0
  | e :: more => if e.texts = [key] then valueOf e else first key more
def value (_ : header.Seen) (m : header.Held) : End header :=
  .returns ⟨first m.arrays.1 m.structs.1, (), ⟨(), ((), ()), (), (), ((), ()), ()⟩, []⟩
/-- Which calls the claim is about: neither pointer is NULL. The C code asks for that, too, but for one case: the claim leaves out a NULL name also for an empty list, where the C code would allow it. -/
def allowed (c : header.Seen) (_ : header.Held) : Prop := c.x 0 ≠ 0 ∧ c.x 1 ≠ 0
/-- 32 bytes of its own stack and 512 for `strcmp`. -/
theorem sound : header.sound 544 = true := by decide +kernel
end CertiFFI.Card.Tests.SettingValue
end
