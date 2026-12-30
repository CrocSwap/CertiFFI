/- SPDX-License-Identifier: Apache-2.0 -/
import CertiFFI.Card.Entry.CallSafety.JointClaim
import CertiFFI.Card.Tests.JointClaim.Zeros.Code
/-! `unsigned long zeros(const struct piece *p, unsigned long n)` of zeros.c: how many zero bytes stand in the buffers of the pieces with `kind` 0? Our own example for BUFFERS BEHIND A FIELD of each struct. No assumed function, no stack. -/
noncomputable section
namespace CertiFFI.Card.Tests.Zeros
open CertiFFI.Card.Entry.CallSafety CertiFFI.Card.Entry.CallSafety.Claim CertiFFI.Card.Entry.CallSafety.Claim.Memory CertiFFI.Card.Entry.CallSafety.Claim.Joint
open IsaWitness.Std
set_option autoImplicit false
/-- x0: `struct piece`, 16 bytes: `data` at 0, `len` at 8, `kind` at 12; x1: how many. A piece with `kind` 0 has a buffer of `len` bytes at `data`. Of the pointer of any other piece nothing is asked, and nothing behind it may be read. -/
abbrev pieces : StructArray :=
  { first := ⟨.reg 0, 16, 8, [⟨0, 8, 1, []⟩, ⟨8, 4, 1, []⟩, ⟨12, 4, 1, []⟩], .read, false, false⟩, count := .is (.reg 1), buffers := [{ pointer := 0, count := (8, 4), only := some (12, 4, [(0, 0)]) }] }
abbrev headerOf (code : Claim.Code) : Header := { code := fun _ => code, structs := [pieces], free18 := true, kept := 18, answer := .bits 0 0 64 }
abbrev header : Header := headerOf CertiFFI.Card.Tests.Zeros.code
/-- The zero bytes of one piece; a piece without a buffer adds nothing. -/
def zerosOf (p : StructRow pieces) : Nat := match p.buffers with | [some bytes] => bytes.count 0#8 | _ => 0
/-- The answer. A number of 64 bits: a larger sum would need more than 2^64 bytes read. -/
def total (ps : List (StructRow pieces)) : Nat := (ps.map zerosOf).sum
def value (_ : header.Seen) (m : header.Held) : End header := .returns ⟨BitVec.ofNat 64 (total m.structs.1), (), ⟨(), (), (), (), ((), ()), ()⟩, []⟩
/-- Every call is allowed: also 0 pieces, and then `p` may be anything. -/
abbrev allowed (_ : header.Seen) (_ : header.Held) : Prop := True
theorem sound : header.sound 0 = true := by decide +kernel
def Statement : Prop := CertifiedJoint header (Choice := Unit) .fixed .back (fun _ => ()) [] [] allowed (fun _ _ => 0) 0 none (fun _ => exactly value)
end CertiFFI.Card.Tests.Zeros
end
