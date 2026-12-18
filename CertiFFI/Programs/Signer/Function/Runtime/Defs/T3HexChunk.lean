/- SPDX-License-Identifier: Apache-2.0 -/
module
@[expose] public section
namespace CertiFFI.Programs.Signer.Runtime.T3
set_option autoImplicit false
namespace EntryHex

def nib (c : Char) : Nat := if c.isDigit then c.toNat - 48 else c.toNat - 87

/-- Check the bytes up to the end of a 4096-byte page. -/
def verify (byte : Nat → BitVec 8) : List Char → Nat → Bool
  | [], _ => true
  | [_], _ => false
  | a::b::cs, i => decide (4096 ≤ i) || (BitVec.ofNat 8 (16*nib a + nib b) == byte i) && verify byte cs (i+1)

/-- A line of the generated segment contains 92 hex characters, encoding 46 bytes. -/
def Good (byte : Nat → BitVec 8) (s : String) (i n : Nat) : Prop :=
  s.length = 92*n ∧ verify byte s.toList i = true

end EntryHex

end CertiFFI.Programs.Signer.Runtime.T3
