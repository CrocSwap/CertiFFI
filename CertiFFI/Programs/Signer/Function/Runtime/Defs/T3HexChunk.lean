/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Generic.Card.T3N.Steps
@[expose] public section
namespace CertiFFI.Programs.Signer.Runtime.T3
open IsaWitness.Release.Export.T3NLaunch
set_option autoImplicit false
namespace EntryHex

/-- A chunk checks the page bytes up to its boundary. A line of the
generated segment contains 92 hex characters, encoding 46 bytes. -/

def nib (c : Char) : Nat := if c.isDigit then c.toNat - 48 else c.toNat - 87
def verify : List Char → Nat → Bool
  | [], _ => true
  | [_], _ => false
  | a::b::cs, i => decide (4096 ≤ i) || (BitVec.ofNat 8 (16*nib a + nib b) == codeByte i) && verify cs (i+1)

def Good (s : String) (i n : Nat) : Prop :=
  s.length = 92*n ∧ verify s.toList i = true


end EntryHex

end CertiFFI.Programs.Signer.Runtime.T3
