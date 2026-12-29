/- SPDX-License-Identifier: Apache-2.0 -/
module
public import OpenDoor.digits
public import CertiFFI.Card.Entry.CallSafety.Works

@[expose] public noncomputable section
namespace OpenDoor.digits
open CertiFFI.Card.Entry.CallSafety
open CertiFFI.Card.Entry.CallSafety.Claim.Memory

abbrev output : ArrayArg := ⟨1, .reg 0, .fixed 20, .update⟩

/-- Emit at least one octal digit with positive fuel. Stop at the limit even
if higher digits remain. The caller supplies fuel for the low 20 digits. -/
def lowFirst : Nat → BitVec 64 → List (BitVec 8)
  | 0, _ => []
  | fuel + 1, x =>
    let y := x >>> 3
    BitVec.ofNat 8 (48 + x.toNat % 8) :: (if y = 0 then [] else lowFirst fuel y)

def model (x : BitVec 64) (old : List (BitVec 8)) : BitVec 64 × List (BitVec 8) :=
  let ds := lowFirst 20 x
  (BitVec.ofNat 64 ds.length, ds.reverse ++ old.drop ds.length)

end OpenDoor.digits
end
