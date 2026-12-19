/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Bridge.UserView.Interface.Abi
public import CertiFFI.Programs.Signer.Interface.Facts

@[expose] public section
namespace CertiFFI.Programs.Signer.Function.IsCanonicalAllocCall
open IsaWitness.Std.UserView.Abi
set_option autoImplicit false

/-- The `bl lean_alloc_small_object_core` site in `isCanonical`, its return address and the
allocator's entry, base-relative (generated `Facts` names, Doug D2177). -/
def allocBlOff : VA := BitVec.ofNat 64 Facts.decref.isCanon64

def allocRetOff : VA := BitVec.ofNat 64 Facts.scalarIsCanonicalBlLeanAllocSmallObjectCore0RetOff

def allocTgtOff : VA := BitVec.ofNat 64 Facts.allocSmall

/-- The call's displacement, `allocTgtOff - allocBlOff` (mod 2^64; negative when the allocator lies
below the call site). -/
def allocDisp : VA := allocTgtOff - allocBlOff

/-- `bl lean_alloc_small_object_core` at `allocBlOff`: the A64 `BL` encoding (opcode `0b100101` in bits
31-26, `imm26 = allocDisp / 4`) of the generated offsets. The caller ties it to the image: the word is
read at `pc` (`readLE … = some allocBlWord`). -/
def allocBlWord : Nat := (0b100101 <<< 26) + (allocDisp >>> 2).toNat % 2 ^ 26

end CertiFFI.Programs.Signer.Function.IsCanonicalAllocCall
