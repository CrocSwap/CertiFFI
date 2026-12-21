/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Abi.Defs.A64Refs
public import CertiFFI.Programs.Signer.Function.Runtime.Defs.SignerFacts
public import CertiFFI.Programs.Signer.Function.Card.LessThanBit.EntryBL.References

@[expose] public section
namespace CertiFFI.Programs.Signer.Function.Card.LessThanBit.EntryBL
open CertiFFI.Abi.A64Refs CertiFFI.Programs.Signer.Runtime
open SignerFacts
set_option autoImplicit false

def band (i : Nat) := scan Facts.lessThanBitOff (Facts.load1Vaddr + 4096 * (32*i))
  ((seg1.drop (32*i)).take 32)

def proposed (i : Nat) := candidateRows.filter fun r => (r.1 - Facts.load1Vaddr) / (4096 * 32) == i

def branchTarget? (pc w : Nat) : Option Int :=
  if w >>> 26 == 0x25 || w >>> 26 == 0x05 then
    let i := w &&& 0x3FFFFFF
    some ((pc : Int) + 4 * (if i ≥ 0x2000000 then (i : Int) - 0x4000000 else i))
  else none

def call (r : Row) : Bool :=
  r.2 >>> 26 == 0x25 && branchTarget? r.1 r.2 == some (Facts.lessThanBitOff : Int)

def segWord (a : Nat) : Nat :=
  let j := a - Facts.load1Vaddr
  ((seg1.getD (j / 4096) []).getD ((j % 4096) / 32) 0 >>> (32 * ((j % 32) / 4))) % 2 ^ 32

def pageAdd (r : Row) : Bool :=
  let a := segWord (r.1 + 4)
  pageRef Facts.lessThanBitOff r.1 r.2 &&
    a &&& 0xffc00000 == 0x91000000 && r.2 % 32 != 31 &&
    a % 32 == r.2 % 32 && (a >>> 5) % 32 == r.2 % 32 &&
    (a >>> 10) % 4096 != Facts.lessThanBitOff % 4096

def ok (r : Row) := call r || pageAdd r

end CertiFFI.Programs.Signer.Function.Card.LessThanBit.EntryBL
