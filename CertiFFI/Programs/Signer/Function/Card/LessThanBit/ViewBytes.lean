/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Card.LessThanBit.Defs

@[expose] public section
namespace CertiFFI.Programs.Signer.Function.Card.LessThanBit
set_option autoImplicit false

/-- The four little-endian bytes of an instruction word. -/
def wordBytes (w : BitVec 32) : List (BitVec 8) :=
  [w.extractLsb' 0 8, w.extractLsb' 8 8, w.extractLsb' 16 8, w.extractLsb' 24 8]

/-- The body's code: the little-endian bytes of `words 0 … words 34`. -/
def codeBytes : List (BitVec 8) := (List.range 35).flatMap fun k => wordBytes (words k)

end CertiFFI.Programs.Signer.Function.Card.LessThanBit
