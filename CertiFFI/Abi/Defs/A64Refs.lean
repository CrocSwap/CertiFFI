/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Abi.Defs.ProgramFacts

/-! Direct PC-relative references in a packed A64 load. The scan uses
the same chunks, pieces and little-endian convention as chunkByteAt.
A register transfer has no PC-relative target in its instruction bits. -/
@[expose] public section
namespace CertiFFI.Abi.A64Refs
set_option autoImplicit false

/-- Compare the signed displacement without evaluating integer subtraction.
The high bit of the field is the sign. -/
def points (entry pc raw half scale : Nat) : Bool :=
  let i := raw % (2 * half)
  pc + scale * i == entry + (if i < half then 0 else scale * (2 * half))

def adrImm (w : Nat) : Nat := (w >>> 5) * 4 + ((w >>> 29) % 4)

/-- B/BL, both conditional branch encodings, CBZ/CBNZ and TBZ/TBNZ. -/
def direct (entry pc w : Nat) : Bool :=
  if w &&& 0x7c000000 == (5 <<< 26) then points entry pc w (1 <<< 25) 4
  else if w &&& 0xff000000 == 0x54000000 || w &&& 0x7e000000 == 0x34000000 then
    points entry pc (w >>> 5) 0x40000 4
  else w &&& 0x7e000000 == 0x36000000 && points entry pc (w >>> 5) 0x2000 4

def pageRef (entry pc w : Nat) : Bool :=
  w &&& 0x9f000000 == 0x90000000 && points (entry / 4096) (pc / 4096) (adrImm w) 0x100000 1

/-- Direct transfers, ADR and literal references to the entry and ADRP to its page. -/
def relevant (entry pc w : Nat) : Bool :=
  if w &&& 0x1c000000 == (5 <<< 26) then direct entry pc w
  else if w &&& 0x1f000000 == 0x10000000 then
    if w >>> 31 == 1 then pageRef entry pc w
    else points entry pc (adrImm w) 0x100000 1
  else w &&& 0x3b000000 == 0x18000000 && points entry pc (w >>> 5) 0x40000 4

abbrev Row := Nat × Nat

def piece (entry pc n : Nat) : Nat → List Row
  | 0 => []
  | k+1 =>
    let w := n % 2^32
    let rest := piece entry (pc+4) (n >>> 32) k
    if relevant entry pc w then (pc,w) :: rest else rest

def page (entry : Nat) : Nat → List Nat → List Row
  | _, [] => []
  | pc, n :: ns => piece entry pc n 8 ++ page entry (pc+32) ns

def scan (entry : Nat) : Nat → List (List Nat) → List Row
  | _, [] => []
  | pc, ns :: more => page entry pc ns ++ scan entry (pc+4096) more

end CertiFFI.Abi.A64Refs
