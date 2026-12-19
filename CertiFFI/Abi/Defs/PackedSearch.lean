/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Abi.Defs.ProgramFacts

/-! Search for a little-endian value at every byte offset, including the
last bytes of a piece, page or scan band. Missing tail bytes are zero. -/
@[expose] public section
namespace CertiFFI.Abi.PackedSearch
set_option autoImplicit false

def pair (n next : Nat) := n % 2^256 + (next <<< 256)

def clear (target n : Nat) : Nat → Bool
  | 0 => true
  | k+1 => n % 2^32 != target && clear target (n >>> 8) k

def page (target carry : Nat) : List Nat → Bool
  | [] => true
  | n :: ns => clear target (pair n (ns.headD carry)) 32 && page target carry ns

def search (target carry : Nat) : List (List Nat) → Bool
  | [] => true
  | ns :: more => page target ((more.headD [carry]).headD 0) ns && search target carry more

def check (target : Nat) (cs : List (List Nat)) (start len : Nat) : Bool :=
  search target ((cs.getD (start + len) []).headD 0) ((cs.drop start).take len)

/-- Little-endian 64 bits starting at byte i of piece p in page c.
A short final page is padded with zeros. -/
def window (cs : List (List Nat)) (c p i : Nat) : Nat :=
  let ns := cs.getD c []
  let carry := (cs.getD (c+1) []).headD 0
  (pair (ns.getD p 0) (ns.getD (p+1) carry) >>> (8*i)) % 2^64

/-- Every page and piece up to the file length is present, with no
short interior page. -/
def shape : Nat → List (List Nat) → Bool
  | size, [] => size == 0
  | size, ns :: rest =>
      0 < size && ns.length == min 128 ((size+31)/32) && shape (size-4096) rest

end CertiFFI.Abi.PackedSearch
