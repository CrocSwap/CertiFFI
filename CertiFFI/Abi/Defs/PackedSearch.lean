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

end CertiFFI.Abi.PackedSearch
