/- SPDX-License-Identifier: Apache-2.0 -/
import Init

/- The count describes the write-only destination. The source list supplies
the elements. Each equation below uses the first map default, rfl. -/
namespace MapWidths

def widen32 (_ : Nat) (xs : List (BitVec 8)) := xs.map (BitVec.setWidth 32)
def widen64 (_ : Nat) (xs : List (BitVec 8)) := xs.map (BitVec.setWidth 64)
def narrow32 (_ : Nat) (xs : List (BitVec 32)) := xs.map (BitVec.setWidth 8)
def narrow64 (_ : Nat) (xs : List (BitVec 64)) := xs.map (BitVec.setWidth 8)

example (xs : List (BitVec 8)) :
    xs.map (fun x => BitVec.setWidth 32 x) = widen32 xs.length xs := by rfl
example (xs : List (BitVec 8)) :
    xs.map (fun x => BitVec.setWidth 64 x) = widen64 xs.length xs := by rfl
example (xs : List (BitVec 32)) :
    xs.map (fun x => BitVec.setWidth 8 x) = narrow32 xs.length xs := by rfl
example (xs : List (BitVec 64)) :
    xs.map (fun x => BitVec.setWidth 8 x) = narrow64 xs.length xs := by rfl

example : widen32 2 [128, 255] = [128, 255] := by decide
example : widen64 2 [128, 255] = [128, 255] := by decide
example : narrow32 2 [256, 511] = [0, 255] := by decide
example : narrow64 2 [0x8000000000000001, 0xffffffffffffffff] = [1, 255] := by decide

end MapWidths
