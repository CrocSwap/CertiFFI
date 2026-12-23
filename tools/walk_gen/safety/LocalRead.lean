/- SPDX-License-Identifier: Apache-2.0 -/
import CertiFFI.Card.Entry.CallSafety.LocalValues

open CertiFFI.Card.Entry.CallSafety.LocalArray

example (v x : BitVec 64) :
    (prefixValues (fun _ => v) 2)[(x &&& 1).toNat]? = some v := by
  local_array_value

example (x : BitVec 64) :
    (prefixValues (BitVec.ofNat 64) 8)[(x &&& 7).toNat]? = some (x &&& 7) := by
  local_array_value

example (i n : Nat) (hi : i < n) :
    (prefixValues (fun _ => 0#64) n)[i]? = some 0#64 := by
  local_array_value

example (x : BitVec 64) (h : x.toNat < 12) :
    (prefixValues (BitVec.ofNat 64) 12)[x.toNat]'(by rw [prefixLength]; exact h) = x := by
  local_array_value

example (v : BitVec 64) :
    (prefixValues (fun _ => v) 1)[1]? = none := by
  local_array_value

-- A one-bit mask can still select the second, unwritten word.
example (v x : BitVec 64) (h : (x &&& 1).toNat < 1) :
    (prefixValues (fun _ => v) 1)[(x &&& 1).toNat]? = some v := by
  revert h
  fail_if_success
    have : (prefixValues (fun _ => v) 1)[(x &&& 1).toNat]? = some v := by
      local_array_value
  intro h
  local_array_value
