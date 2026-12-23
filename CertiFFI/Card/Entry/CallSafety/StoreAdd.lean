/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Entry.CallSafety.Versions

/-! Sequential word updates. Both operands are read before the store
from the same live byte map. The source may overlap the destination,
including bytes changed by an earlier iteration. -/
@[expose] public section
namespace CertiFFI.Card.Entry.CallSafety.StoreLoop
open CertiFFI.Card.Walk (Bytes patch)
open CertiFFI.Card.Entry.CallSafety.Versions
set_option autoImplicit false

def wordAt (p : BitVec 64) (i : Nat) := p + BitVec.ofNat 64 (4 * i)

def read32 (V : Bytes) (p : BitVec 64) : Option (BitVec 32) :=
  let byte := fun j => V (p + BitVec.ofNat 64 j)
  if (byte 0).isSome && (byte 1).isSome && (byte 2).isSome && (byte 3).isSome then
    some (pack (fun j => (byte j).getD 0) 4)
  else none

def write32 (V : Bytes) (p : BitVec 64) (x : BitVec 32) : Bytes :=
  patch V p 4 (fun j => x.extractLsb' (8 * j) 8)

/-- A missing operand fails the iteration. Word arithmetic wraps at 32 bits. -/
def addWords (V : Bytes) (dst src : BitVec 64) : Nat → Option Bytes
  | 0 => some V
  | i+1 => do
    let U ← addWords V dst src i
    let x ← read32 U (wordAt dst i)
    let y ← read32 U (wordAt src i)
    return write32 U (wordAt dst i) (x + y)

variable {V U : Bytes} {dst src p : BitVec 64} {n i : Nat} {x y : BitVec 32}

theorem read32_of_view (h : wordView U p 4 x) : read32 U p = some x := by
  have b (j : Nat) (hj : j < 4) := h j hj
  unfold read32
  dsimp only
  rw [ite_eq_left (by simp only [b 0 (by decide), b 1 (by decide), b 2 (by decide),
    b 3 (by decide), Option.isSome_some, Bool.and_self])]
  apply congrArg some
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  have e := pack_byte (fun k => (U (p + BitVec.ofNat 64 k)).getD 0)
    (n := 4) (i := j / 8) (by omega)
  rw [b _ (by omega), Option.getD_some] at e
  have bit := congrArg (fun v : BitVec 8 => v.getLsbD (j % 8)) e
  simpa only [BitVec.getLsbD_extractLsb', Nat.mod_lt j (by decide : 0 < 8),
    decide_true, Bool.true_and, Nat.div_add_mod] using bit

structure Add32 (V U : Bytes) (dst src : BitVec 64) (n i : Nat) : Prop where
  low : dst.toNat + 4 * n ≤ 2 ^ 55
  bound : i ≤ n
  left : Present U dst (4 * n)
  right : Present U src (4 * n)
  result : addWords V dst src i = some U
  effect : Effect V U dst (4 * i)

theorem Add32.start (low : dst.toNat + 4 * n ≤ 2 ^ 55)
    (a : Present V dst (4 * n)) (b : Present V src (4 * n)) :
    Add32 V V dst src n 0 :=
  ⟨low, Nat.zero_le _, a, b, rfl, fun _ _ => rfl⟩

/-- These are live views, including when a source word was just overwritten. -/
theorem Add32.operands (h : Add32 V U dst src n i) (hi : i < n) :
    ∃ a b : BitVec 32, wordView U (wordAt dst i) 4 a ∧ wordView U (wordAt src i) 4 b :=
  ⟨_, _, (h.left.slice (4 * i) 4 (by omega)).word, (h.right.slice (4 * i) 4 (by omega)).word⟩

private theorem presentAfter {q : BitVec 64} {k : Nat} (h : Present U q k)
    (p : BitVec 64) (g : Nat → BitVec 8) : Present (patch U p 4 g) q k := by
  intro j hj
  unfold patch
  split
  · rfl
  · exact h j hj

theorem Add32.step (h : Add32 V U dst src n i) (hi : i < n)
    (a : wordView U (wordAt dst i) 4 x) (b : wordView U (wordAt src i) 4 y) :
    Add32 V (write32 U (wordAt dst i) (x + y)) dst src n (i+1) := by
  refine ⟨h.low, hi, presentAfter h.left _ _, presentAfter h.right _ _, ?_, ?_⟩
  · simp only [addWords, h.result, Option.bind_eq_bind, Option.bind_some,
      read32_of_view a, read32_of_view b]
    rfl
  · intro q hq
    refine (Effect.ofPatch U (wordAt dst i) 4 _ q ?_).trans (h.effect q (by omega))
    have := h.low
    rw [wordAt, ← BitVec.sub_sub, BitVec.toNat_sub, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : 4 * i < 2^64)]
    omega

theorem Add32.suffix (h : Add32 V U dst src n i) :
    SameOn V U (wordAt dst i) (4 * (n - i)) := by
  intro j hj
  rw [wordAt, BitVec.add_assoc, ← BitVec.ofNat_add]
  apply h.effect
  have := h.low
  rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega : 4 * i + j < 2^64)]
  omega

end CertiFFI.Card.Entry.CallSafety.StoreLoop
end
