/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Entry.CallSafety.WorksWithRules

/-! The step that reads constants of the program file: what a load inside a constant gets. -/
@[expose] public noncomputable section
namespace CertiFFI.Card.Entry.CallSafety.Claim.Memory
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep
open IsaWitness.Std IsaWitness.Std.Cycle OSWitness.Machine
set_option autoImplicit false

/-- The number of `k` bytes that stands `o` bytes behind the start of the constant, lowest byte first. The kernel computes it. -/
def Constant.word (c : Constant) (o k : Nat) : BitVec (k * 8) := Versions.pack (fun j => c.bytes[o + j]?.getD 0) k

/-- A load of `k` bytes inside a constant. `V` is the memory at the load; `same`: the bytes of the constant are still those of the entry. That follows from
`ApartAll` for whatever the function has written. -/
theorem FileData.read {s : State} {base : BitVec 64} {data : List Constant} (h : FileData s base data) {c : Constant} (m : c ∈ data) {o k : Nat}
    (fit : o + k ≤ c.bytes.length) {V : Bytes} (same : ∀ q, bytes (c.start base) c.bytes.length q → V q = memory s q) :
    ReadOK s V (c.start base + BitVec.ofNat 64 o) k (c.word o k) := by
  obtain ⟨_, _, grant, words⟩ := h c m
  have low := grant.low
  refine ⟨fun j hj => ?_, fun j hj => ?_, ?_⟩
  · rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    refine (same _ ⟨o + j, by omega, rfl⟩).trans ?_
    have w := words (o + j) (by omega) 0 (by decide)
    rw [Nat.one_mul, BitVec.add_zero] at w
    rw [Constant.word, Versions.pack_byte _ hj]
    exact w.trans (congrArg some (BitVec.extractLsb'_eq_self ..))
  · rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact grant.normal _ (by omega)
  · have : (c.start base + BitVec.ofNat 64 o).toNat ≤ (c.start base).toNat + o := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat]
      have := Nat.mod_le ((c.start base).toNat + o % 2^64) (2^64)
      have := Nat.mod_le o (2^64)
      omega
    omega

/-- Entry `i` of a table with entries of `k` bytes. `i` may come from a register. -/
theorem FileData.entry {s : State} {base : BitVec 64} {data : List Constant} (h : FileData s base data) {c : Constant} (m : c ∈ data) {k n i : Nat}
    (size : c.bytes.length = k * n) (hi : i < n) {V : Bytes} (same : ∀ q, bytes (c.start base) c.bytes.length q → V q = memory s q) :
    ReadOK s V (c.start base + BitVec.ofNat 64 (k * i)) k (c.word (k * i) k) :=
  h.read m (by rw [size, ← Nat.mul_succ]; exact Nat.mul_le_mul_left k hi) same

/-- `price` of meter.c: the four entries are what the C text says. -/
example : let price : Constant := ⟨0x628, [3, 0, 10, 0, 25, 0, 70, 0]⟩
    price.fine = true ∧ (List.range 4).map (fun i => price.word (2 * i) 2) = [3#16, 10#16, 25#16, 70#16] := by decide +kernel
end CertiFFI.Card.Entry.CallSafety.Claim.Memory
end
