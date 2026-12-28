/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Entry.CallSafety.MemoryValues
public import CertiFFI.Card.Entry.CallSafety.Constants
public import CertiFFI.Card.Entry.CallSafety.TransferOps

/-! Constants of the program file among the objects of a function's memory (MemoryValues.lean): read only, at a fixed distance from the load address. These are
rules for proofs of `WorksWith`; that the bytes stand there is its premise `FileData`. -/
@[expose] public noncomputable section
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep
open CertiFFI.Card.Interrupt (SpanAt)
open IsaWitness.Std IsaWitness.Std.Cycle
set_option autoImplicit false
namespace CertiFFI.Card.Entry.CallSafety.Claim.Memory
variable {s : State} {V : Bytes} {T : List Area} {os : List Obj} {base : BitVec 64} {data : List Constant} {c : Constant}

/-- A constant as an object. Nobody writes to it, so it holds the bytes of the file during the whole call. -/
def constantObj (base : BitVec 64) (c : Constant) : Obj :=
  ⟨⟨false, c.start base, c.bytes.length⟩, fun V => StoreLoop.Words V (c.start base) 1 c.bytes, fun same old i hi =>
    (old i hi).carry (same.slice (1 * i) 1 (by show 1 * i + 1 ≤ c.bytes.length; omega))⟩
theorem constantObj_areas (base : BitVec 64) (data : List Constant) : (data.map (constantObj base)).map Obj.area = constantAreas base data := by
  simp only [List.map_map]; rfl
theorem FileData.holds (h : FileData s base data) (m : c ∈ data) : (constantObj base c).holds (memory s) := (h c m).2.2.2
theorem FileData.low (h : FileData s base data) (m : c ∈ data) :
    (constantObj base c).area.size = 0 ∨ (constantObj base c).area.start.toNat + (constantObj base c).area.size ≤ 2^55 := by
  have low := (h c m).2.1
  refine .inr ?_
  show (c.start base).toNat + c.bytes.length ≤ 2^55
  have : (c.start base).toNat ≤ base.toNat + c.at_ := by
    rw [Constant.start, BitVec.toNat_add, BitVec.toNat_ofNat]
    have := Nat.mod_le (base.toNat + c.at_ % 2^64) (2^64)
    have := Nat.mod_le c.at_ (2^64)
    omega
  omega

/-- The address of entry `i` of a table with entries of `k` bytes. A proof needs only the rules below, not this definition. -/
def entryAt (base : BitVec 64) (c : Constant) (k i : Nat) : BitVec 64 := c.start base + BitVec.ofNat 64 (k * i)
theorem entryAt_zero (base : BitVec 64) (c : Constant) (k : Nat) : c.start base = entryAt base c k 0 := by simp [entryAt]
theorem entryAt_add (base : BitVec 64) (c : Constant) (k i j : Nat) : entryAt base c k i + BitVec.ofNat 64 (k * j) = entryAt base c k (i + j) := by
  rw [entryAt, entryAt, BitVec.add_assoc, ← BitVec.ofNat_add, ← Nat.mul_add]
theorem entryAt_shift_table (base : BitVec 64) (c1 c2 : Constant) (k i : Nat) (off : BitVec 64)
    (h : c1.start base + off = c2.start base) :
    entryAt base c1 k i + off = entryAt base c2 k i := by
  rw [entryAt, entryAt, BitVec.add_assoc, BitVec.add_comm _ off, ← BitVec.add_assoc, h]
theorem entryAt_other (base : BitVec 64) (c1 c2 : Constant) (k i j : Nat) (off : BitVec 64)
    (h : c1.start base + off = c2.start base + BitVec.ofNat 64 (k * j)) :
    entryAt base c1 k i + off = entryAt base c2 k (i + j) := by
  rw [entryAt, entryAt, BitVec.add_assoc, BitVec.add_comm _ off, ← BitVec.add_assoc, h,
      BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_comm (k * j), ← Nat.mul_add]
theorem entryAt_shift (base : BitVec 64) (c : Constant) (k i : Nat) {w : Nat} (x : BitVec w) (l : Nat) (size : k = 2 ^ l) :
    entryAt base c k i + (x.setWidth 64) <<< l = entryAt base c k (i + x.toNat) := by
  rw [← entryAt_add]
  congr 1
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.shiftLeft_eq, size, Nat.mul_comm (2 ^ l), Nat.mod_mul_mod]

theorem entryAt_shift64 (base : BitVec 64) (c : Constant) (k i : Nat) (x : BitVec 64) (l : Nat) (size : k = 2 ^ l) :
    entryAt base c k i + x <<< l = entryAt base c k (i + x.toNat) := by simpa using entryAt_shift base c k i x l size
theorem entryAt_shift_more (base : BitVec 64) (c : Constant) (k i : Nat) {w : Nat} (x : BitVec w) (l more : Nat) (size : 2 ^ l = k * more) :
    entryAt base c k i + (x.setWidth 64) <<< l = entryAt base c k (i + more * x.toNat) := by
  rw [← entryAt_add]
  congr 1
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.shiftLeft_eq, Nat.mod_mul_mod, Nat.mul_comm, size, Nat.mul_assoc]
theorem entryAt_shift64_more (base : BitVec 64) (c : Constant) (k i : Nat) (x : BitVec 64) (l more : Nat) (size : 2 ^ l = k * more) :
    entryAt base c k i + x <<< l = entryAt base c k (i + more * x.toNat) := by simpa using entryAt_shift_more base c k i x l more size

section
open IsaWitness.Forms.Impl IsaWitness.Forms.Impl.Forms CertiFFI.Card.Rules.Release.Export
/-- `adrp xD, page`. The page depends on no register, so `file`, with 0 in all of them, is a statement about numbers only. -/
theorem page_address (g : Vector (BitVec 64) 31) (F : AddressRelative.Adrp.Fields) (pc sp : BitVec 64) {page : BitVec 64}
    (file : IsaWitness.Release.Export.KitL1.addrRelU true (AddressRelative.Adrp.operands F) (snapRegs pc (Vector.replicate 31 0#64) 0#64 0#4) = page) :
    IsaWitness.Release.Export.KitL1.addrRelU true (AddressRelative.Adrp.operands F) (snapRegs pc g sp 0#4) = page := file
/-- `add xD, xN, #low` behind it. -/
theorem low_address {g : Vector (BitVec 64) 31} (pc sp : BitVec 64) (rd rn : BitVec 5) (low : BitVec 12) {page place : BitVec 64} (hn : rn.toNat < 31)
    (there : g[rn.toNat] = page) (file : page + low.setWidth 64 = place) :
    (IsaWitness.Release.Export.KitL1.addSubImmU false ⟨1, rd, rn, low, 0⟩ (snapRegs pc g sp 0#4)).1 = place := by
  rw [Transfer.addImm _ _ _ _ _ _ hn, there]
  exact file
end

/-- A load of entry `i` of a table with `n` entries of `k` bytes. The only question about the program is `i < n`. `unit`: the table is aligned for such a load. -/
theorem Now.loadConstant (now : Now s T os V) (h : FileData s base data) (m : c ∈ data) (there : constantObj base c ∈ os) {k n i : Nat}
    (size : c.bytes.length = k * n) (unit : (c.start base).toNat % k = 0) {p : BitVec 64} (at_ : p = entryAt base c k i) (hi : i < n) :
    SpanAt (InAreas T) p k k ∧ ReadOK s V p k (c.word (k * i) k) := by
  subst at_
  have low : (c.start base).toNat + c.bytes.length ≤ 2^55 := by
    rcases h.low m with z | low
    · have := (h c m).2.1
      have : c.bytes.length = 0 := z
      have : (c.start base).toNat ≤ base.toNat + c.at_ := by
        rw [Constant.start, BitVec.toNat_add, BitVec.toNat_ofNat]
        have := Nat.mod_le (base.toNat + c.at_ % 2^64) (2^64)
        have := Nat.mod_le c.at_ (2^64)
        omega
      omega
    · exact low
  have fit : k * i + k ≤ k * n := by rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left k hi
  have sum : (entryAt base c k i).toNat = (c.start base).toNat + k * i := by
    rw [entryAt, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : k * i < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]
  have now' : StoreLoop.Words V (c.start base) 1 c.bytes := now.holds _ there
  have old : StoreLoop.Words (memory s) (c.start base) 1 c.bytes := h.holds m
  refine ⟨⟨by rw [sum]; omega, ?_, fun j hj => ⟨_, now.mem there, k * i + j, ?_, ?_⟩⟩, h.entry m size hi ?_⟩
  · rw [sum]
    exact Nat.mod_eq_zero_of_dvd (Nat.dvd_add (Nat.dvd_of_mod_eq_zero unit) (Nat.dvd_mul_right _ _))
  · show k * i + j < c.bytes.length
    omega
  · rw [entryAt, BitVec.add_assoc, ← BitVec.ofNat_add]; rfl
  · rintro q ⟨j, hj, rfl⟩
    have a := now' j hj 0 (by decide)
    have b := old j hj 0 (by decide)
    rw [Nat.one_mul, BitVec.add_zero] at a b
    exact a.trans b.symm
end CertiFFI.Card.Entry.CallSafety.Claim.Memory
end
