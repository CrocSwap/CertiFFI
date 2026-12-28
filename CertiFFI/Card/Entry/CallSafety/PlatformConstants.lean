/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Entry.CallSafety.WorksWith
public import CertiFFI.Card.Entry.CallSafety.PlatformTable
public import CertiFFI.Card.Entry.CallSafety.PlatformPages

/-! For the example call of a function with constants: the bytes of the program file stand in the start state, and all areas lie apart. -/
@[expose] public noncomputable section
namespace CertiFFI.Card.Entry.CallSafety.Platform.Linked
open CertiFFI.Card.Entry.CallSafety.Claim.Memory CertiFFI.Card.Rules.Release.Export CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep
set_option autoImplicit false

/-- `ok` is a question about numbers only: the pages are there, and the bytes of the start state are those of the constants. -/
theorem fileData [d : SynCore.Input] (m : Mapping) (entry : BitVec 64) (data : List Constant) (ro : d.writable = false)
    (ok : (data.all fun c => decide (c.at_ ≠ 0) && m.rangeOK c.at_ c.bytes.length &&
      decide (tableValues d.pageByte c.at_ 1 c.bytes.length = c.bytes)) = true) : FileData (state m entry) 0#64 data := by
  intro c mem
  have h := List.all_eq_true.mp ok c mem
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨some_, range⟩, same⟩ := h
  have fit : c.at_ + c.bytes.length ≤ 2^48 := by
    have r := range
    simp only [Mapping.rangeOK, Bool.and_eq_true, decide_eq_true_eq] at r
    exact r.1.2
  have there := tableInputAt (d := d) m entry c.at_ 1 c.bytes.length 1 ro (by rwa [Nat.one_mul]) (Nat.mod_one _)
  rw [same] at there
  have place : c.start 0#64 = BitVec.ofNat 64 c.at_ := BitVec.zero_add _
  have near (j : Nat) (hj : j < c.bytes.length) :
      ReadOK (state m entry) (Claim.memory (state m entry)) (BitVec.ofNat 64 c.at_ + BitVec.ofNat 64 j) 1 c.bytes[j] := by
    have r := there.read j hj
    rwa [Table.addr, Nat.one_mul] at r
  rw [place]
  refine ⟨fun zero => ?_, ?_, ⟨⟨?_, fun j hj => ?_⟩, fun j hj => ?_⟩, fun i hi => ?_⟩
  · have n := congrArg BitVec.toNat zero
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at n
    exact some_ n
  · show 0 + c.at_ + c.bytes.length ≤ 2^55
    omega
  · rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    omega
  · simpa using (near j hj).normal 0 (by decide)
  · have b := (near j hj).bytes 0 (by decide)
    rw [BitVec.add_zero] at b
    exact Option.isSome_iff_exists.mpr ⟨_, b⟩
  · rw [List.getElem?_eq_getElem hi]
    exact (there.read i hi).bytes

namespace Mapping
open IsaWitness.Std.Translate IsaWitness.Std.Release IsaWitness.Release.Instruction.Translation

/-- Walk once at the start of each page, including an unaligned first page. -/
def readPagesOK (m : Mapping) (base size : Nat) : Bool :=
  m.checked && decide (base + size ≤ 2^48) &&
    match cfgAt SynCore.base 0#64 with
    | none => false
    | some c => decide (12 ≤ c.iaBits ∧ 12 ≤ c.oaBits) &&
        (List.range ((base + size + 4095) / 4096 - base / 4096)).all fun p =>
          m.okByte (4096 * (base / 4096 + p)) (some c)

theorem rangeOK_of_readPagesOK {m : Mapping} {base size : Nat}
    (h : m.readPagesOK base size = true) : m.rangeOK base size = true := by
  unfold readPagesOK at h
  unfold rangeOK
  cases e : cfgAt SynCore.base 0#64 with
  | none => rw [e] at h; simp at h
  | some c =>
    rw [e] at h
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at h ⊢
    obtain ⟨⟨chk, fit⟩, ⟨ia, oa⟩, walks⟩ := h
    refine ⟨⟨chk, fit⟩, fun j hj => ?_⟩
    have walk := walks ((base + j) / 4096 - base / 4096) (by omega)
    rw [show base / 4096 + ((base + j) / 4096 - base / 4096) = (base + j) / 4096 by omega] at walk
    have w := okByte_page (k := (base + j) % 4096) walk (by omega) (by omega) (by omega) ia oa
    rwa [Nat.div_add_mod] at w
end Mapping

/-- Check the translations by page and prove the bytes agree at an arbitrary index. -/
theorem fileDataPages [d : SynCore.Input] (m : Mapping) (entry : BitVec 64) (data : List Constant)
    (ro : d.writable = false)
    (ok : (data.all fun c => decide (c.at_ ≠ 0) && m.readPagesOK c.at_ c.bytes.length) = true)
    (same : ∀ c ∈ data, ∀ (j : Nat) (hj : j < c.bytes.length), d.pageByte (c.at_ + j) = c.bytes[j]) :
    FileData (state m entry) 0#64 data := by
  apply fileData (d := d) m entry data ro
  refine List.all_eq_true.mpr fun c hc => ?_
  obtain ⟨nz, pages⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp ok c hc)
  refine Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨nz, Mapping.rangeOK_of_readPagesOK pages⟩, decide_eq_true ?_⟩
  unfold tableValues
  apply List.ext_getElem
  · simp
  intro i hi hi'
  rw [List.getElem_ofFn]
  apply BitVec.eq_of_getLsbD_eq
  intro k hk
  have one := Versions.pack_byte (fun j => d.pageByte (c.at_ + 1 * i + j)) (i := 0) (n := 1) (by decide)
  have h1 := congrArg (fun b => b.getLsbD k) (one.trans (by simpa only [Nat.one_mul, Nat.add_zero] using same c hc i hi'))
  simpa [BitVec.getLsbD_extractLsb', show k < 8 by omega] using h1

theorem agreeSelf (c : Constant) : c.agree c = true := by
  simp [Constant.agree]

/-- Areas at known addresses, in any order. -/
theorem apart_known {meet : List (Nat × Nat × Claim.Memory.Meet)} {all : List Area}
    (h : all.Pairwise fun a b => (a.start.toNat + a.size ≤ b.start.toNat ∧ b.start.toNat + b.size ≤ 2^64) ∨
      (b.start.toNat + b.size ≤ a.start.toNat ∧ a.start.toNat + a.size ≤ 2^64)) : ApartAll meet all := by
  intro i j hi hj lt
  refine .inr (.inl ?_)
  have one := List.pairwise_iff_getElem.mp h i j hi hj lt
  intro k hk
  have := all[i].start.isLt
  have := all[j].start.isLt
  rw [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]
  omega
end CertiFFI.Card.Entry.CallSafety.Platform.Linked
end
