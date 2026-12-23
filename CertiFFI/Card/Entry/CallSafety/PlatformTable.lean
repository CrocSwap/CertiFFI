/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Entry.CallSafety.Table
public import CertiFFI.Card.Entry.CallSafety.Versions
public import CertiFFI.Card.Entry.CallSafety.PlatformEntry

/-! Build a concrete list from the same bytes used by the entry state.
One checked range supplies the read grants for all of its elements. -/
@[expose] public noncomputable section
namespace CertiFFI.Card.Entry.CallSafety.Platform.Linked
open CertiFFI.Card.Rules.Release.Export
set_option autoImplicit false

def tableValues (page : Page) (base size extent : Nat) : List (BitVec (size * 8)) :=
  List.ofFn fun i : Fin extent => Versions.pack (fun j => page (base + size * i.val + j)) size

private theorem rangeSlice {m : Mapping} {base total : Nat} (ok : m.rangeOK base total = true)
    (off size : Nat) (fit : off + size ≤ total) :
    m.rangeOK (base + off) size = true := by
  simp only [Mapping.rangeOK, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.mem_range] at ok ⊢
  refine ⟨⟨ok.1.1, by omega⟩, ?_⟩
  intro j hj
  rw [Nat.add_assoc]
  exact ok.2 _ (by omega)

theorem tableInputAt [d : SynCore.Input] (m : Mapping) (entry : BitVec 64)
    (base size extent alignment : Nat) (ro : d.writable = false)
    (ok : m.rangeOK base (size * extent) = true) (aligned : base % alignment = 0) :
    Table.InputAt (state m entry) (BitVec.ofNat 64 base) size extent alignment
      (tableValues d.pageByte base size extent) := by
  have bound : base + size * extent ≤ 2^48 := by
    simp only [Mapping.rangeOK, Bool.and_eq_true, decide_eq_true_eq] at ok
    exact ok.1.2
  have small : (BitVec.ofNat 64 base).toNat = base := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  refine ⟨List.length_ofFn, by rw [small]; omega, by rw [small]; exact aligned, ?_⟩
  intro i hi
  have lt : i < extent := by simpa only [tableValues, List.length_ofFn] using hi
  have fit : size * i + size ≤ size * extent := by
    rw [← Nat.mul_succ]
    exact Nat.mul_le_mul_left _ lt
  simp only [Table.addr, ← BitVec.ofNat_add, tableValues, List.getElem_ofFn]
  apply readElement m entry _ _ _ ro (rangeSlice ok _ _ fit)
  intro j
  exact (Versions.pack_byte (fun k => d.pageByte (base + size * i + k)) j.isLt).symm

theorem tableInput [d : SynCore.Input] (m : Mapping) (entry : BitVec 64)
    (base size extent : Nat) (ro : d.writable = false)
    (ok : m.rangeOK base (size * extent) = true) (aligned : base % size = 0) :
    Table.Input (state m entry) (BitVec.ofNat 64 base) size extent
      (tableValues d.pageByte base size extent) :=
  tableInputAt m entry base size extent size ro ok aligned

end CertiFFI.Card.Entry.CallSafety.Platform.Linked
end
