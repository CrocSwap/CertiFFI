/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Evidence.Release.Export.CalleeSummary.DecRef.Spec
/-!
# `Release.TwoRun.CalleeSummary.DecRef.Guards`: the Local path's machine facts (D2309 C3)

From an `Entry` reading (and `Local` for the page count), the facts the Local trace tests:
- `x0Base`: `X0` holds the target's base (the owned root in `X0`, `RootRelated`, unique ids);
- `rc`: the header's 32-bit `m_rc` word is `1` (`CountsRelated` of a live cell, one owned
  credit);
- `hi_other` / `hi_tag`: the header's upper 32-bit word `W` at `base + 4` has `m_other = 0`
  (bits 16-23, so `(W >>> 13) &&& 0x7f8 = 0`) and `m_tag ≤ 243` (bits 24-31, so
  `W >>> 26 ≤ 0x3c`);
- `used`: the page's `used` word is `1 + |allocated rest| ≥ 2`, so `used - 1 ≠ 0`.
-/
@[expose] public section
open IsaWitness.Std IsaWitness.ModelIface.Model IsaWitness.Std.Cycle
open CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Rep
open CertiFFI.Programs.Signer.Function.Evidence.Release.Export.CalleeSummary.DecRef
namespace CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.DecRef
open CertiFFI.Card.Rules.Release.TwoRun
open CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary
open CertiFFI.Card.Rules.Std.Cycle
set_option autoImplicit false

section
variable {α : Type} {heap : Rep.Heap α} {pg : Page} {restPages : List Page} {target : Cell α}
  {restCells : List (Cell α)} {value : α} {owner : Root} {tail : List Root} {M : Mach}
  {sp mapSlot : BitVec 64}

private theorem target_mem
    (he : Entry heap pg restPages target restCells value owner tail M sp mapSlot) :
    target ∈ heap.cells := by
  rw [he.2.2.1]; exact List.mem_cons_self

private theorem cellRel
    (he : Entry heap pg restPages target restCells value owner tail M sp mapSlot) :
    target.Related heap.roots M :=
  he.1.cells target (target_mem he)

/-- `X0` is the target's base. -/
theorem x0Base (he : Entry heap pg restPages target restCells value owner tail M sp mapSlot) :
    M.gpr.get ⟨0, by decide⟩ = target.base := by
  have tm := target_mem he
  obtain ⟨rel, -, -, -, -, -, -, roots, -, ref, ticket, -⟩ := he
  have hr := rel.roots owner (by rw [roots]; exact List.mem_cons_self)
  unfold RootRelated at hr
  rw [ref] at hr
  obtain ⟨cell, hc, hid, hread, -⟩ := hr
  have e : cell = target := eq_of_nodup_keys Cell.id heap.cells rel.objectIds cell target hc
    tm hid
  subst e
  rw [ticket] at hread
  exact hread

/-- The header's `m_rc` word is `1`. -/
theorem rc (he : Entry heap pg restPages target restCells value owner tail M sp mapSlot) :
    readLE M.mem target.base 4 = 1#32 := by
  have counts := (cellRel he).counts
  have live := he.2.2.2.2.1
  have unique := he.2.2.2.2.2.1
  simp only [Cell.CountsRelated, live] at counts
  apply BitVec.eq_of_toNat_eq
  rw [show (1#32).toNat = 1 from rfl, ← unique]
  exact counts.1

/-- The header's `m_other` byte is `0`. -/
theorem other (he : Entry heap pg restPages target restCells value owner tail M sp mapSlot) :
    readLE M.mem (target.base + 6#64) 1 = 0#8 :=
  (cellRel he).other

/-- The header's `m_tag` byte is a constructor tag (`≤ 243`). -/
theorem tag (he : Entry heap pg restPages target restCells value owner tail M sp mapSlot) :
    (readLE M.mem (target.base + 7#64) 1).toNat ≤ 243 := by
  have ht := (cellRel he).tag
  have live := he.2.2.2.2.1
  simp only [Header.read, live] at ht
  rw [ht]
  exact target.spec.ctorTag

private theorem slice_hi (m : ByteMap) (b : BitVec 64) (k : Nat) (hk : k + 1 ≤ 4) :
    readLE m (b + BitVec.ofNat 64 (4 + k)) 1 =
      (readLE m (b + 4#64) 4).extractLsb' (k * 8) 8 := by
  have h := readLE_slice m 4 1 k (b + 4#64) hk
  rw [BitVec.add_assoc, show (4#64 : BitVec 64) + BitVec.ofNat 64 k = BitVec.ofNat 64 (4 + k) by
    apply BitVec.eq_of_toNat_eq; simp] at h
  simpa using h

/-- The upper header word's `m_other` bits are `0`. -/
theorem hi_other (he : Entry heap pg restPages target restCells value owner tail M sp mapSlot) :
    (readLE M.mem (target.base + 4#64) 4).toNat / 2 ^ 16 % 256 = 0 := by
  have h := slice_hi M.mem target.base 2 (by decide)
  have o := other he
  rw [show BitVec.ofNat 64 (4 + 2) = 6#64 from rfl, o] at h
  have := congrArg BitVec.toNat h
  simp only [BitVec.extractLsb'_toNat] at this
  rw [show (0#8).toNat = 0 from rfl] at this
  have e : (readLE M.mem (target.base + 4#64) 4).toNat >>> (2 * 8) =
      (readLE M.mem (target.base + 4#64) 4).toNat / 2 ^ 16 := by
    rw [Nat.shiftRight_eq_div_pow]
  rw [e] at this
  omega

/-- The upper header word's `m_tag` bits are a constructor tag (`≤ 243`). -/
theorem hi_tag (he : Entry heap pg restPages target restCells value owner tail M sp mapSlot) :
    (readLE M.mem (target.base + 4#64) 4).toNat / 2 ^ 24 ≤ 243 := by
  have h := slice_hi M.mem target.base 3 (by decide)
  have t := tag he
  rw [show BitVec.ofNat 64 (4 + 3) = 7#64 from rfl] at h
  rw [h] at t
  simp only [BitVec.extractLsb'_toNat] at t
  have lt := (readLE M.mem (target.base + 4#64) 4).isLt
  have e : (readLE M.mem (target.base + 4#64) 4).toNat >>> (3 * 8) =
      (readLE M.mem (target.base + 4#64) 4).toNat / 2 ^ 24 := by
    rw [Nat.shiftRight_eq_div_pow]
  rw [e] at t
  have : (readLE M.mem (target.base + 4#64) 4).toNat / 2 ^ 24 < 256 := by
    rw [Nat.div_lt_iff_lt_mul (by decide)]; exact lt
  omega

end

/-- The page's `used` word is at least `2` on the Local path. -/
theorem used {α : Type} {heap : Rep.Heap α} {pg : Page} {restPages : List Page}
    {target : Cell α} {restCells : List (Cell α)} {value : α} {owner : Root} {tail : List Root}
    {M : Mach} {sp mapSlot tls : BitVec 64}
    (hl : Local α heap pg restPages target restCells value owner tail M sp mapSlot tls) :
    2 ≤ (readLE M.mem (pg.base + 16#64) 4).toNat := by
  obtain ⟨he, -, pos⟩ := hl
  have prel := he.1.pages pg (by rw [he.2.1]; exact List.mem_cons_self)
  rw [prel.used, he.2.2.1]
  have onPage := he.2.2.2.1
  simp only [Page.allocated, List.filter_cons, onPage, beq_self_eq_true, ite_true,
    List.length_cons]
  simp only [Page.allocated] at pos
  omega

end CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.DecRef
