/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Entry.CallSafety.PlatformStruct
public import CertiFFI.Card.Entry.CallSafety.Layout

/-! The two large checks of an example call, for long functions. `valid` and `linked` fetch every instruction out of the
memory of the example, four bytes at a time, and each byte is looked up in the whole list of instructions: for 3,000
instructions that is too much for one check. Here the memory is compared with the list once, for any list. What is left
to compute is one short question for each block of the list, and one for each page. -/
@[expose] public noncomputable section
namespace CertiFFI.Card.Entry.CallSafety.Platform.Linked
open CertiFFI.Card.Walk CertiFFI.Card.Rules.Release.Export
open IsaWitness.Release.Export.CodeFetchView
set_option autoImplicit false

/-- From address `base` on, `bytes` holds the instructions `ws`. -/
def Holds (bytes : Page) (base : Nat) (ws : List (BitVec 32)) : Prop :=
  ∀ k < ws.length, ∀ j < 4, bytes (base + 4 * k + j) = (ws[k]?.getD 0).extractLsb' (8 * j) 8

/-- The addresses of `n` instructions in a row. -/
def sitesFrom (base n : Nat) : List Nat := (List.range n).map fun k => base + 4 * k

theorem wordAt_of_holds {bytes : Page} {base : Nat} {ws : List (BitVec 32)} (h : Holds bytes base ws) {k : Nat} (hk : k < ws.length) :
    wordAt bytes (base + 4 * k) = ws[k]?.getD 0 := by
  have b0 := h k hk 0 (by decide)
  rw [Nat.add_zero] at b0
  unfold wordAt codeWord
  rw [b0, h k hk 1 (by decide), h k hk 2 (by decide), h k hk 3 (by decide)]
  -- The four bytes of an instruction, put together again.
  generalize ws[k]?.getD 0 = w
  ext i hi
  simp only [BitVec.append_eq, BitVec.getElem_cast, BitVec.getElem_append, BitVec.getElem_extractLsb']
  repeat' split
  all_goals (rw [← BitVec.getLsbD_eq_getElem]; congr 1; omega)

/-- The memory of an example, written as a list of instructions and a rest, holds the list. -/
theorem holds_of_list {bytes : Page} {base : Nat} {ws : List (BitVec 32)}
    (h : ∀ i, base ≤ i → i < base + 4 * ws.length → bytes i = (ws[(i - base) / 4]?.getD 0).extractLsb' (8 * ((i - base) % 4)) 8) :
    Holds bytes base ws := by
  intro k hk j hj
  rw [h _ (by omega) (by omega), show (base + 4 * k + j - base) / 4 = k by omega, show (base + 4 * k + j - base) % 4 = j by omega]

/-- `valid` from: the pages are mapped, the end address lies outside, and each instruction is one that the library allows. -/
theorem valid_of_words {m : Mapping} {bytes : Page} {base first pages : Nat} {ws : List (BitVec 32)} {ret : BitVec 64}
    (holds : Holds bytes base ws) (mapped : m.pagesOK first pages = true)
    (place : first ≤ base ∧ base + 4 * ws.length ≤ first + 4096 * pages ∧ base % 4 = 0 ∧ base + 4 * ws.length ≤ 2^48)
    (outside : base + 4 * ws.length ≤ ret.toNat ∨ ret.toNat < base) (static : ws.all Static.staticCheck = true) :
    valid m bytes (sitesFrom base ws.length) ret = true := by
  obtain ⟨p1, p2, p3, p4⟩ := place
  unfold valid sitesFrom
  rw [List.all_eq_true]
  intro i hi
  obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hi
  have hk := List.mem_range.mp hk
  have range := Mapping.rangeOfPages mapped (base + 4 * k - first) 4 (by omega)
  rw [show first + (base + 4 * k - first) = base + 4 * k by omega] at range
  rw [Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq, wordAt_of_holds holds hk, List.getElem?_eq_getElem hk]
  exact ⟨⟨⟨by omega, by omega, by omega⟩, range⟩, List.all_eq_true.mp static _ (List.getElem_mem hk)⟩

/-- `linked` from the list that `Paths.lean` proves of the listing (`decoded`). -/
theorem linked_of_words {bytes : Page} {base : Nat} {ws : List (BitVec 32)} {t : Listing.Text} {at_ : BitVec 64}
    (holds : Holds bytes base ws) (decoded : (List.range t.count).map t.words = ws)
    (start : (at_ + t.entry).toNat = base) (low : base + 4 * ws.length ≤ 2^48) :
    linked bytes (sitesFrom base ws.length) (Layout.pc at_ t) t.words t.count = true := by
  have len : ws.length = t.count := by rw [← decoded, List.length_map, List.length_range]
  unfold linked
  rw [List.all_eq_true]
  intro i hi
  have hi := List.mem_range.mp hi
  have pc : (Layout.pc at_ t i).toNat = base + 4 * i := by
    unfold Layout.pc
    rw [BitVec.toNat_add, start, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show 4 * i < 2^64 by omega), Nat.mod_eq_of_lt (by omega)]
  have word : ws[i]?.getD 0 = t.words i := by
    rw [← decoded, List.getElem?_map, List.getElem?_range hi]
    rfl
  rw [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, pc, wordAt_of_holds holds (by omega), word]
  exact ⟨List.mem_map.mpr ⟨i, List.mem_range.mpr (by omega), rfl⟩, rfl⟩

end CertiFFI.Card.Entry.CallSafety.Platform.Linked
