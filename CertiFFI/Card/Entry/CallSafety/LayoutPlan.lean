/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Entry.CallSafety.Layout

@[expose] public noncomputable section
namespace CertiFFI.Card.Entry.CallSafety.Layout
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Listing
set_option autoImplicit false

variable (base : Listing.Text → BitVec 64) (width : Listing.Text → Nat → Nat)

def startVA (t : Listing.Text) := (base t + t.entry).toNat

/-- Loaded ranges consist of whole aligned words below the user limit.
The base is a relocation bias and may wrap when the entry is added. -/
def live (t : Listing.Text) := decide (0 < t.count ∧ startVA base t % 4 = 0 ∧
  startVA base t + 4 * t.count ≤ 2^55)

def separated (a b : Listing.Text) := decide
  (startVA base a + 4*a.count ≤ startVA base b ∨ startVA base b + 4*b.count ≤ startVA base a)

def fits : List Listing.Text → Bool
  | [] => true
  | t :: ts => live base t && ts.all (separated base t) && fits ts

/-- Only aligned instruction starts select a row. -/
def plan : List Listing.Text → AccessPlan
  | [] => fun _ => none
  | t :: ts => fun q =>
    let k := (q.toNat - startVA base t) / 4
    if k < t.count ∧ q = pc (base t) t k then some (t.op k, width t k)
    else plan ts q

variable {base width} {ts : List Listing.Text} {t : Listing.Text}

theorem extent (ok : fits base ts = true) (mem : t ∈ ts) :
    0 < t.count ∧ startVA base t % 4 = 0 ∧ startVA base t + 4*t.count ≤ 2^55 := by
  induction ts with
  | nil => cases mem
  | cons u us ih =>
    simp only [fits, live, Bool.and_eq_true, decide_eq_true_eq] at ok
    rcases List.mem_cons.mp mem with same | rest
    · subst u; exact ok.1.1
    exact ih ok.2 rest

theorem pcNat {i : Nat} (hi : i < t.count) (top : startVA base t + 4*t.count ≤ 2^55) :
    (pc (base t) t i).toNat = startVA base t + 4 * i := by
  unfold startVA at *
  rw [pc, BitVec.toNat_add, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (show 4 * i < 2^64 by omega), Nat.mod_eq_of_lt (by omega)]

theorem selected (ok : fits base ts = true) (mem : t ∈ ts) (i : Nat) (hi : i < t.count) :
    plan base width ts (pc (base t) t i) = some (t.op i, width t i) := by
  have addr := pcNat hi (extent ok mem).2.2
  induction ts with
  | nil => cases mem
  | cons u us ih =>
    simp only [fits, Bool.and_eq_true] at ok
    rw [plan]
    rcases List.mem_cons.mp mem with same | rest
    · subst u
      have idx : ((pc (base t) t i).toNat - startVA base t) / 4 = i := by omega
      simp [idx, hi]
    · dsimp only
      split
      · rename_i hit
        have sep := List.all_eq_true.mp ok.1.2 _ rest
        have bound := ok.1.1
        simp only [separated, live, decide_eq_true_eq] at sep bound
        have eq := (congrArg BitVec.toNat hit.2).trans (pcNat hit.1 bound.2.2)
        omega
      exact ih ok.2 rest

/-- A single listing check gives both instruction validity and strictly
positive alignment. Instruction-specific access rules remain separate. -/
def rowsOK (t : Listing.Text) (w : Nat → Nat) :=
  (List.range t.count).all fun i => t.check i && decide (0 < w i)

theorem placed {E : Region.Env} (ok : fits base ts = true) (mem : t ∈ ts)
    (code : ∀ i < t.count, E.code (pc (base t) t i) (t.words i))
    (rows : rowsOK t (width t) = true) :
    Placed (plan base width ts) E (base t) t (width t) := by
  unfold rowsOK at rows
  have row (j : Nat) (hj : j ∈ List.range t.count) : t.check j = true ∧ 0 < width t j := by
    have r := List.all_eq_true.mp rows j hj
    simpa only [Bool.and_eq_true, decide_eq_true_eq] using r
  refine ⟨code, selected ok mem, ?_, ?_⟩
  · intro i hi
    exact (row i (List.mem_range.mpr hi)).2
  · intro i hi
    exact Text.valid (List.all_eq_true.mpr fun j hj => (row j hj).1) hi

end CertiFFI.Card.Entry.CallSafety.Layout
end
