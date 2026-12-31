/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Entry.CallSafety.PlatformEntry

/-! A quicker way to the static check of a word. `staticCheck` looks through the whole table of forms twice for each word, with bit vectors. Here mask and value are compared as numbers first: the four bits 25 to 28 choose one of
sixteen lists, written once, and in this list mask and value are compared; what is left, one or two forms, goes through the real test. For examples whose machine has many words of code: `Platform.Linked.valid_of_quick (by decide +kernel)`. -/
@[expose] public noncomputable section
namespace CertiFFI.Card.Entry.CallSafety.Static
open CertiFFI.Card.Rules.Release.Export
set_option autoImplicit false

open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.Release
open CertiFFI.Card.Rules.Release.Export.CycleKeepsUserSplitPT
open CertiFFI.Card.Rules.Release.Export.CycleKeepsUserSplitPL
open CertiFFI.Card.Rules.Std.Cycle
open IsaWitness.Release.Export

local instance wordScope (w : BitVec 32) : Decidable (WordOK357S w) := by
  unfold WordOK357S regFields357S read357S write357S SysGen.NotImpDefEnc NotPmxevCntrEnc NotPmuTempxtEnc NotDbgTempxtEnc NotGicTempxtEnc
  infer_instance

def near (n : Nat) (f : Form) : Bool := Nat.beq (Nat.land n f.mask.toNat) f.value.toNat
/-- Bits 25 to 28. -/
def bits4 (n : Nat) : Nat := Nat.land (Nat.shiftRight n 25) 15
/-- The forms that fit a word with `k` in bits 25 to 28, as far as these bits go. -/
def fitting (k : Nat) : List Form := allForms.filter fun f => Nat.beq (Nat.land k (bits4 f.mask.toNat)) (bits4 f.value.toNat)
def fittings : List (List Form) := (List.range 16).map fitting
def nth : List (List Form) → Nat → List Form
  | [], _ => []
  | g :: _, 0 => g
  | _ :: gs, n + 1 => nth gs n
def few (w : BitVec 32) : List Form := (nth fittings (bits4 w.toNat)).filter (near w.toNat)
theorem nth_map (f : Nat → List Form) : ∀ (l : List Nat) (n : Nat) (h : n < l.length), nth (l.map f) n = f l[n]
  | [], _, h => absurd h (Nat.not_lt_zero _)
  | _ :: _, 0, _ => rfl
  | _ :: l, n + 1, h => nth_map f l n (Nat.lt_of_succ_lt_succ h)
theorem bits4_lt (n : Nat) : bits4 n < 16 := Nat.lt_of_le_of_lt Nat.and_le_right (by decide)
theorem nth_fitting {n : Nat} (h : n < 16) : nth fittings n = fitting n := by
  rw [fittings, nth_map fitting _ n (by rw [List.length_range]; exact h), List.getElem_range]
theorem bits4_and (a b : Nat) : Nat.land (bits4 a) (bits4 b) = bits4 (Nat.land a b) := by
  show ((a >>> 25) &&& 15) &&& ((b >>> 25) &&& 15) = ((a &&& b) >>> 25) &&& 15
  apply Nat.eq_of_testBit_eq; intro i
  simp only [Nat.testBit_and, Nat.testBit_shiftRight]
  cases a.testBit (25 + i) <;> cases b.testBit (25 + i) <;> cases Nat.testBit 15 i <;> rfl
theorem near_of {f : Form} {w : BitVec 32} (h : matchesForm f w = true) : near w.toNat f = true := by
  unfold matchesForm at h
  have e := congrArg BitVec.toNat (eq_of_beq (Bool.and_eq_true_iff.mp h).1)
  rw [BitVec.toNat_and] at e
  show Nat.beq _ _ = true
  rw [Nat.beq_eq]
  exact e
theorem in_fitting {f : Form} {n : Nat} (h : near n f = true) : Nat.beq (Nat.land (bits4 n) (bits4 f.mask.toNat)) (bits4 f.value.toNat) = true := by
  have e : Nat.land n f.mask.toNat = f.value.toNat := Nat.eq_of_beq_eq_true h
  rw [bits4_and, e]; exact Nat.beq_refl _
theorem find_filter {α : Type} (q p : α → Bool) (h : ∀ a, p a = true → q a = true) : ∀ l : List α, (l.filter q).find? p = l.find? p
  | [] => rfl
  | a :: l => by
    by_cases e : q a = true
    · rw [List.filter_cons_of_pos e, List.find?_cons, List.find?_cons, find_filter q p h l]
    · have n : p a = false := by
        cases c : p a
        · rfl
        · exact absurd (h a c) e
      rw [List.filter_cons_of_neg e, List.find?_cons, n, find_filter q p h l]
theorem few_find (w : BitVec 32) (p : Form → Bool) (h : ∀ f, p f = true → near w.toNat f = true) : (few w).find? p = allForms.find? p := by
  rw [few, find_filter _ _ h, nth_fitting (bits4_lt _)]
  exact find_filter _ _ (fun f hf => in_fitting (h f hf)) _
def quickCls (w : BitVec 32) : Bool :=
  match (few w).find? (fun f => matchesForm f w) with
  | some f => (FormInventory.fullInventory f).isSome && ((few w).find? (fun g => decide (f.seeIndex < g.seeIndex) && matchesForm g w)).all (fun g => (FormInventory.fullInventory g).isSome)
  | none => false
theorem quickCls_eq (w : BitVec 32) : quickCls w = clsOk w := by
  have one : (few w).find? (fun f => matchesForm f w) = classifyForm w := few_find w _ fun _ h => near_of h
  have two (see : Int) : (few w).find? (fun g => decide (see < g.seeIndex) && matchesForm g w) = classifyFormAbove see w := few_find w _ fun _ h => near_of (Bool.and_eq_true_iff.mp h).2
  unfold quickCls clsOk
  rw [one]
  cases classifyForm w with
  | none => rfl
  | some f => simp only [two]
def quick (w : BitVec 32) : Bool := quickCls w && (!EsbWord w && (decide (WordOK357S w) && ls64Forms.all (fun g => !matchesForm g w)))
/-- What passes here passes `staticCheck`, too. -/
theorem staticCheck_of_quick {w : BitVec 32} (h : quick w = true) : staticCheck w = true := by
  simp only [quick, quickCls_eq, Bool.and_eq_true, decide_eq_true_eq] at h
  simp only [staticCheck, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨⟨⟨h.1, h.2.1⟩, h.2.2.1⟩, h.2.2.2⟩
end CertiFFI.Card.Entry.CallSafety.Static

namespace CertiFFI.Card.Entry.CallSafety.Platform.Linked
/-- `valid` with the quicker check of each word. -/
def validQuick (m : Mapping) (bytes : Page) (sites : List Nat) (ret : BitVec 64) : Bool :=
  sites.all fun i => decide (i + 4 ≤ 2^48 ∧ (i + 4 ≤ ret.toNat ∨ ret.toNat < i) ∧ i % 4 = 0) && m.rangeOK i 4 && Static.quick (wordAt bytes i)
theorem valid_of_quick {m : Mapping} {bytes : Page} {sites : List Nat} {ret : BitVec 64} (h : validQuick m bytes sites ret = true) : valid m bytes sites ret = true :=
  List.all_eq_true.mpr fun i hi => by
    have x := Bool.and_eq_true_iff.mp (List.all_eq_true.mp h i hi)
    exact Bool.and_eq_true_iff.mpr ⟨x.1, Static.staticCheck_of_quick x.2⟩
end CertiFFI.Card.Entry.CallSafety.Platform.Linked
