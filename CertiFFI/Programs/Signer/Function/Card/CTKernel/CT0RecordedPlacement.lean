/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Card.CTKernel.CT0RecordedPlan
public import CertiFFI.Programs.Signer.Function.Card.CTKernel.LoadOffset

/-! The two pilot trees share one concrete plan for replay and CT0.
Each caller uses its own return sentinel, outside the lookup range. -/
@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Function.Card.CTKernel.CT0Recorded
open CertiFFI.Card.Walk CertiFFI.Card.Entry
open CertiFFI.Programs.Signer.Function.CTKernel.Gen
open CT0Route CT0Decode
set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 4000000

open CertiFFI.Programs.Signer.Function.CTKernel in
/-- Map any linked unit from a deck of placed listings. Check the actual
words as well as the object address, length and relocation. -/
theorem mappedOfMember {E : Region.Env} {base : Listing.Text → BitVec 64} {ls : List Listing.Text}
    {root unit entry : BitVec 64} {count : Nat} {words : Nat → BitVec 32}
    (code : ∀ l ∈ ls, ∀ i < l.count,
      E.code (base l + l.entry + BitVec.ofNat 64 (4 * i)) (l.words i))
    (found : ∃ l, ∃ _ : l ∈ ls, l.entry = entry ∧ l.count = count ∧ l.words = words ∧
      base l = root + unit) :
    ECDSA.Linked.mapped E root unit entry count words := by
  obtain ⟨l,mem,rfl,rfl,rfl,addr⟩ := found
  unfold ECDSA.Linked.mapped
  rw [← addr]
  exact code l mem

def listings : List Listing.Text :=
  [CtFeNorm.listing,CtGeCmov.listing,CtFeCmov.listing,CtFeIsZero.listing,CtTableSelect.listing]

def pilotPlan (c : Context) : AccessPlan := planFor c (fun _ => 8) listings

open Shared in
variable [Load] in
theorem placedRanges : ranges Shared.base listings = true := by by_distance

variable [Load] in
theorem pilotBound {c u : Context} (hc : c.base = Shared.base) (hu : u.base = c.base)
    {l : Listing.Text} (mem : l ∈ listings) :
    Bound (pilotPlan c) u l (fun _ => 8) := by
  have checked : ranges c.base listings = true := by rw [hc]; exact placedRanges
  intro k hk
  have pc : u.pc l k = c.pc l k := by
    simp only [Context.pc,ite_eq_right (Nat.ne_of_lt hk),hu]
  rw [pc]
  exact planFor_placed (align := fun _ => 8) checked mem k hk

def zeroListings : List Listing.Text := [CtFeNorm.listing,CtFeIsZero.listing]
def tableListings : List Listing.Text := [CtGeCmov.listing,CtFeCmov.listing,CtTableSelect.listing]
def zeroPlan (c : Context) : AccessPlan := planFor c (fun _ => 8) zeroListings
def tablePlan (c : Context) : AccessPlan := planFor c (fun _ => 8) tableListings

open Shared in
variable [Load] in
theorem zeroBound {c : Context} (hc : c.base = Shared.base)
    {l : Listing.Text} (mem : l ∈ zeroListings) :
    Bound (zeroPlan c) c l (fun _ => 8) :=
  planFor_placed (by rw [hc]; by_distance) mem

open Shared in
variable [Load] in
theorem tableBound {c : Context} (hc : c.base = Shared.base)
    {l : Listing.Text} (mem : l ∈ tableListings) :
    Bound (tablePlan c) c l (fun _ => 8) :=
  planFor_placed (by rw [hc]; by_distance) mem

private def supports (op : Listing.Op) : Bool :=
  match CertiFFI.Card.Entry.shape op with
  | .unsupported => false
  | .noData => pilotCheck op
  | .memory _ => pilotCheck op && pilotAlign op == 8

private def valid (l : Listing.Text) :=
  (List.range l.count).all fun i => supports (l.op i) && (l.op i).encode == l.words i

private theorem validCtFeNorm : valid CtFeNorm.listing = true := by decide +kernel
private theorem validCtGeCmov : valid CtGeCmov.listing = true := by decide +kernel
private theorem validCtFeCmov : valid CtFeCmov.listing = true := by decide +kernel
private theorem validCtFeIsZero : valid CtFeIsZero.listing = true := by decide +kernel
private theorem validCtTableSelect : valid CtTableSelect.listing = true := by decide +kernel

private theorem listed {l : Listing.Text} (mem : l ∈ listings) : valid l = true := by
  simp only [listings,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl
  · exact validCtFeNorm
  · exact validCtGeCmov
  · exact validCtFeCmov
  · exact validCtFeIsZero
  · exact validCtTableSelect

theorem partCovered (c : Context) {ls : List Listing.Text} (sub : ls ⊆ listings) :
    Covered (planFor c (fun _ => 8) ls) := by
  apply planFor_covered
  intro l mem k hk
  have h := (Bool.and_eq_true _ _).mp (List.all_eq_true.mp (listed (sub mem)) k (List.mem_range.mpr hk))
  have support := h.1
  unfold supports at support
  split at support
  · contradiction
  · exact ⟨support,.inr (by assumption)⟩
  simp only [Bool.and_eq_true,beq_iff_eq] at support
  exact ⟨support.1,.inl support.2.symm⟩

theorem pilotCovered (c : Context) : Covered (pilotPlan c) := partCovered c (fun _ h => h)

theorem zeroCovered (c : Context) : Covered (zeroPlan c) := by
  apply partCovered
  intro l mem
  simp only [zeroListings,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl <;> simp [listings]

theorem tableCovered (c : Context) : Covered (tablePlan c) := by
  apply partCovered
  intro l mem
  simp only [tableListings,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl <;> simp [listings]

end CertiFFI.Programs.Signer.Function.Card.CTKernel.CT0Recorded
end
