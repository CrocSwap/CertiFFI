/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Card.CTKernel.CT0Recorded
public import CertiFFI.Programs.Signer.Function.Card.CTKernel.CT0RetiredPrivacy

/-! A shared plan can contain several callers and their callees. Check each
static row once and project the operands and permissions of the actual visit. -/
open IsaWitness.Release.TwoRun.StoreFrame (Destination)
@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Function.Card.CTKernel.CT0Recorded
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Entry
open CertiFFI.Card.Rules.Release.Export.KitMem
open CertiFFI.Card.Rules.Release.TwoRun.StoreFrame
open CT0Route CT0Decode
open OSWitness.Machine OSWitness.Linux
open IsaWitness.Std IsaWitness.Std.Cycle
set_option autoImplicit false

variable {plan : AccessPlan} {E : Env} {P : BitVec 64 → Prop} {n : Nat}
  {a z : State} {c : Context}

/-- The plan selects a checked instruction and its data alignment. A row
without a data access can use the block's default alignment. -/
def Covered (plan : AccessPlan) :=
  ∀ pc op d, plan pc = some (op,d) → pilotCheck op = true ∧
    (d = pilotAlign op ∨ CertiFFI.Card.Entry.shape op = .noData)

/-- Build a plan from a collection of listings. Addresses outside their
aligned word ranges are left unmapped. The caller proves separation when
using a particular placement. -/
def lookupAt (c : Context) (width : Listing.Text → Nat → Nat) (pc : BitVec 64) :
    List Listing.Text → Option (Listing.Op × Nat)
  | [] => none
  | l :: ls =>
    let k := (pc - (c.base l + l.entry)).toNat / 4
    if k < l.count ∧ pc = c.pc l k then some (l.op k,width l k)
    else lookupAt c width pc ls

def planAt (c : Context) (width : Listing.Text → Nat → Nat) (ls : List Listing.Text) : AccessPlan :=
  fun pc => lookupAt c width pc ls

variable {ls : List Listing.Text} {width : Listing.Text → Nat → Nat} {l : Listing.Text}

/-- In-range addresses depend only on the linked bases. A caller and child
may have distinct return PCs and still use one access plan. -/
theorem planAt_congr {d : Context} (same : c.base = d.base) :
    planAt c width ls = planAt d width ls := by
  funext pc
  change lookupAt c width pc ls = lookupAt d width pc ls
  induction ls with
  | nil => rfl
  | cons t ts ih =>
    simp only [lookupAt, same, ih]
    by_cases hk : (pc - (d.base t + t.entry)).toNat / 4 < t.count
    · simp only [Context.pc, ite_eq_right (Nat.ne_of_lt hk), same]
    · simp only [hk, false_and, ite_false]

theorem planAt_hit {pc : BitVec 64} {row : Listing.Op × Nat}
    (hit : planAt c width ls pc = some row) :
    ∃ l ∈ ls, ∃ k < l.count, pc = c.pc l k ∧ (l.op k,width l k) = row := by
  change lookupAt c width pc ls = some row at hit
  induction ls with
  | nil => cases hit
  | cons t ts ih =>
    rw [lookupAt] at hit
    split at hit
    · rename_i h
      exact ⟨t,List.mem_cons_self,_,h.1,h.2,Option.some.inj hit⟩
    obtain ⟨u,mem,k,hk,eq,pos⟩ := ih hit
    exact ⟨u,List.mem_cons_of_mem _ mem,k,hk,eq,pos⟩

/-- Compatibility for producers whose alignment depends only on the opcode. -/
abbrev lookupRows (c : Context) (align : Listing.Op → Nat) :=
  lookupAt c (fun l k => align (l.op k))

def planFor (c : Context) (align : Listing.Op → Nat) (ls : List Listing.Text) : AccessPlan :=
  planAt c (fun l k => align (l.op k)) ls

variable {ls : List Listing.Text} {align : Listing.Op → Nat} {l : Listing.Text}

theorem planFor_hit {pc : BitVec 64} {row : Listing.Op × Nat}
    (hit : planFor c align ls pc = some row) :
    ∃ l ∈ ls, ∃ k < l.count, pc = c.pc l k ∧ (l.op k,align (l.op k)) = row :=
  planAt_hit (width := fun l k => align (l.op k)) hit

theorem planFor_covered
    (check : ∀ l ∈ ls, ∀ k < l.count, pilotCheck (l.op k) = true ∧
      (align (l.op k) = pilotAlign (l.op k) ∨ CertiFFI.Card.Entry.shape (l.op k) = .noData)) :
    Covered (planFor c align ls) := by
  intro pc op d hit
  obtain ⟨t,mem,k,hk,_,eq⟩ := planFor_hit hit
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
  exact check t mem k hk

theorem planAt_bound (member : l ∈ ls) (size : 4 * l.count ≤ 2^64)
    (apart : ∀ t ∈ ls, ∀ i < t.count, ∀ j < l.count, c.pc t i = c.pc l j → t = l) :
    BoundAt (planAt c width ls) c l (width l) := by
  intro k hk
  have index : (c.pc l k - (c.base l + l.entry)).toNat / 4 = k := by
    rw [Context.pc,ite_eq_right (Nat.ne_of_lt hk),BitVec.add_comm (c.base l + l.entry),BitVec.add_sub_cancel,
      BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
    omega
  change lookupAt c width (c.pc l k) ls = _
  induction ls with
  | nil => cases member
  | cons t ts ih =>
    rw [lookupAt]
    split
    · rename_i h
      obtain rfl := apart t (by simp) _ h.1 k hk h.2.symm
      rw [index]
    rename_i no
    have rest : l ∈ ts := by
      rcases List.mem_cons.mp member with rfl|h
      · rw [index] at no
        exact False.elim (no ⟨hk,rfl⟩)
      exact h
    exact ih rest (fun u hu => apart u (List.mem_cons_of_mem _ hu))

theorem planFor_bound (member : l ∈ ls) (size : 4 * l.count ≤ 2^64)
    (apart : ∀ t ∈ ls, ∀ i < t.count, ∀ j < l.count, c.pc t i = c.pc l j → t = l) :
    Bound (planFor c align ls) c l align :=
  planAt_bound (width := fun l k => align (l.op k)) member size apart

def listingStart (b : Listing.Text → BitVec 64) (l : Listing.Text) :=
  (b l + l.entry).toNat

def separateRanges (b : Listing.Text → BitVec 64) (l t : Listing.Text) :=
  decide (listingStart b l + 4*l.count ≤ listingStart b t ∨ listingStart b t + 4*t.count ≤ listingStart b l)

def ranges (b : Listing.Text → BitVec 64) : List Listing.Text → Bool
  | [] => true
  | t::ts => decide (listingStart b t + 4*t.count ≤ 2^64) && ts.all (separateRanges b t) && ranges b ts

private theorem ends (ok : ranges c.base ls = true) (mem : l ∈ ls) :
    listingStart c.base l + 4*l.count ≤ 2^64 := by
  induction ls with
  | nil => cases mem
  | cons t ts ih =>
    simp only [ranges,Bool.and_eq_true,decide_eq_true_eq] at ok
    rcases List.mem_cons.mp mem with rfl|m
    · exact ok.1.1
    exact ih ok.2 m

private theorem apart {t : Listing.Text}
    (ok : ranges c.base ls = true) (left : t ∈ ls) (right : l ∈ ls)
    (ne : t ≠ l) : separateRanges c.base t l = true := by
  induction ls with
  | nil => cases left
  | cons u us ih =>
    simp only [ranges,Bool.and_eq_true] at ok
    rcases List.mem_cons.mp left with rfl|m
    · exact List.all_eq_true.mp ok.1.2 _ ((List.mem_cons.mp right).resolve_left (Ne.symm ne))
    rcases List.mem_cons.mp right with rfl|n
    · have h := List.all_eq_true.mp ok.1.2 _ m
      simpa only [separateRanges,or_comm] using h
    exact ih ok.2 m n

private theorem pcNat {k : Nat} (hk : k < l.count)
    (ok : listingStart c.base l + 4*l.count ≤ 2^64) :
    (c.pc l k).toNat = listingStart c.base l + 4*k := by
  unfold listingStart at *
  rw [Context.pc,ite_eq_right (Nat.ne_of_lt hk),BitVec.toNat_add,BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (show 4*k < 2^64 by omega),Nat.mod_eq_of_lt (by omega)]

/-- Removing a caller listing leaves every one of its instruction
addresses unmapped, including the continuation immediately after a BL. -/
theorem planAt_miss_head {i : Nat} (ok : ranges c.base (l :: ls) = true)
    (hi : i < l.count) : planAt c width ls (c.pc l i) = none := by
  cases hit : planAt c width ls (c.pc l i) with
  | none => rfl
  | some row =>
    obtain ⟨t,mem,j,hj,eq,_⟩ := planAt_hit hit
    have x := pcNat hi (ends ok List.mem_cons_self)
    rw [eq,pcNat hj (ends ok (List.mem_cons_of_mem l mem))] at x
    simp only [ranges,Bool.and_eq_true] at ok
    have sep := List.all_eq_true.mp ok.1.2 _ mem
    simp only [separateRanges,decide_eq_true_eq] at sep
    omega

theorem planAt_placed (ok : ranges c.base ls = true) (member : l ∈ ls) :
    BoundAt (planAt c width ls) c l (width l) := by
  have fin := ends ok member
  refine planAt_bound member (by omega) ?_
  intro t mem i hi j hj eq
  apply Classical.byContradiction
  intro ne
  have h := apart ok mem member ne
  simp only [separateRanges,decide_eq_true_eq] at h
  have x := pcNat hi (ends ok mem)
  rw [eq,pcNat hj fin] at x
  omega

/-- Interface to Recorded.extend. Adding listings never changes a row
already present when the combined placement has disjoint ranges. -/
theorem planAt_extend {smaller : List Listing.Text}
    (ok : ranges c.base ls = true) (sub : smaller ⊆ ls)
    (pc : BitVec 64) (row : Listing.Op × Nat) (hit : planAt c width smaller pc = some row) :
    planAt c width ls pc = some row := by
  obtain ⟨t,mem,k,hk,rfl,rfl⟩ := planAt_hit hit
  exact planAt_placed ok (sub mem) k hk

theorem planFor_placed (ok : ranges c.base ls = true) (member : l ∈ ls) :
    Bound (planFor c align ls) c l align :=
  planAt_placed (width := fun l k => align (l.op k)) ok member

theorem planFor_extend {smaller : List Listing.Text}
    (ok : ranges c.base ls = true) (sub : smaller ⊆ ls)
    (pc : BitVec 64) (row : Listing.Op × Nat) (hit : planFor c align smaller pc = some row) :
    planFor c align ls pc = some row :=
  planAt_extend (width := fun l k => align (l.op k)) ok sub pc row hit

theorem Project.ofPlan (kernel : LinuxK) (log : Recorded plan E P n a z)
    (cover : Covered plan)
    (privateByte : ∀ q, P q → TagClosed E.writes q →
      Destination (fun pa => ¬ c.sec pa) (seeReset a) q 1) :
    Project plan E P c a n := by
  intro p op d j hj pre pc retired cyc setup zero point branch
  obtain ⟨check,align⟩ := cover _ _ _ pc
  have priv := StorePrivate.ofRecorded kernel log hj pre retired privateByte
  exact pilotStep point check (atPilotAlign retired align) priv branch cyc setup zero

end CertiFFI.Programs.Signer.Function.Card.CTKernel.CT0Recorded
end
