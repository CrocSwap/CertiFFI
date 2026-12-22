/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Card.CTKernel.CT0Recorded
public import CertiFFI.Programs.Signer.Function.Card.CTKernel.CT0RetiredPrivacy

/-! A shared plan can contain several callers and their callees. Check each
static row once and project the operands and permissions of the actual visit. -/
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
def lookupRows (c : Context) (align : Listing.Op → Nat) (pc : BitVec 64) :
    List Listing.Text → Option (Listing.Op × Nat)
  | [] => none
  | l :: ls =>
    let k := (pc - (c.base l + l.entry)).toNat / 4
    if k < l.count ∧ pc = c.pc l k then some (l.op k,align (l.op k))
    else lookupRows c align pc ls

def planFor (c : Context) (align : Listing.Op → Nat) (ls : List Listing.Text) : AccessPlan :=
  fun pc => lookupRows c align pc ls

variable {ls : List Listing.Text} {align : Listing.Op → Nat} {l : Listing.Text}

theorem planFor_hit {pc : BitVec 64} {row : Listing.Op × Nat}
    (hit : planFor c align ls pc = some row) :
    ∃ l ∈ ls, ∃ k < l.count, pc = c.pc l k ∧ (l.op k,align (l.op k)) = row := by
  change lookupRows c align pc ls = some row at hit
  induction ls with
  | nil => cases hit
  | cons t ts ih =>
    rw [lookupRows] at hit
    split at hit
    · rename_i h
      exact ⟨t,List.mem_cons_self,_,h.1,h.2,Option.some.inj hit⟩
    obtain ⟨u,mem,k,hk,eq,pos⟩ := ih hit
    exact ⟨u,List.mem_cons_of_mem _ mem,k,hk,eq,pos⟩

theorem planFor_covered
    (check : ∀ l ∈ ls, ∀ k < l.count, pilotCheck (l.op k) = true ∧
      (align (l.op k) = pilotAlign (l.op k) ∨ CertiFFI.Card.Entry.shape (l.op k) = .noData)) :
    Covered (planFor c align ls) := by
  intro pc op d hit
  obtain ⟨t,mem,k,hk,_,eq⟩ := planFor_hit hit
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
  exact check t mem k hk

theorem planFor_bound (member : l ∈ ls) (size : 4 * l.count ≤ 2^64)
    (apart : ∀ t ∈ ls, ∀ i < t.count, ∀ j < l.count, c.pc t i = c.pc l j → t = l) :
    Bound (planFor c align ls) c l align := by
  intro k hk
  have index : (c.pc l k - (c.base l + l.entry)).toNat / 4 = k := by
    rw [Context.pc,ite_eq_right (Nat.ne_of_lt hk),BitVec.add_comm (c.base l + l.entry),BitVec.add_sub_cancel,
      BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
    omega
  change lookupRows c align (c.pc l k) ls = _
  induction ls with
  | nil => cases member
  | cons t ts ih =>
    rw [lookupRows]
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

theorem planFor_placed (ok : ranges c.base ls = true) (member : l ∈ ls) :
    Bound (planFor c align ls) c l align := by
  have fin := ends ok member
  refine planFor_bound member (by omega) ?_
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
theorem planFor_extend {smaller : List Listing.Text}
    (ok : ranges c.base ls = true) (sub : smaller ⊆ ls)
    (pc : BitVec 64) (row : Listing.Op × Nat) (hit : planFor c align smaller pc = some row) :
    planFor c align ls pc = some row := by
  obtain ⟨t,mem,k,hk,rfl,rfl⟩ := planFor_hit hit
  exact planFor_placed ok (sub mem) k hk

theorem Project.ofPlan (kernel : LinuxK) (log : Recorded plan E P n a z)
    (cover : Covered plan)
    (privateByte : ∀ q, P q → TagClosed E.writes q →
      Destination (fun pa => ¬ c.sec pa) (seeReset a) q 1) :
    Project plan E P c a n := by
  intro p op d j hj pre pc retired cyc setup point branch
  obtain ⟨check,align⟩ := cover _ _ _ pc
  have priv := StorePrivate.ofRecorded kernel log hj pre retired privateByte
  exact pilotStep point check (atPilotAlign retired align) priv branch cyc setup

end CertiFFI.Programs.Signer.Function.Card.CTKernel.CT0Recorded
end
