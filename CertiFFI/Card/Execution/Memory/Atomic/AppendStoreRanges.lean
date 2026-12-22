/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Step.Export.InstructionFacts.TwoRun.Internal.Trace.DataTrace.FaultCutCompose
public import CertiFFI.Card.Execution.Memory.Translation.FlatStoreCutUnique

@[expose] public noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView
open IsaWitness.Std.Leak IsaWitness.Cycle.Proof.User.Translation
namespace CertiFFI.Card.Execution.Memory.Atomic
set_option autoImplicit false

private theorem flat_append (L1 L2 : List (Bool × BitVec 64 × Nat)) :
    flatAccessBytes (L1 ++ L2) = flatAccessBytes L1 ++ flatAccessBytes L2 := by
  simp [flatAccessBytes]


theorem storeRanges_append (start : Nat) (ns ms : List Nat) :
    storeRanges start ns ++ storeRanges (start + ns.sum) ms = storeRanges start (ns ++ ms) := by
  induction ns generalizing start with
  | nil => simp [storeRanges]
  | cons n ns ih =>
    simp only [storeRanges, List.cons_append, List.sum_cons, List.cons.injEq, true_and]
    rw [← ih (start + n), Nat.add_assoc]

theorem flatAccessBytes_storeRanges_append (start : Nat) (ns ms : List Nat) :
    flatAccessBytes (storeRanges start (ns ++ ms)) =
      flatAccessBytes (storeRanges start ns) ++
        flatAccessBytes (storeRanges (start + ns.sum) ms) := by
  rw [← storeRanges_append, flat_append]

theorem storeRanges_append_nodup (start : Nat) (ns ms : List Nat)
    (fit : start + ns.sum + ms.sum ≤ 2 ^ 64) :
    (accBytes (storeRanges start ns ++ storeRanges (start + ns.sum) ms)).Nodup := by
  rw [storeRanges_append]
  exact CertiFFI.Card.Execution.Memory.Translation.accBytes_storeRanges_nodup start (ns ++ ms)
    (by rw [List.sum_append]; omega)

theorem mem_storeRanges {start : Nat} {ns : List Nat} {b : Bool × BitVec 64}
    (h : b ∈ flatAccessBytes (storeRanges start ns)) : ∃ i < ns.sum, b = (true, BitVec.ofNat 64
      (start + i)) := by
  obtain ⟨i, hi, e⟩ := List.getElem_of_mem h
  have hl := storeRanges_length start ns
  have ei := (List.getElem?_eq_getElem hi).symm.trans (storeRanges_index start ns i (by omega))
  rw [e] at ei
  exact ⟨i, by omega, Option.some.inj ei⟩

private theorem flat_disjoint_nodup {s1 s2 : Nat} {ns ms : List Nat} (fit1 : s1 + ns.sum ≤ 2 ^ 64)
    (fit2 : s2 + ms.sum ≤ 2 ^ 64) (disj : s1 + ns.sum ≤ s2 ∨ s2 + ms.sum ≤ s1) :
    (flatAccessBytes (storeRanges s1 ns ++ storeRanges s2 ms)).Nodup := by
  rw [flat_append]
  unfold List.Nodup
  rw [List.pairwise_append]
  refine ⟨storeRanges_nodup s1 ns fit1, storeRanges_nodup s2 ms fit2, ?_⟩
  intro a ha b hb e
  obtain ⟨i, hi, rfl⟩ := mem_storeRanges ha
  obtain ⟨j, hj, rfl⟩ := mem_storeRanges hb
  have h2 := congrArg (fun x : Bool × BitVec 64 => x.2.toNat) e
  simp only [BitVec.toNat_ofNat] at h2
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h2
  omega

/-- **Two fitting store ranges on disjoint intervals** have nonrepeating access bytes. -/
theorem storeRanges_disjoint_nodup {s1 s2 : Nat} {ns ms : List Nat} (fit1 : s1 + ns.sum ≤ 2 ^ 64)
    (fit2 : s2 + ms.sum ≤ 2 ^ 64) (disj : s1 + ns.sum ≤ s2 ∨ s2 + ms.sum ≤ s1) :
    (accBytes (storeRanges s1 ns ++ storeRanges s2 ms)).Nodup := by
  rw [CertiFFI.Card.Execution.Memory.Translation.accBytes_eq_map_flatAccessBytes]
  have inj : Function.Injective (fun b : Bool × BitVec 64 => (b.1, some b.2.toNat)) := by
    intro a b h
    simp only [Prod.mk.injEq, Option.some.injEq] at h
    exact Prod.ext h.1 (BitVec.eq_of_toNat_eq h.2)
  unfold List.Nodup
  exact List.Pairwise.map _ (fun a b hab e => hab (inj e)) (flat_disjoint_nodup fit1 fit2 disj)

theorem writeVAs_of_writes {bs : List VByte} (h : ∀ b ∈ bs, b.1 = true) : writeVAs bs = bs.map (·.2)
  := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    have hb := h b (List.mem_cons_self ..)
    simp only [writeVAs, List.filterMap_cons, hb, if_true, List.map_cons] at ih ⊢
    rw [ih fun x hx => h x (List.mem_cons_of_mem _ hx)]

theorem accBytes_storeRanges_writes (start : Nat) (ns : List Nat) :
    ∀ b ∈ accBytes (storeRanges start ns), b.1 = true := by
  intro b hb
  rw [CertiFFI.Card.Execution.Memory.Translation.accBytes_eq_map_flatAccessBytes] at hb
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hb
  obtain ⟨i, _, rfl⟩ := mem_storeRanges ha
  rfl

/-- **No duplicate write addresses** for two fitting store ranges on disjoint intervals. -/
theorem writeVAs_storeRanges_disjoint_nodup {s1 s2 : Nat} {ns ms : List Nat}
    (fit1 : s1 + ns.sum ≤ 2 ^ 64)
    (fit2 : s2 + ms.sum ≤ 2 ^ 64) (disj : s1 + ns.sum ≤ s2 ∨ s2 + ms.sum ≤ s1) :
    (writeVAs (accBytes (storeRanges s1 ns ++ storeRanges s2 ms))).Nodup := by
  have all : ∀ b ∈ accBytes (storeRanges s1 ns ++ storeRanges s2 ms), b.1 = true := by
    intro b hb
    rw [accBytes_split, List.mem_append] at hb
    rcases hb with hb | hb
    · exact accBytes_storeRanges_writes s1 ns b hb
    · exact accBytes_storeRanges_writes s2 ms b hb
  rw [writeVAs_of_writes all]
  have nd := storeRanges_disjoint_nodup fit1 fit2 disj
  unfold List.Nodup at nd ⊢
  rw [List.pairwise_map]
  refine nd.imp_of_mem ?_
  intro a b ha hb hab e
  exact hab (Prod.ext ((all a ha).trans (all b hb).symm) e)

end CertiFFI.Card.Execution.Memory.Atomic
