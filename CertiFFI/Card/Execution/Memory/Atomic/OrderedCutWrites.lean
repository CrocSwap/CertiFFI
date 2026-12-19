/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Execution.Memory.Translation.FlatStoreCutUnique
public import IsaWitness.ModelIface.Step.Export.InstructionFacts.TwoRun.Internal.Trace.DataTrace.OrderedCutLift
public import IsaWitness.ModelIface.Step.Export.InstructionFacts.TwoRun.Internal.Trace.DataTrace.S3TypedWalkTraceV3
public import IsaWitness.ModelIface.Step.Export.InstructionFacts.TwoRun.Internal.Trace.DataTrace.TypedReadDoneV3

@[expose] public noncomputable section
open IsaWitness.Std
open IsaWitness.Std.Leak
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView
open IsaWitness.Cycle.Proof.User.Translation CertiFFI.Card.Execution.Memory.Translation
namespace CertiFFI.Card.Execution.Std.Leak
set_option autoImplicit false

theorem MemFaultCut.write_mem {s t L n wr} (h : MemFaultCut s t L n wr) (q : BitVec 64) :
    (true, q) ∈ (flatAccessBytes L).take n ↔ ∃ b, (q, b) ∈ wr := by
  have he := h.order
  rw [accBytes_eq_map_flatAccessBytes, ← List.map_take] at he
  constructor
  · intro hm
    have hm' : some q.toNat ∈ wr.map (fun w => some w.1.toNat) := by
      rw [he, writeVAs]
      exact List.mem_filterMap.mpr ⟨_, List.mem_map.mpr ⟨_, hm, rfl⟩, rfl⟩
    obtain ⟨⟨a, b⟩, hab, eq⟩ := List.mem_map.mp hm'
    have ea : a = q := BitVec.eq_of_toNat_eq (Option.some.inj eq)
    exact ⟨b, ea ▸ hab⟩
  · rintro ⟨b, hb⟩
    have hm' : some q.toNat ∈ wr.map (fun w => some w.1.toNat) := List.mem_map.mpr ⟨_, hb, rfl⟩
    rw [he, writeVAs] at hm'
    obtain ⟨x, hx, eq⟩ := List.mem_filterMap.mp hm'
    obtain ⟨⟨w, a⟩, hwa, rfl⟩ := List.mem_map.mp hx
    cases w
    · cases eq
    · have ea : a = q := BitVec.eq_of_toNat_eq (Option.some.inj (Option.some.inj eq))
      exact ea ▸ hwa

theorem lastWrite_mem {wr : List (BitVec 64 × BitVec 8)} {q b}
    (h : lastWrite wr q = some b) : (q, b) ∈ wr := by
  unfold lastWrite at h
  cases he : wr.reverse.find? (fun w => w.1 == q) with
  | none => rw [he] at h; cases h
  | some w =>
    have hm := List.mem_reverse.mp (List.mem_of_find?_eq_some he)
    have eq : w.1 = q :=
      beq_iff_eq.mp (List.find?_some (p := fun x : BitVec 64 × BitVec 8 => x.1 == q) he)
    rw [he] at h
    have eb : w.2 = b := Option.some.inj h
    rw [← eq, ← eb]
    exact hm

theorem lastWrite_none {wr : List (BitVec 64 × BitVec 8)} {q}
    (h : lastWrite wr q = none) : ¬ ∃ b, (q, b) ∈ wr := by
  rintro ⟨b, hb⟩
  simp only [lastWrite, Option.map_eq_none_iff, List.find?_eq_none] at h
  exact h _ (List.mem_reverse.mpr hb) (by simp)

end CertiFFI.Card.Execution.Std.Leak
