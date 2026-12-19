/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Execution.Memory.Atomic.OrderedCutReplay

@[expose] public noncomputable section
open IsaWitness.Std
open IsaWitness.Std.Leak
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView
open IsaWitness.Cycle.Proof.User.Translation CertiFFI.Card.Execution.Memory.Translation
namespace CertiFFI.Card.Execution.Std.Leak
set_option autoImplicit false

/-- A byte may be written repeatedly within either side of the cut. Only
writes to the same address across the cut can invalidate the final image. -/
theorem MemFaultCut.last_of_separated {s t L n wr ws} (h : MemFaultCut s t L n wr)
    (hp : wr <+: ws)
    (order : ws.map (fun w => some w.1.toNat) = writeVAs (accBytes L))
    {q : BitVec 64} (sep : (true, q) ∈ (flatAccessBytes L).take n →
      (true, q) ∉ (flatAccessBytes L).drop n)
    {b} (hb : lastWrite wr q = some b) : lastWrite ws q = some b := by
  obtain ⟨tail, rfl⟩ := hp
  rw [lastWrite_split, hb]
  cases ht : lastWrite tail q with
  | none => rfl
  | some v =>
    exfalso
    apply sep ((MemFaultCut.write_mem h q).mpr ⟨b, lastWrite_mem hb⟩)
    have hs : tail.map (fun w => some w.1.toNat) = writeVAs ((accBytes L).drop n) := by
      rw [List.map_append, h.order] at order
      have he : writeVAs (accBytes L) =
          writeVAs ((accBytes L).take n) ++ writeVAs ((accBytes L).drop n) := by
        rw [← writeVAs_split, List.take_append_drop]
      exact List.append_cancel_left (order.trans he)
    have hm : some q.toNat ∈ tail.map (fun w => some w.1.toNat) :=
      List.mem_map.mpr ⟨_, lastWrite_mem ht, rfl⟩
    rw [hs, accBytes_eq_map_flatAccessBytes, ← List.map_drop, writeVAs] at hm
    obtain ⟨_, hx, eq⟩ := List.mem_filterMap.mp hm
    obtain ⟨⟨w, a⟩, hwa, rfl⟩ := List.mem_map.mp hx
    cases w
    · cases eq
    · have ea : a = q := BitVec.eq_of_toNat_eq (Option.some.inj (Option.some.inj eq))
      exact ea ▸ hwa

theorem MemFaultCut.prefix_of_separated {s t L n wr ws} (h : MemFaultCut s t L n wr)
    (hp : wr <+: ws)
    (order : ws.map (fun w => some w.1.toNat) = writeVAs (accBytes L))
    (old new : BitVec 64 → BitVec 8) (q : BitVec 64) (hl : q.toNat < 2 ^ 55)
    (sep : (true, q) ∈ (flatAccessBytes L).take n → (true, q) ∉ (flatAccessBytes L).drop n)
    (ha : ∀ b, Translate.el0ReadByte? s q = some b → old q = b)
    (hw : ∀ b, lastWrite ws q = some b → new q = b)
    {b : BitVec 8} (hb : Translate.el0ReadByte? t q = some b) :
    (if (true, q) ∈ (flatAccessBytes L).take n then new q else old q) = b :=
  MemFaultCut.prefix_agrees h old new q hl ha (fun v hv => hw v (MemFaultCut.last_of_separated h hp order sep hv)) hb

end CertiFFI.Card.Execution.Std.Leak
