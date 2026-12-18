/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Rules.Release.Export.SveV1.S.Cycle
public import IsaWitness.Cycle.Export.SveV1.M

public section
open CertiFFI.Card.Execution.Std.SveV1
open CertiFFI.Card.Rules.Std.SveV1
open IsaWitness.Std
open IsaWitness.Std.SveV1
namespace CertiFFI.Card.Rules.Std.SveV1
open IsaWitness.ModelIface.Model IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof
open IsaWitness.Std.UserView IsaWitness.Std.Leak CertiFFI.Card.Execution.Std.Leak Exception.SvcDecode
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 1000000

theorem BytePlan.prefixUnique (p : BytePlan) {ids tail : List Nat}
    (split : p.lanes = ids ++ tail) :
    let rows := p.rows true ids
    rows.Nodup ∧ (rows.map Prod.fst).Nodup ∧
      (∀ va, (rows.map Prod.fst).count (some va) ≤ 1) ∧ ∀ row, rows.count row ≤ 1 := by
  have unique := p.noDup
  rw [split, List.map_append] at unique
  have head := List.pairwise_map.mp (List.pairwise_append.mp unique).1
  have a : (p.rows true ids).Nodup :=
    List.pairwise_map.mpr (head.imp fun ne eq => ne (Option.some.inj (congrArg Prod.fst eq)))
  have b : ((p.rows true ids).map Prod.fst).Nodup := by
    rw [BytePlan.rows, List.map_map]
    exact List.pairwise_map.mpr (head.imp fun ne eq => ne (Option.some.inj eq))
  exact ⟨a, b, fun va => List.nodup_iff_count.mp b (some va), List.nodup_iff_count.mp a⟩

theorem storeBiRows {real : Type} [SailReal real] {s t : State} {w : BitVec 32}
    (start : TransferStart .st1bBi s w)
    (ok : (__TopLevel (real := real) () : SailM Unit) s = .ok () t) :
    let p := planOf s w true true
    let rows := dataVATraceV3 (eventDelta s t)
    EventsPrefix s t ∧ rows.length ≤ 16 ∧ (t.regs.PSTATE.EL ≠ EL0 → rows.length < 16) ∧
    (t.regs.PSTATE.EL = EL0 → rows = p.rows true p.lanes) ∧
    (∀ row ∈ rows, cycleA64Word s = some w ∧
      ∃ i ∈ p.lanes, row = (some (p.va i).toNat, 1, true)) ∧
    rows.Nodup ∧ (rows.map Prod.fst).Nodup ∧
      (∀ va, (rows.map Prod.fst).count (some va) ≤ 1) ∧ ∀ row, rows.count row ≤ 1 := by
  intro p rows
  have vl : p.vlBits = 128 := congrArg Int.toNat (matchedLength start.matched)
  have bound := (p.laneBound vl).1
  have cut : ∃ ids tail, p.lanes = ids ++ tail ∧ Observed dataVATraceV3 s t p true ids := by
    rcases storeBiCycle start ok with ⟨_, _, obs, _⟩ | ⟨_, quiet | ⟨ids, i, rest, eq, obs⟩⟩
    · exact ⟨_, [], (List.append_nil _).symm, obs⟩
    · exact ⟨[], p.lanes, rfl, quiet⟩
    · exact ⟨ids, i :: rest, eq, obs⟩
  obtain ⟨ids, tail, split, δ, log, body⟩ := cut
  have eq : rows = p.rows true ids := by unfold rows; rw [eventDelta_of_append log, body]
  refine ⟨⟨δ, log⟩, ?_, ?_, ?_, ?_, eq.symm ▸ BytePlan.prefixUnique p split⟩
  · rw [eq, BytePlan.rows, List.length_map]
    rw [split, List.length_append] at bound
    omega
  · intro above
    exact ((storeTraceFactsBI.failed real start ok above).count vl).1
  · intro user
    obtain ⟨_, ⟨_, e, observed⟩, _⟩ := storeFactsBI.retired real start ok user
    unfold rows
    rw [eventDelta_of_append e, observed]
  · intro row seen
    have nonempty : rows ≠ [] := List.ne_nil_of_mem seen
    have word := (dataObserved sveCycleTraceFacts sveCycleFacts start ok nonempty).1
    rw [eq] at seen
    obtain ⟨i, hi, same⟩ := List.mem_map.mp seen
    exact ⟨word, i, by rw [split]; exact List.mem_append_left _ hi, same.symm⟩

end CertiFFI.Card.Rules.Std.SveV1
