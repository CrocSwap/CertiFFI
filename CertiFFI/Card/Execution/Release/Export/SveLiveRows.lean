/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Rules.Release.Export.SveV1.L.Rows
public import CertiFFI.Card.Rules.Release.Export.SveV1.S.Rows
public import IsaWitness.Release.Export.UserSvePrefixBounds
public import IsaWitness.Cycle.Export.SveV1.MBI

public section
open CertiFFI.Card.Execution.Std.SveV1
open CertiFFI.Card.Rules.Std.SveV1
open IsaWitness.Std
open IsaWitness.Std.SveV1
namespace CertiFFI.Card.Execution.Std.SveV1
open IsaWitness.ModelIface.Model IsaWitness.Std.Cycle IsaWitness.Std.UserView
open IsaWitness.Std.Leak CertiFFI.Card.Execution.Std.Leak Exception.SvcDecode
set_option autoImplicit false
set_option maxRecDepth 20000

variable {real : Type} [SailReal real] {s t : State} {w : BitVec 32}
  (key : {k : DeltaKey // k = .cntb ∨ k = .whilelo ∨ k = .ld1bBi ∨ k = .st1bBi})
  (start : TransferStart key.val s w)
  (ok : (__TopLevel (real := real) () : SailM Unit) s = .ok () t)
include start ok

theorem liveUnique :
    let rows := dataVATraceV3 (eventDelta s t)
    rows.Nodup ∧ (rows.map Prod.fst).Nodup ∧
      (∀ va, (rows.map Prod.fst).count (some va) ≤ 1) ∧ ∀ row, rows.count row ≤ 1 := by
  by_cases reg : RegisterKey key.val
  · obtain ⟨_, log, quiet⟩ := sveCycleTraceFacts.register real reg start ok
    dsimp only
    rw [eventDelta_of_append log, quiet]
    simp
  rcases key with ⟨k, live⟩
  rcases live with rfl | rfl | rfl | rfl
  · exact (reg trivial).elim
  · exact (reg trivial).elim
  · obtain ⟨_, a, b, c, d, _⟩ := loadRowsBI start ok
    exact ⟨a, b, c, d⟩
  · exact (storeBiRows start ok).2.2.2.2.2

theorem liveFootprint :
    let rows := dataVATraceV3 (eventDelta s t)
    let size := (rows.map fun row => row.2.1).sum
    size = rows.length ∧ size ≤ 16 ∧ (rows.map Prod.fst).Nodup ∧
      (t.regs.PSTATE.EL ≠ EL0 → size ≤ 15) ∧
      (size = 16 → t.regs.PSTATE.EL = EL0 ∧ cycleA64Word s = some w ∧
        t.regs._PC = s.regs._PC + 4#64) := by
  obtain ⟨bound, byte⟩ := byteRowsBI sveCycleTraceFacts loadFactsBI loadTraceFactsBI
    storeFactsBI storeTraceFactsBI key.property start ok
  obtain ⟨strict, retires⟩ := fullTraceRetiresBI sveCycleTraceFacts loadTraceFactsBI
    storeTraceFactsBI key.property start ok
  intro rows size
  have eq : size = rows.length := by
    apply dataSizeEq
    intro row mem
    obtain ⟨_, _, rfl, _⟩ := byte row mem
    rfl
  rw [eq]
  refine ⟨rfl, bound, (liveUnique key start ok).2.1, fun ne => Nat.le_of_lt_succ (strict ne), ?_⟩
  intro full
  obtain ⟨user, word, pc, _⟩ := retires full
  exact ⟨user, word, pc⟩

end CertiFFI.Card.Execution.Std.SveV1
