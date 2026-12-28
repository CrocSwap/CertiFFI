/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Walk.Step

/-! Repeated stretches of a walk. A table is a trajectory, so a loop that runs `k` times is `k`
consecutive stretches of rows with the same addresses and words. A proof for one stretch at a
symbolic iteration gives the whole repeated part. -/
open IsaWitness.Release.Export.SvebM1b (extraKept_refl)
@[expose] public noncomputable section
namespace CertiFFI.Card.Walk
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.UserView
open IsaWitness.ModelIface.Model IsaWitness.Std.Release IsaWitness.Std.Translate
open CertiFFI.Card.Rules.Release.Export
open CertiFFI.Card.Rules.Release.Export.SvebM1b
open CertiFFI.Card.Rules.Release.Export.CycleKeepsUserSplitPT
open CertiFFI.Card.Rules.Release.Export.CycleKeepsUserSplitPL
open CertiFFI.Card.Rules.Release.Export.S3RebuildCfg
open CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary
open S3Rebuild CycleKeepsUser KitMem
open OSWitness.Machine OSWitness.Contract
set_option autoImplicit false
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.modelFacts_Model_LocFrame_Restore

namespace Table
variable {a : Table} {s₀ s : State} {i : Nat}

/-- The empty run. -/
theorem Run.refl (a : Table) (s : State) : a.Run 0 s s := by
  refine ⟨fun main k => ⟨[],[k],[],.nil _ _,rfl,fun st h => by cases h⟩,.refl _,
    IsaWitness.Release.Export.TwoRunRegAgree.agree_refl _ _,extraKept_refl _,fun _ => rfl,fun _ _ _ => rfl⟩

/-- The empty stretch. -/
theorem Block.nil (a : Table) (s₀ : State) (i : Nat) : a.Block s₀ i 0 :=
  fun s h => ⟨s,Run.refl a s,h⟩

/-- `k` consecutive stretches of `b` rows, each proved at its own start row. -/
theorem Block.iterate (b k : Nat) (body : ∀ j < k, a.Block s₀ (i + j * b) b) :
    a.Block s₀ i (k * b) := by
  induction k with
  | zero => rw [Nat.zero_mul]; exact Block.nil a s₀ i
  | succ k ih =>
    have front := ih fun j hj => body j (Nat.lt_succ_of_lt hj)
    have last := body k (Nat.lt_succ_self k)
    rw [Nat.succ_mul]
    exact front.append last

/-- A prefix, `k` repeated stretches and a suffix. -/
theorem Block.loop {pre b k post : Nat} (head : a.Block s₀ 0 pre)
    (body : ∀ j < k, a.Block s₀ (pre + j * b) b)
    (tail : a.Block s₀ (pre + k * b) post) : a.Block s₀ 0 (pre + k * b + post) := by
  have mid : a.Block s₀ (0 + pre) (k * b) := by
    rw [Nat.zero_add]; exact Block.iterate b k body
  have front := head.append mid
  exact front.append (by rw [Nat.zero_add]; exact tail)

end Table
end CertiFFI.Card.Walk
end
