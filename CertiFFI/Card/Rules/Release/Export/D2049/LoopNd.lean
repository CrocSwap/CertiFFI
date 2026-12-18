/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Rules.Release.Export.D2049.Loop
/-!
# `Release.Export.D2049.LoopNd`: the loop rule at a nondeterministic step (reviewer-2 LOW-1)

`D2049.Loop`'s countdown is deterministic, so the universal fields of `LoopRule` (`iterate`,
`frames`) and `loop_run_all` are exercised there on singleton run sets. Here the step `stepN`
has two successors at every state (`stepN_two`): the PC counts down by one, and `x1` is either
kept or incremented. The same loop (`InvD`, `varD`, `FrameD`, `QD`, 2 iterations of 2 steps) is
a `LoopRule` at `stepN` (`ruleN`): its fields hold for every run, of which there are four per
iteration.
-/
@[expose] public section
open CertiFFI.Card.Rules.Release.Export.LineCert
open CertiFFI.Card.Rules.Release.Export.LineCert.LoopRule
open CertiFFI.Card.Rules.Std.Cycle
open CertiFFI.Card.Rules.Std.Cycle.RunG
open IsaWitness.Std IsaWitness.Std.Cycle CertiFFI.Card.Rules.Release.Export.LineCert
open CertiFFI.Card.Rules.Release.Export.D2049.Loop

namespace CertiFFI.Card.Rules.Release.Export.D2049.LoopNd
set_option autoImplicit false

/-- The countdown that also increments `x1`. -/
def decX (s : State) : State :=
  { s with regs := { s.regs with _PC := s.regs._PC - 1,
                                 gpr := s.regs.gpr.set 1 (s.regs.gpr[1] + 1) } }

/-- One step: the PC counts down by one; `x1` is kept or incremented. -/
def stepN (s t : State) : Prop := t = dec s ∨ t = decX s

/-- Every state has two different successors. -/
theorem stepN_two (s : State) : ∃ t t', stepN s t ∧ stepN s t' ∧ t ≠ t' := by
  refine ⟨dec s, decX s, .inl rfl, .inr rfl, fun h => ?_⟩
  have h1 := congrArg (fun u : State => u.regs.gpr[1]) h
  simp [dec, decX] at h1

private theorem stepN_pc {s t : State} (h : stepN s t) :
    t.regs._PC = s.regs._PC - 1 ∧ t.mem = s.mem := by
  rcases h with rfl | rfl <;> exact ⟨rfl, rfl⟩

private theorem runN_dec : ∀ {m : Nat} {s t : State}, RunG stepN m s t →
    t.regs._PC = s.regs._PC - BitVec.ofNat 64 m ∧ t.mem = s.mem := by
  intro m s t r
  induction r with
  | zero s => exact ⟨by simp, rfl⟩
  | @succ m s u t h _ ih =>
    obtain ⟨hp, hm⟩ := ih
    obtain ⟨hp1, hm1⟩ := stepN_pc h
    refine ⟨?_, hm.trans hm1⟩
    rw [hp, hp1, BitVec.sub_sub, BitVec.ofNat_add, BitVec.add_comm (BitVec.ofNat 64 m)]
    rfl

private theorem iterN : ∀ i, i < 2 → ∀ s t, InvD i s → QD s → RunG stepN 2 s t →
    InvD (i + 1) t ∧ QD t := by
  intro i hi s t hI hq r
  obtain ⟨hp, hm⟩ := runN_dec r
  refine ⟨?_, by unfold QD; rw [hm]; exact hq⟩
  unfold InvD at hI ⊢
  rw [hp, hI]
  match i, hi with
  | 0, _ => decide
  | 1, _ => decide

/-- **The loop rule at the nondeterministic countdown.** -/
theorem ruleN : LoopRule stepN 2 (fun _ => 2) InvD varD FrameD QD where
  positive := ruleD.positive
  ranking := ruleD.ranking
  progress := fun _ _ s _ _ => ⟨_, .succ (.inr rfl) (.succ (.inl rfl) (.zero _))⟩
  iterate := iterN
  frames := fun _ _ _ _ _ _ _ _ r => (runN_dec r).2
  frameRefl := fun _ => rfl
  frameTrans := fun _ _ _ h1 h2 => h2.trans h1

end CertiFFI.Card.Rules.Release.Export.D2049.LoopNd
