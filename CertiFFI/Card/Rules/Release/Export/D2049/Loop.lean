/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Rules.Release.Export.LineCert.LoopRule
/-!
# `Release.Export.D2049.Loop`: joint witnesses (D2189) for the Ph2 loop rule

Synthesized witnesses (D2305 kind `synthesized`; per-theorem non-vacuity only), as agreed with
pipeline: a non-trivial step relation, `stepD` (the PC counts down by one, nothing else changes),
a loop of `bound = 2` iterations of `body = 2` steps from PC 4, invariant `InvD i` (PC
`= 4 - 2 i`), variant `varD` (PC / 2), frame `FrameD` (memory unchanged) and oracle `QD` (memory
is the start's). `ruleD`: the `LoopRule` holds there. Negative controls (`neg_bound3`,
`neg_variant`): the same loop with a wrong bound, or with a wrong variant, is NOT a `LoopRule`.
pipeline's witgen loop family (`subs x0, x0, #1; b.ne` at `UserCycle`) is to supersede these.
-/
@[expose] public section
open CertiFFI.Card.Rules.Release.Export.LineCert
open CertiFFI.Card.Rules.Release.Export.LineCert.LoopRule
open CertiFFI.Card.Rules.Std.Cycle
open CertiFFI.Card.Rules.Std.Cycle.RunG
open IsaWitness.Std IsaWitness.Std.Cycle CertiFFI.Card.Rules.Release.Export.LineCert

namespace CertiFFI.Card.Rules.Release.Export.D2049.Loop
set_option autoImplicit false

/-- The PC counted down by one. -/
def dec (s : State) : State := { s with regs := { s.regs with _PC := s.regs._PC - 1 } }

/-- One step: the PC counts down by one. -/
def stepD (s t : State) : Prop := t = dec s

/-- The start: the default state at PC 4. -/
def s0 : State := { (default : State) with regs := { (default : State).regs with _PC := 4 } }

def InvD (i : Nat) (s : State) : Prop := s.regs._PC = BitVec.ofNat 64 (4 - 2 * i)
def varD (s : State) : Nat := s.regs._PC.toNat / 2
def FrameD (s t : State) : Prop := t.mem = s.mem
def QD (s : State) : Prop := s.mem = s0.mem

private theorem run_dec : ∀ {m : Nat} {s t : State}, RunG stepD m s t →
    t.regs._PC = s.regs._PC - BitVec.ofNat 64 m ∧ t.mem = s.mem := by
  intro m s t r
  induction r with
  | zero s => exact ⟨by simp, rfl⟩
  | @succ m s u t h _ ih =>
    subst h
    obtain ⟨hp, hm⟩ := ih
    refine ⟨?_, hm⟩
    rw [hp]
    simp only [dec]
    rw [BitVec.sub_sub, BitVec.ofNat_add, BitVec.add_comm (BitVec.ofNat 64 m)]
    rfl

theorem run1 (s : State) : RunG stepD 1 s (dec s) := .succ rfl (.zero _)
theorem run2 (s : State) : RunG stepD 2 s (dec (dec s)) := .succ rfl (run1 _)
theorem run3 (s : State) : RunG stepD 3 s (dec (dec (dec s))) := .succ rfl (run2 _)
theorem run4 (s : State) : RunG stepD 4 s (dec (dec (dec (dec s)))) := .succ rfl (run3 _)

private theorem progD : ∀ i, i < 2 → ∀ s, InvD i s → QD s → ∃ t, RunG stepD 2 s t :=
  fun _ _ s _ _ => ⟨_, run2 s⟩

private theorem iterD : ∀ i, i < 2 → ∀ s t, InvD i s → QD s → RunG stepD 2 s t →
    InvD (i + 1) t ∧ QD t := by
  intro i hi s t hI hq r
  obtain ⟨hp, hm⟩ := run_dec r
  refine ⟨?_, by unfold QD; rw [hm]; exact hq⟩
  unfold InvD at hI ⊢
  rw [hp, hI]
  match i, hi with
  | 0, _ => decide
  | 1, _ => decide

private theorem rankD : ∀ i, i ≤ 2 → ∀ s, InvD i s → varD s = 2 - i := by
  intro i hi s hI
  unfold varD
  rw [hI]
  match i, hi with
  | 0, _ => decide
  | 1, _ => decide
  | 2, _ => decide

/-- **The loop rule at the countdown.** -/
theorem ruleD : LoopRule stepD 2 (fun _ => 2) InvD varD FrameD QD where
  positive := fun _ _ => by decide
  ranking := rankD
  progress := progD
  iterate := iterD
  frames := fun _ _ _ _ _ _ _ _ r => (run_dec r).2
  frameRefl := fun _ => rfl
  frameTrans := fun _ _ _ h1 h2 => h2.trans h1

theorem inv0 : InvD 0 s0 := rfl
theorem q0 : QD s0 := rfl

/-- **Negative control (wrong bound)**: three iterations from PC 4 is not a loop rule (the
ranking fails at the start). -/
theorem neg_bound3 : ¬ LoopRule stepD 3 (fun _ => 2) InvD varD FrameD QD := by
  intro R
  have h := R.ranking 0 (by decide) s0 inv0
  revert h
  decide

/-- **Negative control (wrong variant)**: the PC itself is not the variant. -/
theorem neg_variant :
    ¬ LoopRule stepD 2 (fun _ => 2) InvD (fun s => s.regs._PC.toNat) FrameD QD := by
  intro R
  have h := R.ranking 0 (by decide) s0 inv0
  revert h
  decide

/-! ## The joint witnesses -/

theorem w_runG_append : ∃ (step : State → State → Prop) (a b : Nat) (s u t : State),
    RunG step a s u ∧ RunG step b u t :=
  ⟨stepD, 1, 1, s0, _, _, run1 s0, run1 _⟩

theorem w_runG_split : ∃ (step : State → State → Prop) (a b : Nat) (s t : State),
    RunG step (a + b) s t :=
  ⟨stepD, 1, 1, s0, _, run2 s0⟩

theorem w_runG_prefix : ∃ (step : State → State → Prop) (n : Nat) (s t : State),
    RunG step n s t ∧ ∃ m : Nat, m ≤ n :=
  ⟨stepD, 2, s0, _, run2 s0, 1, by decide⟩

theorem w_counted_exists : ∃ (step : State → State → Prop) (b bound : Nat)
    (Inv : Nat → State → Prop) (Q : State → Prop),
    (∀ i, i < bound → ∀ s, Inv i s → Q s → ∃ t, RunG step b s t) ∧
    (∀ i, i < bound → ∀ s t, Inv i s → Q s → RunG step b s t → Inv (i + 1) t ∧ Q t) ∧
    ∃ s, Inv 0 s ∧ Q s ∧ ∃ i : Nat, i ≤ bound :=
  ⟨stepD, 2, 2, InvD, QD, progD, iterD, s0, inv0, q0, 2, by decide⟩

theorem w_counted_all : ∃ (step : State → State → Prop) (b bound : Nat)
    (Inv : Nat → State → Prop) (Q : State → Prop),
    (∀ i, i < bound → ∀ s t, Inv i s → Q s → RunG step b s t → Inv (i + 1) t ∧ Q t) ∧
    ∃ i, i ≤ bound ∧ ∃ s t, Inv 0 s ∧ Q s ∧ RunG step (b * i) s t :=
  ⟨stepD, 2, 2, InvD, QD, iterD, 2, by decide, s0, _, inv0, q0, run4 s0⟩

theorem w_loop_run : ∃ (step : State → State → Prop) (bound : Nat) (body : Nat → Nat)
    (Inv : Nat → State → Prop) (variant : State → Nat) (Frame : State → State → Prop)
    (Q : State → Prop), LoopRule step bound body Inv variant Frame Q ∧
    ∃ s, Inv 0 s ∧ Q s :=
  ⟨stepD, 2, fun _ => 2, InvD, varD, FrameD, QD, ruleD, s0, inv0, q0⟩

theorem w_loop_run_all : ∃ (step : State → State → Prop) (bound : Nat) (body : Nat → Nat)
    (Inv : Nat → State → Prop) (variant : State → Nat) (Frame : State → State → Prop)
    (Q : State → Prop), LoopRule step bound body Inv variant Frame Q ∧
    ∃ i, i ≤ bound ∧ ∃ s t, Inv 0 s ∧ Q s ∧ RunG step (cost body i) s t :=
  ⟨stepD, 2, fun _ => 2, InvD, varD, FrameD, QD, ruleD, 2, by decide, s0, _, inv0, q0,
    run4 s0⟩

theorem w_loop_variant : ∃ (step : State → State → Prop) (bound : Nat) (body : Nat → Nat)
    (Inv : Nat → State → Prop) (variant : State → Nat) (Frame : State → State → Prop)
    (Q : State → Prop), LoopRule step bound body Inv variant Frame Q ∧
    ∃ i, i ≤ bound ∧ ∃ s t, Inv 0 s ∧ Q s ∧ RunG step (cost body i) s t :=
  w_loop_run_all

theorem w_loop_prefix : ∃ (step : State → State → Prop) (bound : Nat) (body : Nat → Nat)
    (Inv : Nat → State → Prop) (variant : State → Nat) (Frame : State → State → Prop)
    (Q : State → Prop), LoopRule step bound body Inv variant Frame Q ∧
    ∃ m, m ≤ cost body bound ∧ ∃ s t, Inv 0 s ∧ Q s ∧ RunG step m s t :=
  ⟨stepD, 2, fun _ => 2, InvD, varD, FrameD, QD, ruleD, 3, by decide, s0, _, inv0, q0,
    run3 s0⟩

theorem w_loop_prefix_exists : ∃ (step : State → State → Prop) (bound : Nat)
    (body : Nat → Nat) (Inv : Nat → State → Prop) (variant : State → Nat)
    (Frame : State → State → Prop) (Q : State → Prop),
    LoopRule step bound body Inv variant Frame Q ∧
    ∃ s, Inv 0 s ∧ Q s ∧ ∃ m : Nat, m ≤ cost body bound :=
  ⟨stepD, 2, fun _ => 2, InvD, varD, FrameD, QD, ruleD, s0, inv0, q0, 3, by decide⟩

theorem w_cost_mono : ∃ (body : Nat → Nat) (i j : Nat), i ≤ j :=
  ⟨fun _ => 2, 1, 2, by decide⟩

/-! ## The loop rule's fields (projections and constructor) -/

theorem w_rule_positive : ∃ (step : State → State → Prop) (bound : Nat) (body : Nat → Nat)
    (Inv : Nat → State → Prop) (variant : State → Nat) (Frame : State → State → Prop)
    (Q : State → Prop), LoopRule step bound body Inv variant Frame Q ∧
    ∃ i, i < bound :=
  ⟨stepD, 2, fun _ => 2, InvD, varD, FrameD, QD, ruleD, 1, by decide⟩

theorem w_rule_ranking : ∃ (step : State → State → Prop) (bound : Nat) (body : Nat → Nat)
    (Inv : Nat → State → Prop) (variant : State → Nat) (Frame : State → State → Prop)
    (Q : State → Prop), LoopRule step bound body Inv variant Frame Q ∧
    ∃ i, i ≤ bound ∧ ∃ s, Inv i s :=
  ⟨stepD, 2, fun _ => 2, InvD, varD, FrameD, QD, ruleD, 0, by decide, s0, inv0⟩

theorem w_rule_progress : ∃ (step : State → State → Prop) (bound : Nat) (body : Nat → Nat)
    (Inv : Nat → State → Prop) (variant : State → Nat) (Frame : State → State → Prop)
    (Q : State → Prop), LoopRule step bound body Inv variant Frame Q ∧
    ∃ i, i < bound ∧ ∃ s, Inv i s ∧ Q s :=
  ⟨stepD, 2, fun _ => 2, InvD, varD, FrameD, QD, ruleD, 0, by decide, s0, inv0, q0⟩

theorem w_rule_iterate : ∃ (step : State → State → Prop) (bound : Nat) (body : Nat → Nat)
    (Inv : Nat → State → Prop) (variant : State → Nat) (Frame : State → State → Prop)
    (Q : State → Prop), LoopRule step bound body Inv variant Frame Q ∧
    ∃ i, i < bound ∧ ∃ s t, Inv i s ∧ Q s ∧ RunG step (body i) s t :=
  ⟨stepD, 2, fun _ => 2, InvD, varD, FrameD, QD, ruleD, 0, by decide, s0, _, inv0, q0, run2 s0⟩

theorem w_rule_frames : ∃ (step : State → State → Prop) (bound : Nat) (body : Nat → Nat)
    (Inv : Nat → State → Prop) (variant : State → Nat) (Frame : State → State → Prop)
    (Q : State → Prop), LoopRule step bound body Inv variant Frame Q ∧
    ∃ i, i < bound ∧ ∃ s, Inv i s ∧ Q s ∧ ∃ m, m ≤ body i ∧ ∃ t, RunG step m s t :=
  ⟨stepD, 2, fun _ => 2, InvD, varD, FrameD, QD, ruleD, 0, by decide, s0, inv0, q0, 1, by decide, _,
    run1 s0⟩

theorem w_rule_frameRefl : ∃ (step : State → State → Prop) (bound : Nat) (body : Nat → Nat)
    (Inv : Nat → State → Prop) (variant : State → Nat) (Frame : State → State → Prop)
    (Q : State → Prop), LoopRule step bound body Inv variant Frame Q :=
  ⟨stepD, 2, fun _ => 2, InvD, varD, FrameD, QD, ruleD⟩

theorem w_rule_frameTrans : ∃ (step : State → State → Prop) (bound : Nat) (body : Nat → Nat)
    (Inv : Nat → State → Prop) (variant : State → Nat) (Frame : State → State → Prop)
    (Q : State → Prop), LoopRule step bound body Inv variant Frame Q ∧
    ∃ a b c, Frame a b ∧ Frame b c :=
  ⟨stepD, 2, fun _ => 2, InvD, varD, FrameD, QD, ruleD, s0, dec s0, dec (dec s0),
    (run_dec (run1 s0)).2, (run_dec (run1 _)).2⟩

theorem w_rule_mk : ∃ (step : State → State → Prop) (bound : Nat) (body : Nat → Nat)
    (Inv : Nat → State → Prop) (variant : State → Nat) (Frame : State → State → Prop)
    (Q : State → Prop),
    (∀ i, i < bound → 0 < body i) ∧
    (∀ i, i ≤ bound → ∀ s, Inv i s → variant s = bound - i) ∧
    (∀ i, i < bound → ∀ s, Inv i s → Q s → ∃ t, RunG step (body i) s t) ∧
    (∀ i, i < bound → ∀ s t, Inv i s → Q s → RunG step (body i) s t → Inv (i + 1) t ∧ Q t) ∧
    (∀ i, i < bound → ∀ s, Inv i s → Q s → ∀ m, m ≤ body i → ∀ t, RunG step m s t →
      Frame s t) ∧
    (∀ s, Frame s s) ∧ (∀ a b c, Frame a b → Frame b c → Frame a c) :=
  ⟨stepD, 2, fun _ => 2, InvD, varD, FrameD, QD, ruleD.positive, ruleD.ranking, ruleD.progress,
    ruleD.iterate, ruleD.frames, ruleD.frameRefl, ruleD.frameTrans⟩

end CertiFFI.Card.Rules.Release.Export.D2049.Loop
