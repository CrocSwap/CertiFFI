/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Rules.Release.Export.LineCert.LoopExit
/-!
# `Release.Export.D2049.LoopExit`: joint witnesses (D2189) for `loop_then_exit(_all)`

Synthesized (D2305 kind `synthesized`; per-theorem non-vacuity). One step relation `stepE`
serves the loop and its exit line: while `x0 ≠ 0` a step decrements `x0` (PC unchanged: the loop
at `0x100`), and at `x0 = 0` it advances the PC by 4 (the exit line `0x100 → 0x104 → 0x108`).
The loop: 2 iterations of 2 steps from `x0 = 4` (invariant `x0 = 4 - 2 i` at PC `0x100`,
variant `x0 / 2`, frame memory unchanged, oracle memory is the start's); the bridge: the loop
ends at `x0 = 0` at PC `0x100`, the line's start. Negative control `neg_bridge`: the bridge
fails for a loop of one iteration (it ends at `x0 = 2`).
-/
@[expose] public section
open CertiFFI.Card.Rules.Release.Export.LineCert
open CertiFFI.Card.Rules.Release.Export.LineCert.LoopRule
open CertiFFI.Card.Rules.Std.Cycle
open CertiFFI.Card.Rules.Std.Cycle.RunG
open IsaWitness.Std IsaWitness.Std.Cycle CertiFFI.Card.Rules.Release.Export.LineCert
open CertiFFI.Card.Rules.Release.Export.SvebM1b

namespace CertiFFI.Card.Rules.Release.Export.D2049.LoopExit
set_option autoImplicit false

/-- One step: `x0 - 1` while `x0 ≠ 0`, else PC + 4. -/
def nxt (s : State) : State :=
  if s.regs.gpr[0] = 0 then { s with regs := { s.regs with _PC := s.regs._PC + 4 } }
  else { s with regs := { s.regs with gpr := s.regs.gpr.set 0 (s.regs.gpr[0] - 1) } }

def stepE (s t : State) : Prop := t = nxt s

/-- The start: PC `0x100`, `x0 = 4`. -/
def s1 : State :=
  { (default : State) with
    regs := { (default : State).regs with
      _PC := 0x100, gpr := (default : State).regs.gpr.set 0 4 } }

def InvL (i : Nat) (s : State) : Prop :=
  s.regs.gpr[0] = BitVec.ofNat 64 (4 - 2 * i) ∧ s.regs._PC = 0x100
def varE (s : State) : Nat := s.regs.gpr[0].toNat / 2
def FrameE (s t : State) : Prop := t.mem = s.mem
def QE (s : State) : Prop := s.mem = s1.mem
def InvX (_ : Nat) (s : State) : Prop := s.regs.gpr[0] = 0
def FinX (s : State) : Prop := s.regs.gpr[0] = 0

private theorem nxt_ne {s : State} (h : s.regs.gpr[0] ≠ 0) :
    (nxt s).regs.gpr[0] = s.regs.gpr[0] - 1 ∧ (nxt s).regs._PC = s.regs._PC := by
  unfold nxt; rw [if_neg h]; simp

private theorem nxt_eq {s : State} (h : s.regs.gpr[0] = 0) :
    (nxt s).regs.gpr[0] = 0 ∧ (nxt s).regs._PC = s.regs._PC + 4 := by
  unfold nxt; rw [if_pos h]; exact ⟨h, rfl⟩

private theorem nxt_mem (s : State) : (nxt s).mem = s.mem := by
  unfold nxt; split <;> rfl

private theorem run_mem : ∀ {m : Nat} {s t : State}, RunG stepE m s t → t.mem = s.mem := by
  intro m s t r
  induction r with
  | zero => rfl
  | succ h _ ih => subst h; rw [ih, nxt_mem]

private theorem run2_eq {s t : State} (r : RunG stepE 2 s t) : t = nxt (nxt s) := by
  cases r with
  | succ h1 r1 => cases r1 with
    | succ h2 r2 => cases r2; subst h1; subst h2; rfl

theorem runN (s : State) : ∀ m, ∃ t, RunG stepE m s t := by
  intro m
  induction m generalizing s with
  | zero => exact ⟨s, .zero s⟩
  | succ m ih => obtain ⟨t, r⟩ := ih (nxt s); exact ⟨t, .succ rfl r⟩

private theorem iterE : ∀ i, i < 2 → ∀ s t, InvL i s → QE s → RunG stepE 2 s t →
    InvL (i + 1) t ∧ QE t := by
  intro i hi s t ⟨hg, hp⟩ hq r
  refine ⟨?_, by unfold QE; rw [run_mem r]; exact hq⟩
  rw [run2_eq r]
  have hne : ∀ j, j < 2 → BitVec.ofNat 64 (4 - 2 * j) ≠ 0 := by
    intro j hj; match j, hj with | 0, _ => decide | 1, _ => decide
  have h1 := nxt_ne (s := s) (by rw [hg]; exact hne i hi)
  have hne2 : (nxt s).regs.gpr[0] ≠ 0 := by
    rw [h1.1, hg]; match i, hi with | 0, _ => decide | 1, _ => decide
  have h2 := nxt_ne hne2
  refine ⟨?_, by rw [h2.2, h1.2, hp]⟩
  rw [h2.1, h1.1, hg]
  match i, hi with
  | 0, _ => decide
  | 1, _ => decide

private theorem rankE : ∀ i, i ≤ 2 → ∀ s, InvL i s → varE s = 2 - i := by
  intro i hi s ⟨hg, _⟩
  unfold varE; rw [hg]
  match i, hi with
  | 0, _ => decide
  | 1, _ => decide
  | 2, _ => decide

/-- The loop rule at the `x0` countdown. -/
theorem ruleE : LoopRule stepE 2 (fun _ => 2) InvL varE FrameE QE where
  positive := fun _ _ => by decide
  ranking := rankE
  progress := fun _ _ s _ _ => runN s 2
  iterate := iterE
  frames := fun _ _ _ _ _ _ _ _ r => run_mem r
  frameRefl := fun _ => rfl
  frameTrans := fun _ _ _ h1 h2 => h2.trans h1

private theorem bridgeE : ∀ u, InvL 2 u → QE u → u.regs._PC = 0x100 ∧ InvX 0 u :=
  fun _ ⟨hg, hp⟩ _ => ⟨hp, hg⟩

private theorem bodyE : ∀ k s t, k + 1 < 2 → s.regs._PC = 0x100 + BitVec.ofNat 64 (4 * k) →
    InvX k s → stepE s t → t.regs._PC = 0x100 + BitVec.ofNat 64 (4 * (k + 1)) ∧
      InvX (k + 1) t := by
  intro k s t hk hpc hI h
  obtain rfl : k = 0 := by omega
  subst h
  obtain ⟨hg, hp⟩ := nxt_eq hI
  exact ⟨by rw [hp, hpc]; decide, hg⟩

private theorem lastE : ∀ s t, s.regs._PC = 0x100 + BitVec.ofNat 64 (4 * (2 - 1)) →
    InvX (2 - 1) s → stepE s t → t.regs._PC = 0x108 ∧ FinX t := by
  intro s t hpc hI h
  subst h
  obtain ⟨hg, hp⟩ := nxt_eq hI
  exact ⟨by rw [hp, hpc]; decide, hg⟩

private theorem progE : StepProgG stepE (LineI 0x100 2 0x108 InvX FinX) (InLine 0x100 2) QE :=
  fun _ s _ _ _ _ => ⟨nxt s, rfl⟩

private theorem keepE : ∀ k u t, k < 2 → u.regs._PC = 0x100 + BitVec.ofNat 64 (4 * k) →
    InvX k u → stepE u t → QE u → QE t := by
  intro _ u t _ _ _ h hq
  subst h; unfold QE; rw [nxt_mem]; exact hq

theorem invL0 : InvL 0 s1 := ⟨by decide, rfl⟩
theorem qE0 : QE s1 := rfl

/-- **Negative control**: one iteration does not reach the line (it ends at `x0 = 2`). -/
theorem neg_bridge : ¬ ∀ u, InvL 1 u → QE u → u.regs._PC = 0x100 ∧ InvX 0 u := by
  intro h
  have hu : InvL 1 (nxt (nxt s1)) := (iterE 0 (by decide) s1 _ invL0 qE0
    (.succ rfl (.succ rfl (.zero _)))).1
  have := (h _ hu ((iterE 0 (by decide) s1 _ invL0 qE0
    (.succ rfl (.succ rfl (.zero _)))).2)).2
  unfold InvX at this
  rw [hu.1] at this
  revert this
  decide

/-! ## The joint witnesses -/

theorem w_loop_then_exit : ∃ (step : State → State → Prop) (bound : Nat) (body : Nat → Nat)
    (InvL : Nat → State → Prop) (variant : State → Nat) (Frame : State → State → Prop)
    (Q : State → Prop), LoopRule step bound body InvL variant Frame Q ∧
    ∃ (base ret : BitVec 64) (n : Nat), 0 < n ∧ ∃ (Inv : Nat → State → Prop) (Fin : State → Prop),
    (∀ u, InvL bound u → Q u → u.regs._PC = base ∧ Inv 0 u) ∧
    (∀ k s t, k + 1 < n → s.regs._PC = base + BitVec.ofNat 64 (4 * k) → Inv k s →
      step s t → t.regs._PC = base + BitVec.ofNat 64 (4 * (k + 1)) ∧ Inv (k + 1) t) ∧
    (∀ s t, s.regs._PC = base + BitVec.ofNat 64 (4 * (n - 1)) → Inv (n - 1) s →
      step s t → t.regs._PC = ret ∧ Fin t) ∧
    StepProgG step (LineI base n ret Inv Fin) (InLine base n) Q ∧
    (∀ k u t, k < n → u.regs._PC = base + BitVec.ofNat 64 (4 * k) → Inv k u →
      step u t → Q u → Q t) ∧
    ∃ s, InvL 0 s ∧ Q s :=
  ⟨stepE, 2, fun _ => 2, InvL, varE, FrameE, QE, ruleE, 0x100, 0x108, 2, by decide, InvX, FinX,
    bridgeE, bodyE, lastE, progE, keepE, s1, invL0, qE0⟩

theorem w_loop_then_exit_all : ∃ (step : State → State → Prop) (bound : Nat) (body : Nat → Nat)
    (InvL : Nat → State → Prop) (variant : State → Nat) (Frame : State → State → Prop)
    (Q : State → Prop), LoopRule step bound body InvL variant Frame Q ∧
    ∃ (base ret : BitVec 64) (n : Nat), 0 < n ∧ ∃ (Inv : Nat → State → Prop) (Fin : State → Prop),
    (∀ u, InvL bound u → Q u → u.regs._PC = base ∧ Inv 0 u) ∧
    (∀ k s t, k + 1 < n → s.regs._PC = base + BitVec.ofNat 64 (4 * k) → Inv k s →
      step s t → t.regs._PC = base + BitVec.ofNat 64 (4 * (k + 1)) ∧ Inv (k + 1) t) ∧
    (∀ s t, s.regs._PC = base + BitVec.ofNat 64 (4 * (n - 1)) → Inv (n - 1) s →
      step s t → t.regs._PC = ret ∧ Fin t) ∧
    (∀ k u t, k < n → u.regs._PC = base + BitVec.ofNat 64 (4 * k) → Inv k u →
      step u t → Q u → Q t) ∧
    ∃ s, InvL 0 s ∧ Q s ∧ ∃ t, RunG step (cost body bound + n) s t :=
  ⟨stepE, 2, fun _ => 2, InvL, varE, FrameE, QE, ruleE, 0x100, 0x108, 2, by decide, InvX, FinX,
    bridgeE, bodyE, lastE, keepE, s1, invL0, qE0, runN s1 _⟩

end CertiFFI.Card.Rules.Release.Export.D2049.LoopExit
