/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Rules.Release.Interface.CT.Boundary
public import CertiFFI.Card.Execution.Proof.Entry.SvcHost
public import CertiFFI.Card.Execution.Proof.Entry.SvcNoRetry
public import CertiFFI.Card.Execution.Proof.Entry.EntryHostCycle
public import IsaWitness.Release.Export.Proof.Entry.ResetRunFacts

public noncomputable section
open CertiFFI.Card.Rules.Release.CT.Layout
open IsaWitness.ModelIface.Model IsaWitness.Std IsaWitness.Std.Cycle
open IsaWitness.Cycle.Proof.User.Entry
namespace CertiFFI.Card.Rules.Release.CT
set_option autoImplicit false

variable {real : Type} [SailReal real] {l : Layout} {s t : State}
variable {i : Nat} {xs : List Tick}

/-- The bridge is definitional, including the constant used by ResetRun. -/
theorem boundary_d306 (u : State) (a : Tick) (rest : List Tick) :
    boundary u (a :: rest) = resetSeeState u := rfl

theorem boundary_terminal (u : State) : boundary u [] = u := rfl

theorem boundary_events (u : State) (rest : List Tick) :
    (boundary u rest).events = u.events := by cases rest <;> rfl

theorem BoundaryRun.endpoint (h : BoundaryRun real l t i s xs) :
    i + xs.length = l.loads + 1 ∧ t.regs._PC = (target l) := by
  induction xs generalizing i s with
  | nil => rw [BoundaryRun] at h; cases h.2.1; exact ⟨h.1, h.2.2⟩
  | cons a xs ih =>
    rw [BoundaryRun] at h
    obtain ⟨u, _, rest⟩ := h
    obtain ⟨count, last⟩ := ih rest
    exact ⟨by rw [List.length_cons]; omega, last⟩

theorem BoundaryRun.rawStep {a b : Tick} (h : BoundaryRun real l t i s (a :: b :: xs)) :
    ∃ u, Normal real l i s u a ∧ BoundaryRun real l t (i+1) (resetSeeState u) (b :: xs) := by
  rw [BoundaryRun] at h
  exact h

theorem BoundaryRun.last {a : Tick} (h : BoundaryRun real l t i s [a]) :
    i = l.loads ∧ Normal real l i s t a := by
  rw [BoundaryRun] at h
  obtain ⟨u, step, rest⟩ := h
  rw [BoundaryRun, boundary_terminal] at rest
  cases rest.2.1
  exact ⟨Nat.succ.inj rest.1, step⟩
end CertiFFI.Card.Rules.Release.CT
