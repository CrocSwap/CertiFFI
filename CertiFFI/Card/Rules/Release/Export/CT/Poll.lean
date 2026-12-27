/- SPDX-License-Identifier: Apache-2.0 -/
module
public import OSWitness.Deploy.Execution.Premises
public import CertiFFI.Card.Rules.Release.Export.CT.DecoderFrame
public import CertiFFI.Card.Rules.Release.Export.CT.Fetch
import IsaWitness.Release.Export.SveObserver
import IsaWitness.ModelIface.Step.Export.UserSvcObserver

public noncomputable section
open OSWitness.Deploy.Execution.Assumptions (L1CycleStartPremises357S)
open IsaWitness.Std.SveV1 (observedReach observedView stageEntry)
open OSWitness.Deploy.Execution.Assumptions
open IsaWitness.Std.SveV1
open CertiFFI.Card.Rules.Release.CT.Layout
open CertiFFI.Card.Rules.Release.CT.Placed
open IsaWitness.ModelIface.Model IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView
open IsaWitness.Std.Translate IsaWitness.Std.Release IsaWitness.Std.SveV1
namespace CertiFFI.Card.Rules.Release.CT
set_option autoImplicit false

variable {canon inv : InventoryWitnesses} {s : State} {c : Cfg} {acc : AccessDescriptor}
variable {l : Layout} {w : BitVec 32}

/-- When a word is installed at an aligned PC, the pre-decode observation requires
exactly a successful interrupt poll. No retiring cycle is assumed. -/
theorem pollIff (h : L1CycleStartPremises357S canon inv s c acc)
    (aligned : s.regs._PC.toNat % 4 = 0) (installed : fetchWord? s s.regs._PC = some w) :
    Exception.SvcDecode.cycleA64Word s = some w ↔
      ∃ req p u, cycleDraws s = .ok req p ∧ TakePendingInterrupts req p = .ok false u := by
  refine ⟨IsaWitness.ModelIface.Step.Export.UserSvcObserver.pendingFalse, ?_⟩
  rintro ⟨_, _, _, draw, poll⟩
  exact (observedView (fetchHyp h) draw poll aligned).mpr installed

theorem decoderOfPoll (h : L1CycleStartPremises357S canon inv s c acc)
    (placed : Placed l s s.regs._PC c) (aligned : s.regs._PC.toNat % 4 = 0)
    (installed : fetchWord? s s.regs._PC = some w)
    (poll : ∃ req p u, cycleDraws s = .ok req p ∧ TakePendingInterrupts req p = .ok false u) :
    ∃ drawn f x, ReachExec s f x drawn w ∧
      x.regs.gpr = s.regs.gpr ∧ x.regs._PC = s.regs._PC ∧ x.regs.__BranchTaken = false ∧
      ∀ j : Fin 8, x.mem.get? (l.inputPA + j.val) = s.mem.get? (l.inputPA + j.val) := by
  have obs := (pollIff h aligned installed).mpr poll
  have hyp := fetchHyp h
  obtain ⟨d, f, x, reach⟩ := observedReach hyp obs
  obtain ⟨⟨_, _, ok, mem⟩, regs, _⟩ := stageEntry hyp reach
  obtain ⟨addr, branch⟩ := reachedPc hyp reach
  refine ⟨d, f, x, reach, regs, addr, branch, fun j => ?_⟩
  rw [mem]
  exact placed.fetchUpdate ok j

end CertiFFI.Card.Rules.Release.CT
