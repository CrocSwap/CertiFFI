/- SPDX-License-Identifier: Apache-2.0 -/
module
public import OSWitness.Deploy.Execution.Premises
public import CertiFFI.Card.Rules.Release.Interface.CT.V1
public import IsaWitness.Release.Export.SveReadOnly
public import IsaWitness.Release.Export.UserSveReached
import CertiFFI.Card.Execution.Cycle.Export.Core
import IsaWitness.Release.Export.SveObserver

public noncomputable section
open OSWitness.Deploy.Execution.Assumptions (L1CycleStartPremises357S)
open IsaWitness.Std.SveV1 (observedReach stageEntry)
open OSWitness.Deploy.Execution.Assumptions
open IsaWitness.Std.SveV1
open IsaWitness.ModelIface.Model IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView
open IsaWitness.Std.Translate IsaWitness.Std.Release IsaWitness.Std.SveV1
namespace CertiFFI.Card.Rules.Release.CT
set_option autoImplicit false

variable {canon inv : InventoryWitnesses} {s t : State} {c : Cfg} {acc : AccessDescriptor}

theorem fetchHyp (h : L1CycleStartPremises357S canon inv s c acc) : FetchHyp s c acc := by
  have u := OSWitness.Deploy.Execution.Proof.l1CycleStart357S_toS3HypFullG h
  exact ⟨u.ready, u.hacc, u.tr, u.noResidual, u.noStep, u.hnoReset, u.hnoIllegal, u.syncCfg,
    u.nonSecure, u.hdataBacked⟩

/-- Recover the actual decoder cut of any normal pilot step. Retain the selected
fetch update when transporting memory and the exact GPR file for operand reads. -/
theorem Normal.decoder {l : Layout} {i : Nat} {real : Type} [SailReal real] {tick : Tick}
    (step : Normal real l i s t tick) (h : L1CycleStartPremises357S canon inv s c acc) :
    ∃ drawn f x pa u, ReachExec s f x drawn (word l i) ∧
      okResult (translate c (memOf s) fetchAccess s.regs._PC) = some (pa, u) ∧
      x.mem = applyUpdate c.ee s.mem u ∧ x.regs.gpr = s.regs.gpr ∧
      x.regs.gpr[1] = (input l) ∧ x.regs.gpr[30] = (target l) ∧ x.regs._PC = pc l i ∧
      x.regs.__BranchTaken = false := by
  have hyp := fetchHyp h
  obtain ⟨d, f, x, reach⟩ := observedReach hyp step.fetched
  obtain ⟨⟨pa, u, ok, mem⟩, regs, _⟩ := stageEntry hyp reach
  obtain ⟨addr, branch⟩ := reachedPc hyp reach
  refine ⟨d, f, x, pa, u, reach, ok, mem, regs, ?_, ?_, addr.trans step.start, branch⟩
  · rw [regs, step.base]
  · rw [regs, step.lr]

end CertiFFI.Card.Rules.Release.CT
