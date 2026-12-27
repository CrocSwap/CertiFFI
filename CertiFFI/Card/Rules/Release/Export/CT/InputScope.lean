/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Execution.Assumptions.Premises
public import CertiFFI.Card.Rules.Release.Export.CT.Fetch
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.Memory.Defs.AccDescEL0
import IsaWitness.ModelIface.Arch.Export.ArchFacts
import IsaWitness.ModelIface.Arch.Export.IgpCongr
import IsaWitness.ModelIface.Core.Export.ModelFacts
import IsaWitness.ModelIface.Core.Export.ModelFactsAdd

public noncomputable section
open CertiFFI.Card.Execution.Assumptions
open IsaWitness.Release.Export.Assumptions.ChipPremises
open CertiFFI.Card.Execution.Assumptions.L1CycleStartPremises357S
open IsaWitness.Release.Export.Assumptions.RunPremises
open CertiFFI.Card.Rules.Release.CT.Related
open IsaWitness.ModelIface.Model IsaWitness.Std IsaWitness.Std.Translate IsaWitness.Std.UserView
open IsaWitness.Std.CT IsaWitness.Std.Leak IsaWitness.Std.Mem
namespace CertiFFI.Card.Rules.Release.CT
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1000000

/-- The unsigned-immediate pilot uses X1, so tag checking is requested. The
unconstrained fields of the initial descriptor draw do not restrict this result. -/
theorem inputScope (l : Layout) {inv : Cycle.InventoryWitnesses} {s : State} {f : Cfg}
    {fetch : AccessDescriptor}
    (h : CertiFFI.Card.Execution.Assumptions.L1CycleStartPremises357S inv inv s f fetch)
    (draw : AccessDescriptor) :
    ∃ c, InScope s (input l) (accGPR0 .MemOp_LOAD false false true draw s.regs) c := by
  have base := (fetchScope h).1
  have ram := h.osMaintained.dataBacked
  obtain ⟨c, cfg⟩ := Option.isSome_iff_exists.mp (ram.cfg (input l))
  obtain ⟨_, facts⟩ := IsaWitness.Std.Translate.Proof.cfgAt_facts cfg
  have ns := h.chip.nonSecure
  have security : security0 s.regs = .SS_NonSecure := by
    unfold security0
    simp only [ns.1, ns.2.1, ns.2.2, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true]
    rfl
  have tx : tmeFlag s.regs = false := by
    rcases h.runState.noTx with absent | zero
    · simp [tmeFlag, absent]
    · unfold tmeFlag
      change (featureAt s.regs .FEAT_TME && decide (s.regs.TSTATE.depth > 0)) = false
      simp [zero]
  refine ⟨c, cfg, rfl, security, .inl rfl, ⟨tx, rfl, rfl, rfl, rfl, rfl⟩, facts.s1,
    base.execEL0, base.aarch64, base.aa64el0, base.noA32, ?_, base.noSPE, base.debugQuiet, ?_⟩
  · exact base.curSS.trans (congrArg some (base.nonsecure.trans security.symm))
  · intro a read i hi
    have backed := ram.walkBacked (input l) c cfg _ rfl a read i hi
    have off := backed.2
    simp only [isMMIO, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at off
    exact ⟨backed.1, off⟩

/-- The oracle draw on the two related starting states ignores physical memory. -/
theorem Related.draw {l : Layout} {s t : State} (pair : Related l s t) :
    adDraw s = adDraw t := by
  rw [← pair.control]
  rfl

end CertiFFI.Card.Rules.Release.CT
