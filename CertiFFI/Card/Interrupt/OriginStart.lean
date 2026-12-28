/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Interrupt.MachineProfile
import CertiFFI.Card.Rules.Release.Export.S3RebuildMem
import IsaWitness.ModelIface.Step.Export.DebugOffAgree
import IsaWitness.Forms.Export.InstructionFacts.Common.Data0
import IsaWitness.ModelIface.Arch.Export.ArchFacts

public section
namespace CertiFFI.Card.Interrupt
open OSWitness.Machine IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Translate
open IsaWitness.ModelIface.Model IsaWitness.ModelIface
open IsaWitness.ModelIface.ModelFacts.Model.LocFrame.Alg.Facts (agree_symm agree_of_frames)
open CertiFFI.Card.Rules.Release.Export
open ArmFull ArmFull.Functions
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.modelFacts_ForArch IsaWitness.Release.Export.SveV1Closed.step_StepFacts
set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 2000000

variable {entry s : State}

theorem MachineProfile.dataAtStart (h : MachineProfile entry s) : DataMemoryBacked s := by
  have cfg := (WalkFrame.reset s).cfg
  have b := h.backing
  constructor
  · intro v; rw [← cfg]; exact b.cfg v
  · intro v c x
    exact b.walkBacked v c ((cfg v).trans x)
  · intro v c x
    exact b.pageBacked v c ((cfg v).trans x)
  · intro v c x a nf wr alt mem p attrs n g ok w d y
    exact b.tablesProtected v c ((cfg v).trans x) a nf wr alt mem p attrs n g ok w d ((cfg w).trans y)
  · have sep : ∀ l ∈ IsaWitness.Release.Export.S3RebuildCfg.rebuildLocs, ∀ w ∈ IsaWitness.Forms.Impl.BtiStep.seeFootprint,
        w.overlaps l = false := by decide +kernel
    have ag : Agree IsaWitness.Release.Export.S3RebuildCfg.rebuildLocs (resetSeeV42 s).regs s.regs := by
      intro l hl
      have fr : Agree [l] s.regs (resetSeeV42 s).regs :=
        agree_of_frames (IsaWitness.Forms.Impl.BtiStep.see_frames (-1)) (sep l hl) s.regs
      exact agree_symm fr l (.head _)
    have e := h.early.ready
    exact IsaWitness.Release.Export.S3RebuildMem.littleEndian_of_agree ag
      ⟨e.el0,e.aarch64,e.noAArch32Above,e.aa64el0⟩
      ⟨e.el0,e.aarch64,e.noAArch32Above,e.aa64el0⟩ b.littleEndian

theorem MachineProfile.mmu (h : MachineProfile entry s) :
    _get_SCTLR_EL2_Type_M (Register.SCTLR_EL2.get s.regs) = 1#1 := by
  obtain ⟨c,cfg⟩ := Option.isSome_iff_exists.mp (h.dataAtStart.cfg 0)
  obtain ⟨_,facts⟩ := Arch.ArchFacts.Translate.Internal.Facts.Facts.cfgAt_facts
    (hMF := IsaWitness.Release.Export.SveV1Closed.modelFacts_ForArch) cfg
  have on := facts.s1
  rw [h.replay.2.2.2.1 _ _ cfg] at on
  change some (_get_SCTLR_EL2_Type_M (Register.SCTLR_EL2.get s.regs) == 1#1) = some true at on
  exact beq_iff_eq.mp (Option.some.inj on)

theorem MachineProfile.nonSecure (h : MachineProfile entry s) :
    UserView.NonSecureCycle s.regs :=
  ⟨h.early.ns.1,h.early.ns.2.1,h.early.ns.2.2⟩

theorem MachineProfile.off (h : MachineProfile entry s) : Debug.Off s := by
  have sep : ∀ l ∈ Step.DebugOffAgree.debugOffLocs, ∀ w ∈ IsaWitness.Forms.Impl.BtiStep.seeFootprint,
      w.overlaps l = false := by decide +kernel
  refine Step.DebugOffAgree.debugOff_of_agree h.early.ready.cfg.debugOff rfl rfl rfl ?_ rfl rfl rfl
  intro l hl
  have fr : Agree [l] s.regs (resetSeeV42 s).regs :=
    agree_of_frames (IsaWitness.Forms.Impl.BtiStep.see_frames (-1)) (sep l hl) s.regs
  exact agree_symm fr l (.head _)

end CertiFFI.Card.Interrupt
end
