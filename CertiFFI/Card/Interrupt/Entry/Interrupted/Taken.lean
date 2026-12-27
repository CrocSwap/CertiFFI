/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.InterruptTaken
public import CertiFFI.Card.Interrupt.Entry.Interrupted.Drift
public import CertiFFI.Card.Rules.Release.Export.PollVector81
public import CertiFFI.Card.Interrupt.SameView
public import OSWitness.Standard.V1CallLinuxA
public import IsaWitness.ModelIface.Arch.Export.UserIrqEvents
public import IsaWitness.ModelIface.Arch.Export.S3Interrupt
public import IsaWitness.ModelIface.Step.Export.S3SyncEnd
public import IsaWitness.Release.Export.SveV1.Step

/-! An interrupt that is pending at EL0 can be taken by the next cycle, if interrupts are not masked,
`BTYPE` is 0 and the machine profile holds. -/

@[expose] public noncomputable section
namespace CertiFFI.Card.Interrupt.Entry.Interrupted
open Sail ArmFull ArmFull.Functions
open OSWitness.Contract OSWitness.Machine OSWitness.Linux OSWitness.Standard
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Translate IsaWitness.ModelIface.Model
open IsaWitness.Std.UserView IsaWitness.Std.MemModel.Bridge
open IsaWitness.Release.Export.FaultProjection IsaWitness.Release.Export.TwoRunMachineTop
open IsaWitness.Export.S3InterruptRoute
open CertiFFI.Card.Interrupt CertiFFI.Card.Rules.Release.Export
open CertiFFI.Card.Entry.Interrupted
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.step_StepFacts IsaWitness.Release.Export.SveV1Closed.modelFacts_ForArch
set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 2000000

/-- `s` with the virtual timer's interrupt pending. -/
def arrive (s : IsaWitness.Std.State) : IsaWitness.Std.State :=
  { s with regs := Register.__GIC_Pending.set (some .InterruptID_CNTV) s.regs }

/-- From BTYPE 0 the saved status is the whole interrupted one. -/
theorem userRegsOfSaved {s t : IsaWitness.Std.State} (el : s.regs.PSTATE.EL = 0#2)
    (h : SavedAt s t) : userRegs s = userRegs t := by
  obtain ⟨away,regs,dit,ssbs,bt,il⟩ := h
  simp only [OSWitness.Machine.userRegs,el,beq_self_eq_true,beq_eq_false_iff_ne.mpr away,
    Bool.false_eq_true,↓reduceIte,regs,dit,ssbs,bt,il]

theorem irq_taken {r : Launch} {P : VA → Prop} {k : LinuxK} {entry s : IsaWitness.Std.State}
    (cfg : entryConfig r P (MachineProfile entry) k s) (el : s.regs.PSTATE.EL = 0#2)
    (bt : s.regs.PSTATE.BTYPE = 0#2) (unmasked : s.regs.PSTATE.I = 0#1) :
    ∃ t, EntryStep Rat (arrive s) t ∧ t.regs.PSTATE.EL ≠ 3#2 ∧
      (entryOf (arrive s) t).kind = .irq ∧ (∀ v, cfgAt t v = cfgAt s v) ∧ t.mem = s.mem ∧
      userSide t = userSide s := by
  have drift : Drift s (arrive s) := Drift.pending s _
  have cq := (drift.keeps (r := r) (P := P) (k := k) (entry := entry)).1 cfg
  have elq : (arrive s).regs.PSTATE.EL = 0#2 := el
  unfold entryConfig OSWitness.Standard.EntryY.Config at cq
  rw [ite_eq_left elq] at cq
  have prof : MachineProfile entry (arrive s) := cq.1.2
  have ready := prof.interrupt
  obtain ⟨live, nmi, tme, ras⟩ := ready.config
  have ed := IsaWitness.ModelIface.Step.S3SyncEnd.Facts.edscrOk_of_off _ ready.ready.off
  have draw := IsaWitness.ModelIface.Step.TwoRun.cycleDraws_run (resetSeeV42 (arrive s))
  rcases IsaWitness.ModelIface.Arch.S3Interrupt.Facts.takePendingInterrupts_transported_arch
      _ (IsaWitness.ModelIface.Step.TwoRun.cycleReq (resetSeeV42 (arrive s)).choiceState)
      ready.ready.user ready.ready.off live nmi tme ras ed with
    ⟨u, skip, _⟩ | ⟨t, _, _, _, taken, _⟩
  · exact (IsaWitness.Release.Export.InterruptTaken.poll_takes _ _ ready.ready.user nmi tme ready.tge unmasked rfl rfl u skip).elim
  obtain ⟨lv, rec, _, levels, target, receipt, below⟩ :=
    takePending_irq_of_route _ _ ready.ready.user ready.ready.off live nmi tme ed (.inl ready.tge)
      taken
  have bits := IsaWitness.Std.Exception.receiptBits81 receipt (.inl rfl)
  obtain ⟨saved, maps, mem⟩ := async_projection_orClear ready.save ready.ready ready.config
    ready.host ready.tge ready.irq (by
      delta AsyncInterruptOutcome IsaWitness.Release.Export.BtypeNextCycle.TopInterrupted
      exact .inr ⟨_, _, _, _, draw, taken, rfl⟩)
  have regs : userRegs t = userRegs s :=
    ((userRegsOfSaved elq (saved.exact bt)).symm.trans (regsOfReset _)).trans rfl
  have maps' : ∀ v, cfgAt t v = cfgAt s v := fun v =>
    ((maps v).trans (IsaWitness.Std.Leak.AtEL.Irq.cfgAt_seeReset _ v)).trans (drift.cfg v)
  refine ⟨t, ⟨?_, elq, saved.1⟩, target ▸ below ready.irq, entryOf_kind_irq bits, maps', mem,
    CertiFFI.Card.Interrupt.same_view maps' mem regs⟩
  exact IsaWitness.Std.SveV1.topLevelOfInterrupt ready.ready.off draw taken

end CertiFFI.Card.Interrupt.Entry.Interrupted
