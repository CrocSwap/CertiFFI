/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Rules.Release.TwoRun.ScalarLoad
public import IsaWitness.Release.Export.TwoRunMemReadAlignedWH
public import CertiFFI.Card.Rules.Release.TwoRun.StpWord
public import CertiFFI.Card.Rules.Release.TwoRun.ScalarStore
public import CertiFFI.Card.Rules.Release.Export.SvebLdpRead
public import IsaWitness.Release.Export.TwoRunMemWriteWH

/-! Aligned scalar reads and private stores, including a W pair spanning two quantities. -/
public section
namespace CertiFFI.Card.Rules.Release.TwoRun
open IsaWitness.ModelIface.Model IsaWitness.Std IsaWitness.Std.TwoRun
open IsaWitness.Release.TwoRun IsaWitness.ModelIface.Step.TwoRun
open CertiFFI.Card.Rules.Release.Export
set_option autoImplicit false
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.step_StepFacts IsaWitness.Release.Export.SveV1Closed.modelFacts_ForArch
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.modelFacts_Add_PairReads

theorem writeRelated {L : Lab} {s t : State} (lo : Low L s t)
    (walk : WalkCongr.WalkRegsEqHDE s.regs t.regs)
    (h : LoadReady L.pubMem s) (k : LoadReady L.pubMem t) : PrivateWrite.Related L.pubMem s t :=
  ⟨⟨h.el20,h.mde,h.hde,h.tlbOff,h.rmeOff,h.memPrem⟩,
    ⟨k.el20,k.mde,k.hde,k.tlbOff,k.rmeOff,k.memPrem⟩,walk,lo.choice,lo.occ,lo.mem⟩

theorem StpWord.writeEvents : StpWord.WriteEvents := by
  intro L s t va acc lo walk h k priv ws wt gpr plain align a b
  exact PrivateWrite.ready (writeRelated lo walk h k) h.tables priv ws wt gpr plain align a b

theorem StpWord.writeEvents8 : StpWord.EventsAt 8 := by
  intro L s t va acc lo walk h k _priv ws wt gpr plain align a b
  exact PrivateWrite.pair8 (writeRelated lo walk h k) h.tables ws wt gpr plain align a b

theorem StpWord.writeEvents8_4 : StpWord.LaneEvents 8 4 := by
  intro L s t va acc lo walk h k priv ws wt gpr plain align a b
  exact PrivateWrite.pair8_4 (writeRelated lo walk h k) h.tables priv ws wt gpr plain align a b

theorem ScalarStore.writeEvents : ScalarStore.WriteEvents := by
  intro L s t va n acc lo walk h k ws wt gpr plain align a b
  have size : n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16 := by
    obtain ⟨_,_,_,_,_,size,_⟩ := ws
    exact size
  exact PrivateWrite.scalar (writeRelated lo walk h k) h.tables ws wt gpr plain size align a b

theorem ScalarLoad.readEvents : ScalarLoad.ReadEvents := by
  intro L s t va n acc lo walk h k bs bt A gpr size align
  exact AlignedRead.scalar (writeRelated lo walk h k) h.tables bs bt A gpr size align

end CertiFFI.Card.Rules.Release.TwoRun
end
