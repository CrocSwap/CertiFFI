/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Interrupt.Early
public import IsaWitness.Release.Export.TwoRunReplayReady
public import IsaWitness.ModelIface.Step.Export.TwoRunHaltedOff

/-! The actual cycle of a step that reached decode and execute fetched the
reference word and stood at a running decoder input. -/
@[expose] public noncomputable section
namespace CertiFFI.Card.Interrupt
open OSWitness.Contract OSWitness.Machine OSWitness.Linux
open IsaWitness.Std (State)
open IsaWitness.Std.Translate hiding userRegs
open IsaWitness.Release.Export.FaultProjection
open IsaWitness.Release.Export.TwoRunMachineTop
open CertiFFI.Card.Rules.Release.Export
open Sail ArmFull ArmFull.Functions IsaWitness.Std IsaWitness.Std.Cycle
open IsaWitness.Std.SveV1
open IsaWitness.Std.UserView (fetchWord?)
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.step_StepFacts
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.modelFacts_Model_EndOfDecode
set_option autoImplicit false
set_option maxRecDepth 20000

variable {P : VA → Prop} {k l : LinuxK} {p : RunStep} {s t : State}

theorem Reference.actualPrefix {w : BitVec 32} (ref : Reference P p w)
    (start : OpenStart P k p l s) (el : s.regs.PSTATE.EL = 0#2)
    (a : Access P l s) (clean : CodeClean p) (sep : FetchSeparated s)
    (ready : FetchReadyAt (resetSeeV42 s))
    (stage : DecodeExecFault Rat (resetSeeV42 s) t ∨ NormalInstrCommit Rat (resetSeeV42 s) t) :
    ∃ c acc f m d, FetchHyp (resetSeeV42 s) c acc ∧ ReachExec (resetSeeV42 s) f m d w ∧
      Halted () m = .ok false m ∧ fetchWord? (resetSeeV42 s) s.regs._PC = some w := by
  have reach : ∃ f m d, ReachExec (resetSeeV42 s) f m d w := by
    rcases stage with fault | normal
    · obtain ⟨req,s0,s1,s2,s3,d,pc,s4,f,m,fetched,draw,poll,reset,pre,addr,fetch,mid,_⟩ := fault
      exact ⟨f,m,d,ref.reach start el a clean sep ready draw poll reset pre addr fetch mid⟩
    · obtain ⟨req,s0,s1,s2,s3,d,pc,s4,f,m,_,_,fetched,draw,poll,reset,pre,addr,fetch,mid,_⟩ :=
        normal
      exact ⟨f,m,d,ref.reach start el a clean sep ready draw poll reset pre addr fetch mid⟩
  obtain ⟨f,m,d,reach⟩ := reach
  obtain ⟨c,acc,hyp,_⟩ := ready
  have live := (IsaWitness.Release.Export.TwoRunReplayReady.start hyp reach).1
  have halt : Halted () m = .ok false m := by
    rw [IsaWitness.ModelIface.ModelFacts.Model.EndOfDecode.Facts.halted_run,
      IsaWitness.ModelIface.Step.Export.TwoRunHaltedOff.haltedAt_false_of_debugOff live.1.off]
  refine ⟨c,acc,f,m,d,hyp,reach,halt,?_⟩
  obtain ⟨s4,rf,fetch,_⟩ := reach
  have eq : (resetSeeV42 s).regs._PC = p.pre.regs._PC := start.pc el ref.el
  have al : (resetSeeV42 s).regs._PC.toNat % 4 = 0 := eq.symm ▸ ref.aligned
  obtain ⟨_,got⟩ := word_of_fetch hyp al rf fetch
  rw [resetWord] at got ⊢
  exact got

end CertiFFI.Card.Interrupt
end
