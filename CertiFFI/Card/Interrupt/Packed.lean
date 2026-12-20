/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Interrupt.Cycle
public import CertiFFI.Card.Interrupt.Finish
public import IsaWitness.ModelIface.Step.Export.InstructionFacts.Proof.SveV1.C.End
import IsaWitness.Release.Export.SveV1.Step

/-! The outcome of an interrupted instruction from its followed decode. -/
@[expose] public noncomputable section
namespace CertiFFI.Card.Interrupt.Replay
open OSWitness.Contract OSWitness.Machine OSWitness.Linux OSWitness.Deploy
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.ModelIface.Model
open IsaWitness.Std.UserView IsaWitness.Std.Exception
open Sail ArmFull ArmFull.Functions
set_option autoImplicit false

variable {Rel : State → State → Prop}
  {Stop : State → State → State → exception → State → Prop}
  {P : VA → Prop} {Config : LinuxK → State → Prop} {k l : LinuxK} {p : RunStep}

/-- A completed decode retires into a commit. A taken exception leaves
EL0 with at most a partial effect. -/
theorem outcome {s f m t r' : State} {drawn : __InstrEnc × BitVec 32} {w : BitVec 32}
    (off : Debug.Off (resetSeeV42 s)) (reach : ReachExec (resetSeeV42 s) f m drawn w)
    (running : Halted () m = .ok false m) (cycle : SailCycleV42 Rat s t)
    (decoded : Decoded Rat Rel Stop w r' m)
    (commit : ∀ x, Rel r' x →
      (__DecodeA64 (real := Rat) m.regs._PC.toNat w : SailM Unit) m = .ok () x →
      ∃ u v, PMUEvent PMU_EVENT_INST_RETIRED x = .ok () u ∧ userEnd u = .ok () v ∧
        Commit P k p l s v ∧ (v.regs.PSTATE.EL = 0#2 → Config l v))
    (stop : ∀ rm rn am e x, Rel rm am → Stop rm rn am e x →
      (__DecodeA64 (real := Rat) m.regs._PC.toNat w : SailM Unit) m = .error (.User e) x →
      e = .Error_ExceptionTaken () ∧ ∃ v, userEnd x = .ok () v ∧
        Retry P k p l s v ∧ v.regs.PSTATE.EL ≠ 0#2) :
    Outcome P Config k p l s t := by
  letI := CertiFFI.Card.Rules.Release.Export.SveV1Closed.modelFacts_Model_EndOfDecode
  rcases finish (good := fun v => Commit P k p l s v ∧ (v.regs.PSTATE.EL = 0#2 → Config l v))
    (bad := fun v => Retry P k p l s v ∧ v.regs.PSTATE.EL ≠ 0#2)
    off reach running cycle decoded commit stop with ⟨c,cfg⟩ | ⟨r,away⟩
  · exact Outcome.of_commit c cfg
  · exact Outcome.of_retry away r

/-- The reference cycle of the step decoded `w` at `a`, completed the
decode at `b` and retired. -/
structure RefRun (p : RunStep) (w : BitVec 32) (a b : State) : Prop where
  reach : ∃ f drawn, ReachExec (resetSeeV42 p.pre) f a drawn w
  decode : (__DecodeA64 (real := Rat) a.regs._PC.toNat w : SailM Unit) a = .ok () b
  retire : ∃ u, PMUEvent PMU_EVENT_INST_RETIRED b = .ok () u ∧ userEnd u = .ok () p.post

attribute [local instance] IsaWitness.Std.SveV1.stepSupplier in
/-- A decode that completes in a ready state is the reference run. -/
theorem RefRun.ofReady {p : RunStep} {w : BitVec 32} {f a b : State}
    {drawn : __InstrEnc × BitVec 32}
    (off : Debug.Off (resetSeeV42 p.pre)) (reach : ReachExec (resetSeeV42 p.pre) f a drawn w)
    (running : Halted () a = .ok false a) (cycle : SailCycleV42 Rat p.pre p.post)
    (decode : (__DecodeA64 (real := Rat) a.regs._PC.toNat w : SailM Unit) a = .ok () b)
    (ready : CycleExecReady b) : RefRun p w a b := by
  letI := CertiFFI.Card.Rules.Release.Export.SveV1Closed.modelFacts_Model_EndOfDecode
  obtain ⟨u,v,event,done,_⟩ := IsaWitness.Std.SveV1.finishRetired ready
  change PMUEvent PMU_EVENT_INST_RETIRED b = .ok () u at event
  obtain ⟨s4,⟨req,s0,s1,s2,s3,draw,poll,reset,pre,addr⟩,fetch,mid⟩ := reach
  have same := IsaWitness.Release.Export.TwoRunMachineTop.machineTop_of_decodeA64_ok
    (real := Rat) off draw poll reset pre addr fetch mid running decode event done
  have top : IsaWitness.Std.Cycle.machineTop Rat (resetSeeV42 p.pre) = .ok () p.post := cycle
  rw [top] at same
  cases same
  exact ⟨⟨f,drawn,s4,⟨req,s0,s1,s2,s3,draw,poll,reset,pre,addr⟩,fetch,mid⟩,decode,u,event,done⟩

end CertiFFI.Card.Interrupt.Replay
end
