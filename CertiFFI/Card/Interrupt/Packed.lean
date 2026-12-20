/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Interrupt.Cycle
public import CertiFFI.Card.Interrupt.Finish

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

end CertiFFI.Card.Interrupt.Replay
end
