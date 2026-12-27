/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Interrupt.Cycle
public import CertiFFI.Card.Interrupt.Finish
public import CertiFFI.Card.Walk.Inverted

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
    (stop : ∀ rm am e x, Rel rm am → am.mem = m.mem → Stop rm r' am e x →
      (__DecodeA64 (real := Rat) m.regs._PC.toNat w : SailM Unit) m = .error (.User e) x →
      e = .Error_ExceptionTaken () ∧ ∃ v, userEnd x = .ok () v ∧
        Retry P k p l s v ∧ v.regs.PSTATE.EL ≠ 0#2) :
    Outcome P Config k p l s t := by
  letI := IsaWitness.Release.Export.SveV1Closed.modelFacts_Model_EndOfDecode
  rcases finish (good := fun v => Commit P k p l s v ∧ (v.regs.PSTATE.EL = 0#2 → Config l v))
    (bad := fun v => Retry P k p l s v ∧ v.regs.PSTATE.EL ≠ 0#2)
    off reach running cycle decoded commit stop with ⟨c,cfg⟩ | ⟨r,away⟩
  · exact Outcome.of_commit c cfg
  · exact Outcome.of_retry away r

/-- The reference cycle of the step decoded `w` at `a`, completed the
decode at `b` and ended the instruction. -/
structure RefRun (p : RunStep) (w : BitVec 32) (a b : State) : Prop where
  reach : ∃ f drawn, ReachExec (resetSeeV42 p.pre) f a drawn w
  running : Halted () a = .ok false a
  exec : CycleExecReady a
  decode : (__DecodeA64 (real := Rat) a.regs._PC.toNat w : SailM Unit) a = .ok () b
  done : EndOfInstructionPost b p.post

/-- `late` excludes the early end of an instruction through a taken
exception that stays at EL0, at the reached decoder input only. -/
theorem RefRun.ofDecoded {inv : InventoryWitnesses} {p : RunStep} {w : BitVec 32}
    {a b : State} {d : DecodedForm inv}
    (h : CertiFFI.Card.Walk.Decoded p.pre p.post w a b d)
    (late : ∀ x : State, (__DecodeA64 (real := Rat) a.regs._PC.toNat w : SailM Unit) a =
      .error (.User (.Error_ExceptionTaken ())) x → x.regs.PSTATE.EL ≠ 0#2) :
    RefRun p w a b := by
  rcases h.result with ok | ⟨taken,low⟩
  · exact ⟨h.reach,h.running,h.exec,ok,h.done⟩
  · exact (late b taken low).elim

/-- A ready reference state whose given cycle returns to EL0. -/
theorem RefRun.ofReady {p : RunStep} {pc : BitVec 64} {w : BitVec 32}
    (ready : IsaWitness.Release.Export.Walk.Ready p.pre pc w)
    (plain : CertiFFI.Card.Rules.Release.Export.CardNoRetry.NonRaiserWord w = true)
    (cycle : SailCycleV42 Rat p.pre p.post) (el : p.post.regs.PSTATE.EL = 0#2)
    (late : ∀ (a x : State) (d : DecodedForm IsaWitness.Release.Export.FormInventory.fullInventory),
      (∃ f drawn, ReachExec (resetSeeV42 p.pre) f a drawn w) →
      classify IsaWitness.Release.Export.FormInventory.fullInventory w = some d →
      UserReady d.form a → CycleExecReady a →
      (__DecodeA64 (real := Rat) a.regs._PC.toNat w : SailM Unit) a =
        .error (.User (.Error_ExceptionTaken ())) x → x.regs.PSTATE.EL ≠ 0#2) :
    ∃ a b d, RefRun p w a b ∧
      classify IsaWitness.Release.Export.FormInventory.fullInventory w = some d ∧
      UserReady d.form a := by
  obtain ⟨a,b,d,h⟩ := CertiFFI.Card.Walk.Ready.decoded ready plain cycle el
  exact ⟨a,b,d,RefRun.ofDecoded h (fun x => late a x d h.reach h.form h.ready h.exec),
    h.form,h.ready⟩

end CertiFFI.Card.Interrupt.Replay
end
