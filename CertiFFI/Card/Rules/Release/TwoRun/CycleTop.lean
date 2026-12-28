/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.TwoRunCycleTop
public import CertiFFI.Card.Rules.Release.TwoRun.RunPair
public import IsaWitness.Release.Export.TwoRunWord
public import IsaWitness.Cycle.Export.S3V2Surge
public import CertiFFI.Card.Rules.Cycle.Interface.ProgramRunUser
public import IsaWitness.ModelIface.Step.Export.InstructionFacts.TwoRun.CycleDecode
public import IsaWitness.ModelIface.Step.Export.InstructionFacts.TwoRun.CycleDraws
public import IsaWitness.ModelIface.Step.Export.InstructionFacts.TwoRun.CycleEnd
public import IsaWitness.ModelIface.Step.Export.InstructionFacts.TwoRun.CycleFrame
public import IsaWitness.ModelIface.Step.Export.InstructionFacts.TwoRun.CycleMid
public import IsaWitness.ModelIface.Step.Export.InstructionFacts.TwoRun.CyclePending
public import IsaWitness.ModelIface.Step.Export.InstructionFacts.TwoRun.CycleReset
public import IsaWitness.ModelIface.Step.Export.InstructionFacts.TwoRun.ProfileOff
public import IsaWitness.Release.Export.InstructionFacts.TwoRun.CyclePrologue

/-!
# `Release.TwoRun.CycleTop`: the whole cycle and the user step (CT0 B1)

`topLevel_spair`: `__TopLevel` pairs from `S` to `S'`. Under `Debug.Off` the cycle is
`cycleDraws; interruptCatch req (resetCheck; userBody)` (`IsaWitness.Export.S3V2Surge.topLevel_eq`), and
`userBody` is `__InstructionExecute` (`userBody_eq`). The draws pair by `cycleDraws_spair`; the
interrupt poll returns `false` in both runs (`hpoll`, e.g. from `QuietPoll.takePending_quiet` with
no interrupt pending, claim condition `CC-TR-IRQPUBLIC`) and pairs by `takePending_spair_instr`;
the reset check by `resetCheck_spair`; the instruction step is a premise (`hbody`, e.g.
`instructionExecute_spair_stepFetched`). The top handler: a taken exception returns at once (end
label `S`, so `S.Le S'`), any other error is rethrown; the SError entry is a premise (`hserr`, to
be discharged by no SError on the cycle).

`stepPair_instrCycle`: a pairing of `__TopLevel` pairs `InstrCycle` steps; `stepPair_userCycle`
adds the SEE reset (`seeReset`, the same constant in both runs). With `runG_pair` this pairs whole
runs of `UserCycle`. Not a CT0 claim.
-/

public section
namespace CertiFFI.Card.Rules.Release.TwoRun
open IsaWitness.Release.TwoRun
open CertiFFI.Card.Rules.Std.Cycle
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.ModelIface.Model IsaWitness.Std IsaWitness.Std.TwoRun IsaWitness.Std.UserView
open IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof
open IsaWitness.ModelIface.Step.TwoRun (SPairAt.tryCatch)
set_option autoImplicit false

/-- **B1b.** A pairing of `__TopLevel` pairs `InstrCycle` steps. -/
theorem stepPair_instrCycle {real : Type} [SailReal real] {inv : InventoryWitnesses}
    {er : Event → Event} {S Se S' : SLab}
    (h : SPairM er S Se S' Eq (__TopLevel (real := real) () : SailM Unit)
      (__TopLevel (real := real) ())) :
    StepPair er (InstrCycle real inv) S S' := by
  intro s s' t t' hs ht ht'
  have p := h s s' hs
  unfold SPairAt at p
  rw [ht.1, ht'.1] at p
  exact ⟨p.2.1, p.2.2⟩

/-- **B1c.** The user step: the SEE reset, then an `InstrCycle` step. -/
theorem stepPair_userCycle {real : Type} [SailReal real] {inv : InventoryWitnesses}
    {er : Event → Event} {S S₀ S' : SLab}
    (hsee : ∀ s s', SLow S s s' → SLow S₀ (seeReset s) (seeReset s'))
    (h : StepPair er (InstrCycle real inv) S₀ S') :
    StepPair er (UserCycle real inv) S S' := by
  intro s s' t t' hs ht ht'
  obtain ⟨ho, hl⟩ := h _ _ t t' (hsee s s' hs) ht ht'
  exact ⟨(SameObs.nil (s := s) (s' := s') (t := seeReset s) (t' := seeReset s') rfl rfl).trans ho,
    hl⟩

end CertiFFI.Card.Rules.Release.TwoRun
