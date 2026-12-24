/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Interrupt.Entry.Interrupted.ReturnList
public import CertiFFI.Programs.Signer.Function.Runtime.EntryCard.Interrupted.PageOne.Again

/-! The returned state is a second start. -/

@[expose] public noncomputable section
open CertiFFI.Card.Interrupt.Entry CertiFFI.Card.Interrupt.Entry.Interrupted
namespace CertiFFI.Programs.Signer.Runtime.EntryCard.Interrupted.PageOne
open CertiFFI.Card.Interrupt.Entry.Interrupted.AfterReturn
open OSWitness.Contract OSWitness.Machine OSWitness.Linux OSWitness.Standard
open Sail ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Translate IsaWitness.ModelIface.Model
open IsaWitness.Std.MemModel.Bridge
open IsaWitness.Std.UserView IsaWitness.Std.Cycle.Proof IsaWitness.Std.Cycle.InstrFrame
open IsaWitness.Std.SveV1 IsaWitness.Std.Release IsaWitness.Std.Regime
open IsaWitness.ModelIface.ModelFacts.Model.LocFrame.Alg.Facts (agree_symm agree_of_frames)
open CertiFFI.Card.Interrupt CertiFFI.Card.Rules.Release.Export
open CertiFFI.Card.Rules.Release.Export.S3RebuildCfg
open CertiFFI.Card.Rules.Release.Export.CycleKeepsUser
open CertiFFI.Programs.Signer.Runtime (LaunchRecord)
open CertiFFI.Programs.Signer.Runtime.EntryCard
attribute [local instance] SveV1Closed.step_StepFacts SveV1Closed.modelFacts_ForArch
attribute [local instance] SveV1Closed.step_S3MemHelpers SveV1.stepSupplier
set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 2000000

/-- What `At.again` asks. -/
theorem alike_of_returned {s t : State} (h : AfterReturn.Returned s t) (pc : t.regs._PC = s.regs._PC)
    (idle : Register.__GIC_Pending.get t.regs = none) :
    Alike s t :=
  ⟨h.rebuild, pc, h.mem, h.tags, idle⟩

end CertiFFI.Programs.Signer.Runtime.EntryCard.Interrupted.PageOne
