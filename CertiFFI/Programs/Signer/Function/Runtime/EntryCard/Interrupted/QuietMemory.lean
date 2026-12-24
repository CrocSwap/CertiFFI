/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Runtime.EntryCard.Interrupted.Handled
public import CertiFFI.Card.Rules.Release.Export.S3RebuildMem
public import CertiFFI.Card.Rules.Release.Export.S3RebuildCfg
public import CertiFFI.Card.Rules.Release.Export.CycleKeepsUser

/-! No other observer writes the user's memory, from the memory of the state. -/

@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Runtime.EntryCard.Interrupted
open CertiFFI.Card.Interrupt.Entry CertiFFI.Card.Interrupt.Entry.Interrupted
open OSWitness.Contract OSWitness.Machine OSWitness.Linux OSWitness.Standard
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Translate IsaWitness.ModelIface.Model
open IsaWitness.Std.UserView IsaWitness.Std.Cycle.InstrFrame
open IsaWitness.ModelIface.ModelFacts.Model.LocFrame.Alg.Facts (agree_symm)
open CertiFFI.Card.Interrupt CertiFFI.Card.Rules.Release.Export
open CertiFFI.Card.Rules.Release.Export.S3RebuildCfg
open CertiFFI.Card.Rules.Release.Export.CycleKeepsUser
open CertiFFI.Programs.Signer.Runtime.EntryCard
open CertiFFI.Programs.Signer.Runtime.Seal CertiFFI.Programs.Signer.Runtime.Seal.ProgramWitness
open CertiFFI.Programs.Signer.Runtime.Seal.ArchWitness
open CertiFFI.Programs.Signer.Runtime.Seal.Evidence CertiFFI.Programs.Signer.Runtime.Seal.Evidence.Join
attribute [local instance] SveV1Closed.step_StepFacts SveV1Closed.modelFacts_ForArch
attribute [local instance] SveV1Closed.step_S3MemHelpers
set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 2000000

theorem quiet_of_mem {s : IsaWitness.Std.State} (mem : userMem s = userMem state) : Quiet s := by
  unfold Quiet
  change readLE (userMem s) (ProcessChecks.base + 8) 8 = some 0
  rw [mem]
  exact ProcessChecks.zeroRead _ _ _ (ProcessChecks.csByte readback)

end CertiFFI.Programs.Signer.Runtime.EntryCard.Interrupted
