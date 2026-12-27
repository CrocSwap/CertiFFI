/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Runtime.EntryCard.Interrupted.Round
public import CertiFFI.Card.Rules.Release.Export.S3RebuildMem
public import CertiFFI.Card.Rules.Release.Export.S3RebuildCfg
public import CertiFFI.Card.Rules.Release.Export.CycleKeepsUser

/-! The arrival of an interrupt as a step of the environment. -/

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
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.step_StepFacts IsaWitness.Release.Export.SveV1Closed.modelFacts_ForArch
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.step_S3MemHelpers
set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 2000000

theorem arrived {P : VA → Prop} {entry s : IsaWitness.Std.State}
    (D : OSWitness.Deploy.DeploymentConstraints (linuxOS record.vvar record.vdso record.fa))
    (cfg : entryConfig record P (MachineProfile entry) kernel s) :
    EntryY.Atomic record.vvar record.vdso record.fa Rat D record.tidOf record.main
      (KitMem.TagClosed P) (entryControls (MachineProfile entry)) kernel (arrival s) .environment
      kernel := by
  have step : OSWitness.Deploy.ArrivalStep (linuxOS record.vvar record.vdso record.fa)
      kernel kernel (arrival s) :=
    ⟨rfl, rfl, ⟨_, rfl⟩, _, _, _, rfl, fun _ => id, fun _ => id, fun _ => id⟩
  exact {
    closed := closed P
    action := ⟨rfl, .inr (.inr (.inl (.inr step))), fun _ _ _ _ h => by cases h; rfl⟩
    source := by
      delta V1ProcessFrame.Local V1ProcessFrame.ChangedOnly
      exact .inr step
    interrupt := trivial
    regions := fun _ _ => rfl
    returned := trivial
    restores := (arrival_restores cfg).2 }

end CertiFFI.Programs.Signer.Runtime.EntryCard.Interrupted
