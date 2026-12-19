/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Execution.Release.Export.DirectExit
open IsaWitness.Release.Export.FormInventory
open Sail ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.UserView
open IsaWitness.Std.Exception IsaWitness.Std.Regime IsaWitness.Cycle.Proof.User CertiFFI.Card.Execution.Proof
open IsaWitness.ModelIface.Step.Export.UserFp
open IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal
open IsaWitness.Cycle.Proof.User.Effects CertiFFI.Card.Execution.Proof.Effects CertiFFI.Card.Execution.Proof.Faults
open IsaWitness.Release.Export.FormInventory CertiFFI.Card.Execution.Release.Export.Retry
namespace CertiFFI.Card.Execution.Release.Export.Faults
set_option autoImplicit false
public section
variable [IsaWitness.ModelIface.ModelFacts.ForArch]
  [IsaWitness.ModelIface.ModelFacts.Add.PairReads.Facts] [IsaWitness.ModelIface.Step.StepFacts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchCongr.Open]
  [IsaWitness.ModelIface.Arch.UserEntryFlags.Facts]
variable {inv : InventoryWitnesses}
variable {real : Type} [SailReal real] [SailReal.Laws real]
    {s : State} {c : Translate.Cfg} {acc : AccessDescriptor}
    [hF : IsaWitness.Cycle.Proof.S3V2Top.Facts fullInventory]
    [RestoreAlg.Facts] [RestoreCompose.Facts]
theorem otherFormRegs_of_census [IsaWitness.Cycle.Proof.S3V2Top.Leaves]
    [RestoreComposeMono.Facts] [IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchTransport.Facts]
    [IsaWitness.ModelIface.Step.S3DataAbort.Facts]
    (H : S3HypFullG fullInventory inv s c acc)
    (facts : ∀ sF sX drawn w r (d : DecodedForm inv) (cs : Case d.witness.spec.Fields),
      ReachExec s sF sX drawn w → ExecForm real inv w sX r d cs →
      ErrorCase real r d cs) : OtherFormRegs real inv s :=
  otherFormRegs_of_faultCases H directEntry (fun a b c d e f g h k =>
    Or.inl (facts a b c d e f g h k))

end
end CertiFFI.Card.Execution.Release.Export.Faults
