/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.SvcNoSee
public import OSWitness.Deploy.Execution.Premises
public import IsaWitness.Release.Export.Retry
public import OSWitness.Deploy.Execution.SvcHost
public import CertiFFI.Card.Execution.Proof.Entry.SvcNoRetry
public import CertiFFI.Card.Execution.Proof.Entry.EntryHostCycle
public import IsaWitness.Release.Export.Proof.Entry.ResetRunFacts
public import IsaWitness.Forms.Export.SeeClean
import IsaWitness.Release.Export.InstructionFacts.S3V2Wiring

open OSWitness.Deploy.Execution.Assumptions (L1CycleStartPremises357S)
open IsaWitness.Release.Export.Host (svcNoSee)
public section
open OSWitness.Deploy.Execution.Assumptions
open IsaWitness.Release.Export.FormInventory
open IsaWitness.ModelIface.Model
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.Release
open IsaWitness.Cycle.Proof.S3V2 IsaWitness.Cycle.Proof.User.Entry CertiFFI.Card.Execution.Proof.Entry
open IsaWitness.Release.Export.FormInventory IsaWitness.Release.Export.Retry
namespace CertiFFI.Card.Execution.Release.Export.Host
set_option autoImplicit false

theorem svc_no_retry [IsaWitness.ModelIface.Step.UserSvc.Facts]
    {real : Type} [SailReal real] [SailReal.Laws real]
    {inv : InventoryWitnesses} {s t : State} {c : Translate.Cfg} {acc : AccessDescriptor}
    (start : L1CycleStartPremises357S fullInventory inv s c acc)
    (hw : Boundary.cycleSvcWord s ≠ none) : ¬ NoTargetRetryV2 real inv s t :=
  svc_no_retry_of_noSee start hw svcNoSee

end CertiFFI.Card.Execution.Release.Export.Host
end
