/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Cycle.Interface.S3.V2
public import IsaWitness.Cycle.Export.InstructionData.Proof.S3V2.Class
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.ForArch
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Exception.Internal.RestoreAlg
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Exception.Internal.RestoreCompose
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Exception.Internal.RestoreComposeMono
import IsaWitness.Cycle.Export.InstructionFacts.Proof.S3V2.Top

public section
namespace CertiFFI.Card.Execution.Cycle.Export.RunScoped

open IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof in
theorem runScoped {canon : InventoryWitnesses} [IsaWitness.ModelIface.ModelFacts.ForArch]
    [IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.RestoreAlg.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.RestoreCompose.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.RestoreComposeMono.Facts]
    [IsaWitness.Cycle.Proof.S3V2Top.Leaves] [IsaWitness.Cycle.Proof.S3V2Top.Facts canon] :
    FormRunScopedByCfg canon @LandScopeQ357S :=
  formRun_scoped_closed

end CertiFFI.Card.Execution.Cycle.Export.RunScoped
