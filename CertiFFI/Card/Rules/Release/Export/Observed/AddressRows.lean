/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.Observed.AddressRows
public import IsaWitness.Release.Export.Observed.Address
public import IsaWitness.Release.Export.SveChangedFar
public import IsaWitness.Release.Export.UserSveFar
open IsaWitness.Std.SveV1 (changedFar)
open IsaWitness.Std.SveV1
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.SveV1
open IsaWitness.Std.Exception IsaWitness.Std.Regime IsaWitness.Chip IsaWitness.Chip.GB10
open IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof
namespace CertiFFI.Card.Rules.Release.Observed.Address
open IsaWitness.Release.Observed.Address
set_option autoImplicit false
public section

theorem regressions : matchesFar .invalid 0x1000 0xffff ∧
    matchesFar (.granule 12) 0x1000 0x1fff ∧ ¬ matchesFar .exactByte 0x1000 0x1fff ∧
    ¬ matchesFar (.granule 12) 0x1000 0x2000 := by
  unfold matchesFar
  decide +kernel

section
variable [IsaWitness.ModelIface.ModelFacts.ForArch]
  [IsaWitness.ModelIface.ModelFacts.Add.PairReads.Facts]
  [IsaWitness.ModelIface.Step.StepFacts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchCongr.Open]
  [da : IsaWitness.ModelIface.Step.S3DataAbort.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Fetch.Internal.Receipt.Transport.Facts]
  {va : BitVec 64} {fault : FaultRecord} {u s z final : State}

end

end
end CertiFFI.Card.Rules.Release.Observed.Address
