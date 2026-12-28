/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.ReadReadyViewTc
public import IsaWitness.Release.Export.ReadReadyViewFacts
public import CertiFFI.Card.Rules.Release.Export.S3RebuildStart
public import IsaWitness.Release.Export.CardMemArm
public import IsaWitness.Release.Export.SvebSiteMemFacts
public import IsaWitness.Release.Export.SvebLeafFlags
/-!
# `Release.Export.ReadReadyViewTc`: the single-load `ReadReady` for any tag-check flag

The earlier load readiness rule fixes the access descriptor's tag-check flag to `true` (a non-`SP`
base); an `SP`-based load (`Rn = 31`, D2286 Ph1.3) plans its read with the flag `false`
(`CardMemArm.loadUArm`: `Rn.toNat != 31`). The same proof with the flag free:
`dataLoadAcc_accGPR0T`, `accScope_accGPR0T`, `ldr_readReadyT`.
-/

open IsaWitness.Release.Export.ReadReadyView (MachineScope readReady_congr readReady_of_view unalignedReadOk_of_normal)
open IsaWitness.Release.Export.SvebM1b (site_mem site_view)
@[expose] public noncomputable section
set_option autoImplicit false

namespace CertiFFI.Card.Rules.Release.Export.ReadReadyViewTc
open IsaWitness.Release IsaWitness.Release.Export
open IsaWitness.Std IsaWitness.ModelIface.Model IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof
open IsaWitness.Std.Translate IsaWitness.Std.UserView IsaWitness.Std.Release
open IsaWitness.Release.Export.SvebM1b
open IsaWitness.Release.Export.CodeFetchView
open IsaWitness.Release.Export.CodeFetchView
open CertiFFI.Card.Rules.Release.Export.S3Rebuild CertiFFI.Card.Rules.Release.Export.S3RebuildStart
open IsaWitness.Forms.Impl

local instance : IsaWitness.ModelIface.Step.StepFacts := IsaWitness.Std.SveV1.stepSupplier
local instance : IsaWitness.Cycle.Proof.S3V2Top.Leaves := s3V2Leaves_of_remaining
local instance :
    IsaWitness.Cycle.Proof.S3V2Top.Facts IsaWitness.Release.Export.FormInventory.fullInventory :=
  s3V2Facts_of_remaining IsaWitness.Release.Export.FormInventory.fullInstance rfl

set_option maxRecDepth 20000
set_option maxHeartbeats 1800000

end CertiFFI.Card.Rules.Release.Export.ReadReadyViewTc
