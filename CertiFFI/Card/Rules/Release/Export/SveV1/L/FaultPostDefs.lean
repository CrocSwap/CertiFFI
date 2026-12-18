/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.OpenIgp
public import IsaWitness.ModelIface.Arch.Interface.S3Straddle
public import IsaWitness.ModelIface.Core.Interface.ModelFactsAdd.PairReads
public import IsaWitness.ModelIface.Step.Interface.S3DcKit
public import IsaWitness.ModelIface.Step.Export.InstructionData.Shims

@[expose] public noncomputable section
open IsaWitness.Std

open Sail Sail.ConcurrencyInterfaceV1 ArmFull
open IsaWitness.Std
open IsaWitness.Std.Translate
namespace CertiFFI.Card.Rules.Std.SveV1

set_option autoImplicit false
variable [IsaWitness.ModelIface.Step.StepFacts]
  [IsaWitness.ModelIface.Arch.S3Straddle.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Open.Translate.Internal.IgpCongr.Facts]
  [IsaWitness.ModelIface.ModelFacts.Add.PairReads.Facts]
  [dc : IsaWitness.ModelIface.Step.S3DcKit.Facts]

def FaultPostBI (va : BitVec 64) (acc : AccessDescriptor) (s t : State) : Prop :=
  ∃ c, cfgAt s va = some c ∧
    ∃ alt ∈ (translate c (memOf s) (accessOf acc true) va).alts,
      (∃ k l, alt.outcome = .fault k l) ∧ t.mem = applyUpdate c.ee s.mem alt.update ∧
      t.tags = s.tags

end CertiFFI.Card.Rules.Std.SveV1
