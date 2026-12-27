/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.SveV1.S.EntryDefs
public import IsaWitness.Chip.Interface.SveV1.S
public import IsaWitness.ModelIface.Step.Export.InstructionData.DataVA

open IsaWitness.Std.SveV1 (StoreEffectWith)
@[expose] public noncomputable section

open IsaWitness.Std
open IsaWitness.Std.SveV1
open Sail Sail.ConcurrencyInterfaceV1 ArmFull
open IsaWitness.Std

namespace CertiFFI.Card.Rules.Std.SveV1
open Leak

set_option autoImplicit false

def StoreEffect (s x : State) (w : BitVec 32) (p : BytePlan)
    (res : EStateM.Result (Sail.Error exception) State Unit) : Prop :=
  StoreEffectWith (fun t => ∃ n ≤ p.lanes.length,
    Observed dataVATraceV3 x t p true (p.lanes.take n)) s x w p res

end CertiFFI.Card.Rules.Std.SveV1
