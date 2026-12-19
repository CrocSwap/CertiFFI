/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Rules.Release.TwoRun.LdpReadFactsDef

@[expose] public section
namespace CertiFFI.Programs.Signer.Function.Evidence.Release.Export.CT0LdpCard
open Sail ArmFull IsaWitness.ModelIface.Model IsaWitness.Std
open IsaWitness.Forms
set_option autoImplicit false

/-- The per-state facts of an `LDP` word's paired read. -/
def LdpReadFacts (pubMem : Nat → Prop) (x : Impl.Forms.LoadStore.LdpOffset.Fields) (s : State) :
    Prop :=
  CertiFFI.Card.Rules.Release.TwoRun.LdpReadFacts.LdpReadFacts pubMem x s

end CertiFFI.Programs.Signer.Function.Evidence.Release.Export.CT0LdpCard
