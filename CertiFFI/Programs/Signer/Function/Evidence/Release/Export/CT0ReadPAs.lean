/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Bridge.Release.TwoRun.RetOffDefs

@[expose] public section
namespace CertiFFI.Programs.Signer.Function.Evidence.Release.Export.CT0LdpCard
open Sail ArmFull IsaWitness.ModelIface.Model IsaWitness.Std
set_option autoImplicit false

/-- Every PA a read of `y` translates to at `s` satisfies `P`. -/
def ReadPAsAt (s : State) (y : BitVec 64) (P : Nat → Prop) : Prop :=
  ∀ c, Translate.cfgAt s y = some c → ∀ pa u, Translate.okResult (Translate.translate c
    (Translate.memOf s) { fetch := false, read := true, write := false, aligned := true } y) =
      some (pa, u) → P pa

end CertiFFI.Programs.Signer.Function.Evidence.Release.Export.CT0LdpCard
