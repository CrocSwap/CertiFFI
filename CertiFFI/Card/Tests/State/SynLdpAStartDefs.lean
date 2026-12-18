/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Tests.State.SynLdpADefs
public import IsaWitness.Arch.Interface.Translate.Spec

@[expose] public noncomputable section

set_option autoImplicit false
namespace CertiFFI.Card.Rules.Release.Export.SynLdpA
open IsaWitness.Std IsaWitness.Std.Translate

open Sail ArmFull
open IsaWitness.Std IsaWitness.Std.Translate

open Sail ArmFull

end CertiFFI.Card.Rules.Release.Export.SynLdpA
namespace CertiFFI.Card.Rules.Release.Export.SynLdpA
open IsaWitness.Std IsaWitness.Std.Translate

open Sail ArmFull
section B

/-- The leaf check: the EL0 read leaf of VA `i` (if any) is not Device memory. -/
def leafChk (i : Nat) : Option Cfg → Bool
  | some c => match (translate c byteC ⟨false, true, false, true⟩ (BitVec.ofNat 64 i)).leaf with
    | some (_, _, d, _) => !(c.attrs ⟨false, true, false, true⟩ d.toNat).device
    | none => true
  | none => true

end B
section ClosedForms
end ClosedForms
end CertiFFI.Card.Rules.Release.Export.SynLdpA
