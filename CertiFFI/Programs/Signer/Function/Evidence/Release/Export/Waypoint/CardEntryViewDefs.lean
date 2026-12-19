/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Evidence.Release.Export.Waypoint.CardEntryStart

@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Function.Evidence.Release.Export.Waypoint.CardEntry
set_option autoImplicit false
open CertiFFI.Card.Rules.Release.Export
open IsaWitness.Release IsaWitness.Release.Export
open CertiFFI.Programs.Signer.Function.Evidence.Release.Export.Waypoint
open IsaWitness.Std IsaWitness.Std.Translate CertiFFI.Card.Rules.Release.Export.Waypoint

def inRam (pa : Nat) : Bool := decide (pa < 0x6000 ∨ (0x20000 ≤ pa ∧ pa < 0x24000))

def rdChk (va : BitVec 64) (pa0 : Nat) : Option Cfg → Bool
  | some c => !va.getLsbD 55 &&
    match okResult (translate c b ⟨false, true, false, true⟩ va) with
    | some (pa, none) => !isMMIO pa && pa == pa0 && inRam pa
    | _ => false
  | none => false

def ftChk (va : BitVec 64) : Option Cfg → Bool
  | some c => !va.getLsbD 55 &&
    (okResult (translate c b ⟨true, false, false, true⟩ va)).isSome
  | none => false

end CertiFFI.Programs.Signer.Function.Evidence.Release.Export.Waypoint.CardEntry
