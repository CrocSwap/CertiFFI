/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Runtime.EntryCard.ReadInventory
public import CertiFFI.Programs.Signer.Function.Card.LessThanBit.Defs
public import CertiFFI.Card.Rules.Release.Export.D2049.SvebKit24

open IsaWitness.Release.Export.CardNoRetry (NonRaiserWord)
@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Runtime.EntryCard
open CertiFFI.Programs.Signer.Function.Card.LessThanBit
open IsaWitness.Release.Export.CardNoRetry
set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 4000000

theorem nonRaiserComparator {i : Nat} (hi : i < 35) :
    NonRaiserWord (words i) = true := by
  have check : (List.range 35).all (fun i => NonRaiserWord (words i)) = true := by decide +kernel
  exact List.all_eq_true.mp check i (List.mem_range.mpr hi)

end CertiFFI.Programs.Signer.Runtime.EntryCard
end
