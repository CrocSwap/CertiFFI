/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Runtime.EntryCard.ReadInventory
public import CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.Alloc.Code
public import CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.FreeObj.Words
public import CertiFFI.Programs.Signer.Function.Card.LessThanBit.Defs


@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Runtime.EntryCard
open CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary
open CertiFFI.Programs.Signer.Function.Card.LessThanBit
open CertiFFI.Programs.Signer.Function.Evidence.Release.Function.IsCanonical
open CertiFFI.Card.Rules.Release.Export.CardNoRetry
set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 4000000

theorem nonRaiserCaller {i : Nat} (hi : i ∈ callerIndices) :
    NonRaiserWord (word i) = true := by
  have check : callerIndices.all (fun i => NonRaiserWord (word i)) = true := by decide +kernel
  exact List.all_eq_true.mp check i hi

theorem nonRaiserComparator {i : Nat} (hi : i < 35) :
    NonRaiserWord (words i) = true := by
  have check : (List.range 35).all (fun i => NonRaiserWord (words i)) = true := by decide +kernel
  exact List.all_eq_true.mp check i (List.mem_range.mpr hi)

theorem nonRaiserAlloc {i : Nat} (hi : i < 27) :
    NonRaiserWord (Alloc.warmWord i) = true := by
  have check : (List.range 27).all (fun i => NonRaiserWord (Alloc.warmWord i)) = true := by decide +kernel
  exact List.all_eq_true.mp check i (List.mem_range.mpr hi)

theorem nonRaiserFree {i : Nat} (hi : i < 30) :
    NonRaiserWord (FreeObj.words i) = true := by
  have check : (List.range 30).all (fun i => NonRaiserWord (FreeObj.words i)) = true := by decide +kernel
  exact List.all_eq_true.mp check i (List.mem_range.mpr hi)

end CertiFFI.Programs.Signer.Runtime.EntryCard
end
