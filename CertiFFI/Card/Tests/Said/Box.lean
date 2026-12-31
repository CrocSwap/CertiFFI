/- SPDX-License-Identifier: Apache-2.0 -/
import CertiFFI.Card.Tests.Said.Wrong
noncomputable section
namespace CertiFFI.Card.Tests.Said.Box
open CertiFFI.Card.Entry.CallSafety.Said CertiFFI.Card.Entry.CallSafety.Said.Listed CertiFFI.Card.Entry.CallSafety
open CertiFFI.Card.Entry.CallSafety.Platform.Linked
open CertiFFI.Card.Rules.Release.Export
open CertiFFI.Card.Walk.OpStep (ReadOK)
open Claim (arg memory)
open IsaWitness.Std (State)

-- A real instance of the box sentence. x0 is 32, [32] is 64, [40] is 2.
local instance page : SynCore.Input :=
  ⟨fun i => if i = 32 then 64 else if i = 40 then 2 else if i = 64 then 65 else 0,
    Vector.replicate 31 32,128,false,0⟩
def entry := state mp 72
theorem boxRange : mp.rangeOK 32 16 = true := by decide +kernel
theorem dataRange : mp.rangeOK 64 2 = true := by decide +kernel

theorem ptr : ReadOK entry (memory entry) 32 8 64 := by
  apply readElement mp 72 32 8 64 rfl (by decide +kernel)
  decide +kernel
theorem len : ReadOK entry (memory entry) 40 8 2 := by
  apply readElement mp 72 40 8 2 rfl (by decide +kernel)
  decide +kernel
theorem txt : ReadOK entry (memory entry) 64 2 65 := by
  apply readElement mp 72 64 2 65 rfl dataRange
  decide +kernel

def input : Input opt := ⟨(some (#v[64,2],()),()),(textData [65],()),(),(),(),(),()⟩

theorem found : opt.Finds 0 owner [] env entry input := by
  refine ⟨⟨?_,trivial⟩,⟨?_,trivial⟩,trivial,trivial,trivial,trivial⟩
  · change Claim.Memory.BlockGiven box env entry (#v[64,2],())
    have R := structRead mp 72 32 16 rfl boxRange
    refine ⟨show (32#64) ≠ 0 by decide,R.low,rfl,fun _ => ⟨R,?_,?_⟩,
      fun h => False.elim (h rfl)⟩
    · refine ⟨?_,trivial⟩
      intro i hi
      change i < 2 at hi
      have : i = 0 ∨ i = 1 := by omega
      rcases this with rfl | rfl
      · exact ptr.bytes
      · exact len.bytes
    · exact ⟨fun _ _ => Or.inl rfl,trivial⟩
  · change Claim.Memory.ArrayGiven arr env entry (textData [65])
    have baseEq : arr.place.address entry = 64 := by
      change (if (32#64) = 0 then (0#64) else Claim.Memory.number (memory entry) 32 8) = 64
      rw [ite_eq_right (by decide), Claim.Memory.number_of_view ptr.bytes]
    refine ⟨?_,?_,?_,fun _ => ?_,fun h => False.elim (h rfl)⟩
    · change (if (32#64) = 0 then 0 else (Claim.Memory.number (memory entry) 40 8).toNat) = 2
      rw [ite_eq_right (by decide),Claim.Memory.number_of_view len.bytes]
      rfl
    · rw [baseEq]; decide
    · rw [baseEq]; rfl
    · rw [baseEq]
      refine ⟨structRead mp 72 64 2 rfl dataRange,?_⟩
      intro i hi j hj
      change i < 2 at hi
      change j < 1 at hj
      have : j = 0 := by omega
      subst j
      have : i = 0 ∨ i = 1 := by omega
      rcases this with rfl | rfl
      · exact txt.bytes 0 (by decide)
      · exact txt.bytes 1 (by decide)

def call := snap env owner [] entry
theorem present : NothingMissing opt entry := by
  intro w hw _
  obtain rfl := List.mem_singleton.mp (show w ∈ [box] from hw)
  exact (by decide : (32#64) ≠ 0)

theorem right : opt.Finds 0 owner [] env entry input ∧
    pieces 0 owner opt = some zd ∧ textPiece ∈ zd ∧
    S1_as {guardFieldBase:=true} (only call) zd := by
  refine ⟨found,boxPieces,List.mem_cons_of_mem _ List.mem_cons_self,?_⟩
  intro c e
  change c = call at e
  subst c
  exact one (g:=true) found boxPieces present (Or.inl rfl)
end CertiFFI.Card.Tests.Said.Box
