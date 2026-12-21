/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Rules.Release.Export.LineCert.Next
public import CertiFFI.Card.Bridge.Release.Export.FormInventory

@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Function.Card.CTKernel
open CertiFFI.Card.Rules.Release.Export
set_option autoImplicit false

open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.Release
open CertiFFI.Card.Rules.Release.Export.CycleKeepsUserSplitPT
open CertiFFI.Card.Rules.Release.Export.CycleKeepsUserSplitPL
open CertiFFI.Card.Rules.Std.Cycle
open IsaWitness.Release.Export

local instance (w : BitVec 32) : Decidable (WordOK357S w) := by
  unfold WordOK357S regFields357S read357S write357S SysGen.NotImpDefEnc
    NotPmxevCntrEnc NotPmuTempxtEnc NotDbgTempxtEnc NotGicTempxtEnc
  infer_instance

def clsOk (w : BitVec 32) : Bool :=
  match classifyForm w with
  | some f => (FormInventory.fullInventory f).isSome &&
      (classifyFormAbove f.seeIndex w).all (fun g => (FormInventory.fullInventory g).isSome)
  | none => false

def staticCheck (w : BitVec 32) : Bool :=
  clsOk w && !EsbWord w && decide (WordOK357S w) && ls64Forms.all (fun g => !matchesForm g w)

theorem static_of_check {w : BitVec 32} (ok : staticCheck w = true) : LineCert.WordStatic w := by
  simp only [staticCheck,Bool.and_eq_true,Bool.not_eq_true',decide_eq_true_eq,List.all_eq_true] at ok
  obtain ⟨⟨⟨cls,esb⟩,scope⟩,noLs⟩ := ok
  unfold clsOk at cls
  split at cls
  · rename_i f hf
    simp only [Bool.and_eq_true] at cls
    refine ⟨⟨f,hf,cls.1⟩,scope.1.2.1,scope.1.1,esb,scope,?_,?_,?_⟩
    · intro f0 g h0 hg
      rw [hf] at h0
      cases h0
      simpa only [hg,Option.all_some] using cls.2
    · intro g h hm
      have hit := List.find?_some h
      rw [noLs g hm] at hit
      cases hit
    · intro see g h hm
      have hit := List.find?_some h
      rw [noLs g hm,Bool.and_false] at hit
      cases hit
  · cases cls

/-- Closed instruction check for generated symbols including system-register transfers. -/
def symbolStatic (words : Nat → BitVec 32) (count : Nat) : Bool :=
  (List.range count).all fun i => staticCheck (words i)

theorem static_of_symbolStatic {words : Nat → BitVec 32} {count : Nat}
    (ok : symbolStatic words count = true) (i : Nat) (hi : i < count) :
    LineCert.WordStatic (words i) := by
  exact static_of_check (List.all_eq_true.mp ok i (List.mem_range.mpr hi))

end CertiFFI.Programs.Signer.Function.Card.CTKernel
end
