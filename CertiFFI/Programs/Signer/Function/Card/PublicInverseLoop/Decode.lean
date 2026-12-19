/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Card.PublicInverseLoop.Image
public import CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.Push.Code
public import CertiFFI.Programs.Signer.Function.Card.LessThanBit.WordsInventory

@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Function.Card.PublicInverseLoop.Decode
open CertiFFI.Card.Rules.Release.Export
open Evidence.Release.TwoRun.CalleeSummary.Push
open IsaWitness.Std.Cycle
set_option autoImplicit false

/-- No subsequent match at the first decoder's SEE index. -/
def NoRetry (w : BitVec 32) : Prop :=
  ∀ f, classifyForm w = some f → classifyFormAbove f.seeIndex w = none

def check (w : BitVec 32) : Bool :=
  match classifyForm w with
  | some f => (IsaWitness.Release.Export.FormInventory.fullInventory f).isSome &&
      (classifyFormAbove f.seeIndex w).isNone && miscOk w
  | none => false

theorem sound {w : BitVec 32} (h : check w = true) : LineCert.WordStatic w ∧ NoRetry w := by
  unfold check at h
  split at h
  · rename_i f hf
    simp only [Bool.and_eq_true, Option.isNone_iff_eq_none] at h
    refine ⟨wordStatic_of_ok ?_ h.2, ?_⟩
    · simp [clsOk, hf, h.1.1, h.1.2]
    · intro g hg
      rw [hf] at hg
      cases hg
      exact h.1.2
  · cases h

/-- Split kernel reduction into four modules. The last interval can be shorter. -/
def width : Nat := (wordCount + 3) / 4

def block (n : Nat) : Bool :=
  (List.range (min width (wordCount - width * n))).all fun j => check (words (width * n + j))

theorem at_block {k n : Nat} (h : block n = true) (hk : k < wordCount)
    (lo : width * n ≤ k) (hi : k < width * n + width) : check (words k) = true := by
  have mem : k - width * n ∈ List.range (min width (wordCount - width * n)) :=
    List.mem_range.mpr (by omega)
  have ok := List.all_eq_true.mp h _ mem
  rwa [Nat.add_sub_of_le lo] at ok

end CertiFFI.Programs.Signer.Function.Card.PublicInverseLoop.Decode
