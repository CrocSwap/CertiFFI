/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Card.PublicInverseLoop.Decode0
public import CertiFFI.Programs.Signer.Function.Card.PublicInverseLoop.Decode1
public import CertiFFI.Programs.Signer.Function.Card.PublicInverseLoop.Decode2
public import CertiFFI.Programs.Signer.Function.Card.PublicInverseLoop.Decode3

public section
namespace CertiFFI.Programs.Signer.Function.Card.PublicInverseLoop
open CertiFFI.Card.Rules.Release.Export
open IsaWitness.Std.Cycle
open Decode
set_option autoImplicit false

theorem checked {k : Nat} (hk : k < wordCount) : check (words k) = true := by
  have bound : wordCount ≤ width * 4 := by unfold width; omega
  by_cases h : k < width
  · exact at_block checked0 hk (by omega) (by omega)
  by_cases i : k < width * 2
  · exact at_block checked1 hk (by omega) (by omega)
  by_cases j : k < width * 3
  · exact at_block checked2 hk (by omega) (by omega)
  exact at_block checked3 hk (by omega) (by omega)

theorem wordStatic {k : Nat} (hk : k < wordCount) : LineCert.WordStatic (words k) :=
  (sound (checked hk)).1

theorem noRetry {k : Nat} (hk : k < wordCount) : NoRetry (words k) :=
  (sound (checked hk)).2

theorem inInventory {k : Nat} (hk : k < wordCount) :
    ∃ f, classifyForm (words k) = some f ∧ (LessThanBit.Words.invNoLs64 f).isSome = true := by
  have h := wordStatic hk
  obtain ⟨f, hf, hi⟩ := h.1
  exact ⟨f, hf, by simpa [LessThanBit.Words.invNoLs64, h.2.2.2.2.2.2.1 f hf] using hi⟩

end CertiFFI.Programs.Signer.Function.Card.PublicInverseLoop
