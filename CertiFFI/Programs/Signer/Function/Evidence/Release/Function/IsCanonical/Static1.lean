/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Evidence.Release.Function.IsCanonical.Code
public import CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.Push.Code
/-!
# `Release.Function.IsCanonical.Static1`: `WordStatic` of words 5 to 9 (D2496 Ph1)

Closed `decide +kernel` checks, split across modules for the per-run budget.
-/
@[expose] public section
namespace CertiFFI.Programs.Signer.Function.Evidence.Release.Function.IsCanonical
open IsaWitness.Release IsaWitness.Release.Export
open CertiFFI.Card.Rules.Release.Export
open IsaWitness.Release.Export CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary

theorem static_5 : LineCert.WordStatic (word 5) :=
  Push.wordStatic_of_ok (by decide +kernel) (by decide +kernel)

theorem static_6 : LineCert.WordStatic (word 6) :=
  Push.wordStatic_of_ok (by decide +kernel) (by decide +kernel)

theorem static_7 : LineCert.WordStatic (word 7) :=
  Push.wordStatic_of_ok (by decide +kernel) (by decide +kernel)

theorem static_8 : LineCert.WordStatic (word 8) :=
  Push.wordStatic_of_ok (by decide +kernel) (by decide +kernel)

theorem static_9 : LineCert.WordStatic (word 9) :=
  Push.wordStatic_of_ok (by decide +kernel) (by decide +kernel)

end CertiFFI.Programs.Signer.Function.Evidence.Release.Function.IsCanonical
