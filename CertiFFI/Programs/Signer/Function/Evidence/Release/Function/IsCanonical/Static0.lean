/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Evidence.Release.Function.IsCanonical.Code
public import CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.Push.Code
/-!
# `Release.Function.IsCanonical.Static0`: `WordStatic` of words 0 to 4 (D2496 Ph1)

Closed `decide +kernel` checks, split across modules for the per-run budget.
-/
@[expose] public section
namespace CertiFFI.Programs.Signer.Function.Evidence.Release.Function.IsCanonical
open IsaWitness.Release IsaWitness.Release.Export
open CertiFFI.Card.Rules.Release.Export
open IsaWitness.Release.Export CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary

theorem static_0 : LineCert.WordStatic (word 0) :=
  Push.wordStatic_of_ok (by decide +kernel) (by decide +kernel)

theorem static_1 : LineCert.WordStatic (word 1) :=
  Push.wordStatic_of_ok (by decide +kernel) (by decide +kernel)

theorem static_2 : LineCert.WordStatic (word 2) :=
  Push.wordStatic_of_ok (by decide +kernel) (by decide +kernel)

theorem static_3 : LineCert.WordStatic (word 3) :=
  Push.wordStatic_of_ok (by decide +kernel) (by decide +kernel)

theorem static_4 : LineCert.WordStatic (word 4) :=
  Push.wordStatic_of_ok (by decide +kernel) (by decide +kernel)

end CertiFFI.Programs.Signer.Function.Evidence.Release.Function.IsCanonical
