/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Evidence.Release.Function.IsCanonical.Code
public import CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.Push.Code
/-!
# `Release.Function.IsCanonical.Static3`: `WordStatic` of words 15 to 20 (D2496 Ph1)

Closed `decide +kernel` checks, split across modules for the per-run budget.
-/
@[expose] public section
namespace CertiFFI.Programs.Signer.Function.Evidence.Release.Function.IsCanonical
open IsaWitness.Release IsaWitness.Release.Export
open CertiFFI.Card.Rules.Release.Export
open IsaWitness.Release.Export CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary

theorem static_15 : LineCert.WordStatic (word 15) :=
  Push.wordStatic_of_ok (by decide +kernel) (by decide +kernel)

theorem static_16 : LineCert.WordStatic (word 16) :=
  Push.wordStatic_of_ok (by decide +kernel) (by decide +kernel)

theorem static_17 : LineCert.WordStatic (word 17) :=
  Push.wordStatic_of_ok (by decide +kernel) (by decide +kernel)

theorem static_18 : LineCert.WordStatic (word 18) :=
  Push.wordStatic_of_ok (by decide +kernel) (by decide +kernel)

theorem static_19 : LineCert.WordStatic (word 19) :=
  Push.wordStatic_of_ok (by decide +kernel) (by decide +kernel)

theorem static_20 : LineCert.WordStatic (word 20) :=
  Push.wordStatic_of_ok (by decide +kernel) (by decide +kernel)

end CertiFFI.Programs.Signer.Function.Evidence.Release.Function.IsCanonical
