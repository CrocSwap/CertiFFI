/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Evidence.Release.Function.IsCanonical.Code
public import CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.Push.Code
/-!
# `Release.Function.IsCanonical.Static5`: `WordStatic` of words 26 to 35 (D2496 Ph1 I3b)

Closed `decide +kernel` checks, split across modules for the per-run budget.
-/
@[expose] public section
namespace CertiFFI.Programs.Signer.Function.Evidence.Release.Function.IsCanonical
open IsaWitness.Release IsaWitness.Release.Export
open CertiFFI.Card.Rules.Release.Export
open IsaWitness.Release.Export CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary

theorem static_26 : LineCert.WordStatic (word 26) :=
  Push.wordStatic_of_ok (by decide +kernel) (by decide +kernel)

theorem static_27 : LineCert.WordStatic (word 27) :=
  Push.wordStatic_of_ok (by decide +kernel) (by decide +kernel)

theorem static_28 : LineCert.WordStatic (word 28) :=
  Push.wordStatic_of_ok (by decide +kernel) (by decide +kernel)

theorem static_29 : LineCert.WordStatic (word 29) :=
  Push.wordStatic_of_ok (by decide +kernel) (by decide +kernel)

theorem static_30 : LineCert.WordStatic (word 30) :=
  Push.wordStatic_of_ok (by decide +kernel) (by decide +kernel)

theorem static_31 : LineCert.WordStatic (word 31) :=
  Push.wordStatic_of_ok (by decide +kernel) (by decide +kernel)

theorem static_32 : LineCert.WordStatic (word 32) :=
  Push.wordStatic_of_ok (by decide +kernel) (by decide +kernel)

theorem static_33 : LineCert.WordStatic (word 33) :=
  Push.wordStatic_of_ok (by decide +kernel) (by decide +kernel)

theorem static_34 : LineCert.WordStatic (word 34) :=
  Push.wordStatic_of_ok (by decide +kernel) (by decide +kernel)

theorem static_35 : LineCert.WordStatic (word 35) :=
  Push.wordStatic_of_ok (by decide +kernel) (by decide +kernel)

end CertiFFI.Programs.Signer.Function.Evidence.Release.Function.IsCanonical
