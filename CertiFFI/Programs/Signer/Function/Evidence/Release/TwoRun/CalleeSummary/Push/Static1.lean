/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.Push.Code
/-!
# `Push.Static1`: `WordStatic` of push words 5, 6, 7, 13, 14 (D2309 C1)

Closed `decide +kernel` checks, split across modules for the per-run budget.
-/
@[expose] public section
namespace CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.Push
open CertiFFI.Card.Rules.Release.Export
open IsaWitness.Release.Export
set_option maxRecDepth 100000

theorem static_5 : LineCert.WordStatic (word 5) :=
  wordStatic_of_ok (by decide +kernel) (by decide +kernel)

theorem static_6 : LineCert.WordStatic (word 6) :=
  wordStatic_of_ok (by decide +kernel) (by decide +kernel)

theorem static_7 : LineCert.WordStatic (word 7) :=
  wordStatic_of_ok (by decide +kernel) (by decide +kernel)

theorem static_13 : LineCert.WordStatic (word 13) :=
  wordStatic_of_ok (by decide +kernel) (by decide +kernel)

theorem static_14 : LineCert.WordStatic (word 14) :=
  wordStatic_of_ok (by decide +kernel) (by decide +kernel)

end CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.Push
