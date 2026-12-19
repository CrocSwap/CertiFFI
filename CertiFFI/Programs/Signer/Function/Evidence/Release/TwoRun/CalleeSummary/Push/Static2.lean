/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.Push.Code
/-!
# `Push.Static2`: `WordStatic` of push words 15, 18, 19, 20, 21 (D2309 C1)

Closed `decide +kernel` checks, split across modules for the per-run budget.
-/
@[expose] public section
namespace CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.Push
open CertiFFI.Card.Rules.Release.Export
open IsaWitness.Release.Export
set_option maxRecDepth 100000

theorem static_15 : LineCert.WordStatic (word 15) :=
  wordStatic_of_ok (by decide +kernel) (by decide +kernel)

theorem static_18 : LineCert.WordStatic (word 18) :=
  wordStatic_of_ok (by decide +kernel) (by decide +kernel)

theorem static_19 : LineCert.WordStatic (word 19) :=
  wordStatic_of_ok (by decide +kernel) (by decide +kernel)

theorem static_20 : LineCert.WordStatic (word 20) :=
  wordStatic_of_ok (by decide +kernel) (by decide +kernel)

theorem static_21 : LineCert.WordStatic (word 21) :=
  wordStatic_of_ok (by decide +kernel) (by decide +kernel)

end CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.Push
