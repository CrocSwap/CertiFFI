/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.Push.Code
/-!
# `Push.Static0`: `WordStatic` of push words 0, 1, 2, 3, 4 (D2309 C1)

Closed `decide +kernel` checks, split across modules for the per-run budget.
-/
@[expose] public section
namespace CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.Push
open CertiFFI.Card.Rules.Release.Export
open IsaWitness.Release.Export
set_option maxRecDepth 100000

theorem static_0 : LineCert.WordStatic (word 0) :=
  wordStatic_of_ok (by decide +kernel) (by decide +kernel)

theorem static_1 : LineCert.WordStatic (word 1) :=
  wordStatic_of_ok (by decide +kernel) (by decide +kernel)

theorem static_2 : LineCert.WordStatic (word 2) :=
  wordStatic_of_ok (by decide +kernel) (by decide +kernel)

theorem static_3 : LineCert.WordStatic (word 3) :=
  wordStatic_of_ok (by decide +kernel) (by decide +kernel)

theorem static_4 : LineCert.WordStatic (word 4) :=
  wordStatic_of_ok (by decide +kernel) (by decide +kernel)

end CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.Push
