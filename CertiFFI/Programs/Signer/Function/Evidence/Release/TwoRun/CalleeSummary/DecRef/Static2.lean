/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.DecRef.Code
/-!
# `DecRef.Static2`: `WordStatic` of the Local trace words at steps 10-14 (D2309 C3)

Closed `decide +kernel` checks (`Push.wordStatic_of_ok`), split across modules for the per-run
budget.
-/
@[expose] public section
namespace CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.DecRef
open CertiFFI.Card.Rules.Release.Export
open IsaWitness.Release.Export
set_option maxRecDepth 100000

theorem static_10 : LineCert.WordStatic (word (idx 10)) :=
  Push.wordStatic_of_ok (by decide +kernel) (by decide +kernel)

theorem static_11 : LineCert.WordStatic (word (idx 11)) :=
  Push.wordStatic_of_ok (by decide +kernel) (by decide +kernel)

theorem static_12 : LineCert.WordStatic (word (idx 12)) :=
  Push.wordStatic_of_ok (by decide +kernel) (by decide +kernel)

theorem static_13 : LineCert.WordStatic (word (idx 13)) :=
  Push.wordStatic_of_ok (by decide +kernel) (by decide +kernel)

theorem static_14 : LineCert.WordStatic (word (idx 14)) :=
  Push.wordStatic_of_ok (by decide +kernel) (by decide +kernel)

end CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.DecRef
