/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.DecRef.Code
/-!
# `DecRef.Static8`: `WordStatic` of the Local trace words at steps 40-44 (D2309 C3)

Closed `decide +kernel` checks (`Push.wordStatic_of_ok`), split across modules for the per-run
budget.
-/
@[expose] public section
namespace CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.DecRef
open CertiFFI.Card.Rules.Release.Export
open IsaWitness.Release.Export
set_option maxRecDepth 100000

theorem static_40 : LineCert.WordStatic (word (idx 40)) :=
  Push.wordStatic_of_ok (by decide +kernel) (by decide +kernel)

theorem static_41 : LineCert.WordStatic (word (idx 41)) :=
  Push.wordStatic_of_ok (by decide +kernel) (by decide +kernel)

theorem static_42 : LineCert.WordStatic (word (idx 42)) :=
  Push.wordStatic_of_ok (by decide +kernel) (by decide +kernel)

theorem static_43 : LineCert.WordStatic (word (idx 43)) :=
  Push.wordStatic_of_ok (by decide +kernel) (by decide +kernel)

theorem static_44 : LineCert.WordStatic (word (idx 44)) :=
  Push.wordStatic_of_ok (by decide +kernel) (by decide +kernel)

end CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.DecRef
