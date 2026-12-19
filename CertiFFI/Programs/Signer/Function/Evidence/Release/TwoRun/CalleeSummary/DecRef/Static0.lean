/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.DecRef.Code
/-!
# `DecRef.Static0`: `WordStatic` of the Local trace words at steps 0-4 (D2309 C3)

Closed `decide +kernel` checks (`Push.wordStatic_of_ok`), split across modules for the per-run
budget.
-/
@[expose] public section
namespace CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.DecRef
open CertiFFI.Card.Rules.Release.Export
open IsaWitness.Release.Export
set_option maxRecDepth 100000

theorem static_0 : LineCert.WordStatic (word (idx 0)) :=
  Push.wordStatic_of_ok (by decide +kernel) (by decide +kernel)

theorem static_1 : LineCert.WordStatic (word (idx 1)) :=
  Push.wordStatic_of_ok (by decide +kernel) (by decide +kernel)

theorem static_2 : LineCert.WordStatic (word (idx 2)) :=
  Push.wordStatic_of_ok (by decide +kernel) (by decide +kernel)

theorem static_3 : LineCert.WordStatic (word (idx 3)) :=
  Push.wordStatic_of_ok (by decide +kernel) (by decide +kernel)

theorem static_4 : LineCert.WordStatic (word (idx 4)) :=
  Push.wordStatic_of_ok (by decide +kernel) (by decide +kernel)

end CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.DecRef
