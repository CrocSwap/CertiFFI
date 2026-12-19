/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.DecRef.Code
/-!
# `DecRef.Static7`: `WordStatic` of the Local trace words at steps 35-39 (D2309 C3)

Closed `decide +kernel` checks (`Push.wordStatic_of_ok`), split across modules for the per-run
budget.
-/
@[expose] public section
namespace CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.DecRef
open CertiFFI.Card.Rules.Release.Export
open IsaWitness.Release.Export
set_option maxRecDepth 100000

theorem static_35 : LineCert.WordStatic (word (idx 35)) :=
  Push.wordStatic_of_ok (by decide +kernel) (by decide +kernel)

theorem static_36 : LineCert.WordStatic (word (idx 36)) :=
  Push.wordStatic_of_ok (by decide +kernel) (by decide +kernel)

theorem static_37 : LineCert.WordStatic (word (idx 37)) :=
  Push.wordStatic_of_ok (by decide +kernel) (by decide +kernel)

theorem static_38 : LineCert.WordStatic (word (idx 38)) :=
  Push.wordStatic_of_ok (by decide +kernel) (by decide +kernel)

theorem static_39 : LineCert.WordStatic (word (idx 39)) :=
  Push.wordStatic_of_ok (by decide +kernel) (by decide +kernel)

end CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.DecRef
