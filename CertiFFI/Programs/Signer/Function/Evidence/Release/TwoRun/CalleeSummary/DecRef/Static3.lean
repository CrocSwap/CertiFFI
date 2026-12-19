/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.DecRef.Code
/-!
# `DecRef.Static3`: `WordStatic` of the Local trace words at steps 15-19 (D2309 C3)

Closed `decide +kernel` checks (`Push.wordStatic_of_ok`), split across modules for the per-run
budget.
-/
@[expose] public section
namespace CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.DecRef
open CertiFFI.Card.Rules.Release.Export
open IsaWitness.Release.Export
set_option maxRecDepth 100000

theorem static_15 : LineCert.WordStatic (word (idx 15)) :=
  Push.wordStatic_of_ok (by decide +kernel) (by decide +kernel)

theorem static_16 : LineCert.WordStatic (word (idx 16)) :=
  Push.wordStatic_of_ok (by decide +kernel) (by decide +kernel)

theorem static_17 : LineCert.WordStatic (word (idx 17)) :=
  Push.wordStatic_of_ok (by decide +kernel) (by decide +kernel)

theorem static_18 : LineCert.WordStatic (word (idx 18)) :=
  Push.wordStatic_of_ok (by decide +kernel) (by decide +kernel)

theorem static_19 : LineCert.WordStatic (word (idx 19)) :=
  Push.wordStatic_of_ok (by decide +kernel) (by decide +kernel)

end CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.DecRef
