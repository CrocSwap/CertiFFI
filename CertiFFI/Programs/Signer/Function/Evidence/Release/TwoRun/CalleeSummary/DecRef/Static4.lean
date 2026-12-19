/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.DecRef.Code
/-!
# `DecRef.Static4`: `WordStatic` of the Local trace words at steps 20-24 (D2309 C3)

Closed `decide +kernel` checks (`Push.wordStatic_of_ok`), split across modules for the per-run
budget.
-/
@[expose] public section
namespace CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.DecRef
open CertiFFI.Card.Rules.Release.Export
open IsaWitness.Release.Export
set_option maxRecDepth 100000

theorem static_20 : LineCert.WordStatic (word (idx 20)) :=
  Push.wordStatic_of_ok (by decide +kernel) (by decide +kernel)

theorem static_21 : LineCert.WordStatic (word (idx 21)) :=
  Push.wordStatic_of_ok (by decide +kernel) (by decide +kernel)

theorem static_22 : LineCert.WordStatic (word (idx 22)) :=
  Push.wordStatic_of_ok (by decide +kernel) (by decide +kernel)

theorem static_23 : LineCert.WordStatic (word (idx 23)) :=
  Push.wordStatic_of_ok (by decide +kernel) (by decide +kernel)

theorem static_24 : LineCert.WordStatic (word (idx 24)) :=
  Push.wordStatic_of_ok (by decide +kernel) (by decide +kernel)

end CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.DecRef
