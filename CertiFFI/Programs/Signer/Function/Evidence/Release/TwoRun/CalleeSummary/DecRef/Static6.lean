/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.DecRef.Code
/-!
# `DecRef.Static6`: `WordStatic` of the Local trace words at steps 30-34 (D2309 C3)

Closed `decide +kernel` checks (`Push.wordStatic_of_ok`), split across modules for the per-run
budget.
-/
@[expose] public section
namespace CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.DecRef
open CertiFFI.Card.Rules.Release.Export
open IsaWitness.Release.Export
set_option maxRecDepth 100000

theorem static_30 : LineCert.WordStatic (word (idx 30)) :=
  Push.wordStatic_of_ok (by decide +kernel) (by decide +kernel)

theorem static_31 : LineCert.WordStatic (word (idx 31)) :=
  Push.wordStatic_of_ok (by decide +kernel) (by decide +kernel)

theorem static_32 : LineCert.WordStatic (word (idx 32)) :=
  Push.wordStatic_of_ok (by decide +kernel) (by decide +kernel)

theorem static_33 : LineCert.WordStatic (word (idx 33)) :=
  Push.wordStatic_of_ok (by decide +kernel) (by decide +kernel)

theorem static_34 : LineCert.WordStatic (word (idx 34)) :=
  Push.wordStatic_of_ok (by decide +kernel) (by decide +kernel)

end CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.DecRef
