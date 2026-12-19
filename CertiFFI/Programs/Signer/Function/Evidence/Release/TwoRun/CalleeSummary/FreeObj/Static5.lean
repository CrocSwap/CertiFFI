/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.FreeObj.Code
public import CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.Push.Code
/-! `FreeObj.Static5`: `WordStatic` of the free path's words at steps 25-29
(D2507), closed `decide +kernel` checks as `DecRef.Static*`. -/
@[expose] public section
namespace CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.FreeObj
open CertiFFI.Card.Rules.Release.Export
open IsaWitness.Release.Export
set_option maxRecDepth 100000

theorem static_25 : LineCert.WordStatic (word (idx 25)) :=
  Push.wordStatic_of_ok (by decide +kernel) (by decide +kernel)

theorem static_26 : LineCert.WordStatic (word (idx 26)) :=
  Push.wordStatic_of_ok (by decide +kernel) (by decide +kernel)

theorem static_27 : LineCert.WordStatic (word (idx 27)) :=
  Push.wordStatic_of_ok (by decide +kernel) (by decide +kernel)

theorem static_28 : LineCert.WordStatic (word (idx 28)) :=
  Push.wordStatic_of_ok (by decide +kernel) (by decide +kernel)

theorem static_29 : LineCert.WordStatic (word (idx 29)) :=
  Push.wordStatic_of_ok (by decide +kernel) (by decide +kernel)

end CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.FreeObj
