/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Step.CodeImageDefs

open IsaWitness.Release.Export.CodeFetchView (FetchBacked)
@[expose] public section
namespace CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Step
open IsaWitness.ModelIface.Model IsaWitness.Std IsaWitness.Std.Translate
set_option autoImplicit false

/-- Configuration, fetchability and fetch-walk backing carried from `u` to `v`. -/
def Keeps (u v : State) : Prop :=
  (∀ q, cfgAt v q = cfgAt u q) ∧ (∀ x, (el0FetchPA? u x).isSome → (el0FetchPA? v x).isSome) ∧
    ∀ x, FetchBacked u x → FetchBacked v x

/-- Four bytes as an image. -/
def img4 (e0 e1 e2 e3 : BitVec 8) : Nat → BitVec 8
  | 0 => e0
  | 1 => e1
  | 2 => e2
  | _ => e3

end CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Step
