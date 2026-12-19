/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Evidence.Release.Function.IsCanonical.Card.CardInvDefs
public import CertiFFI.Card.Rules.Release.Export.UserCallView
public import CertiFFI.Card.Rules.Cycle.Interface.CallContractV2

@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Function.Evidence.Release.Function.IsCanonical.Card
open IsaWitness.Std IsaWitness.ModelIface.Model IsaWitness.Std.Cycle CertiFFI.Card.Rules.Std.Cycle.Call
open CertiFFI.Card.Rules.Release.Export.UserCallView (userCallView)
set_option autoImplicit false

variable {real : Type} [SailReal real] [SailReal.Laws real]

/-- The composition's states: the card's cycle boundaries. -/
abbrev CardSt (R : MapRef) (lb : BitVec 64) (imgs : List (BitVec 64 × Nat × (Nat → BitVec 8))) :
    Type :=
  CertiFFI.Card.Boundary.St (CardInv (real := real) R lb imgs)

/-- The composition's step: one user cycle. -/
def cardStep {R : MapRef} {lb : BitVec 64} {imgs : List (BitVec 64 × Nat × (Nat → BitVec 8))}
    (a b : CardSt (real := real) R lb imgs) : Prop :=
  CertiFFI.Card.Boundary.step (UserCycle real invF) a b

/-- The composition's view. -/
def cardProj {R : MapRef} {lb : BitVec 64} {imgs : List (BitVec 64 × Nat × (Nat → BitVec 8))}
    (a : CardSt (real := real) R lb imgs) : CallViewW :=
  CertiFFI.Card.Boundary.project userCallView a

end CertiFFI.Programs.Signer.Function.Evidence.Release.Function.IsCanonical.Card
