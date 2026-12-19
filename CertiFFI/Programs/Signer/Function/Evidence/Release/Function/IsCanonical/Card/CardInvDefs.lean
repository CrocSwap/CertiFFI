/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Evidence.Release.Function.IsCanonical.Card.CardInvMap
public import CertiFFI.Programs.Signer.Function.Evidence.Release.Function.IsCanonical.Card.CardInvCode
public import CertiFFI.Programs.Signer.Function.Evidence.Release.Function.IsCanonical.Inventory
public import CertiFFI.Card.Boundary
public import CertiFFI.Card.Bridge.ModelIface.Arch.Export.QuietPoll
public import CertiFFI.Card.Rules.Release.Export.CodeFetchView
public import CertiFFI.Card.Rules.Release.Export.S3Rebuild

@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Function.Evidence.Release.Function.IsCanonical.Card
open IsaWitness.Std IsaWitness.ModelIface.Model IsaWitness.Std.Cycle IsaWitness.Std.UserView IsaWitness.Std.Cycle.Proof IsaWitness.Cycle.Proof.User CertiFFI.Card.Rules.Release.Export.SvebM1b IsaWitness.Release.Export CertiFFI.Card.Rules.Release.Export CertiFFI.Card.Rules.Release.Export.CalleeSummary CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary CertiFFI.Card.Rules.Release.Export.S3Rebuild
open IsaWitness.ModelIface.Arch.Export.QuietPoll (QuietPend)
open IsaWitness.Release.Export.CodeFetchView (codeWord)
set_option autoImplicit false

variable {real : Type} [SailReal real] [SailReal.Laws real]

/-- **The card's cycle-boundary invariant** at load base `lb`, with code images `imgs` (the card's
own text and its callees' at `lb`, D2497) and process map `R`. -/
def CardInv (R : MapRef) (lb : BitVec 64) (imgs : List (BitVec 64 × Nat × (Nat → BitVec 8)))
    (s : State) : Prop :=
  CertiFFI.Card.Boundary.valid (fun t : State => t.regs) id
    (fun t => ∃ (c : Translate.Cfg) (acc : AccessDescriptor) (sF : State)
        (e0 e1 e2 e3 : BitVec 8),
      Start real invF t c acc (codeWord e0 e1 e2 e3) sF ∧
      NextWordFacts invF (seeReset t) e0 e1 e2 e3)
    (fun r => Register.BTypeNext.get r = 0#2) (fun r => r.PSTATE.BTYPE = 0#2)
    QuietPend (CodeInv lb imgs) (MapInv R) s

end CertiFFI.Programs.Signer.Function.Evidence.Release.Function.IsCanonical.Card
