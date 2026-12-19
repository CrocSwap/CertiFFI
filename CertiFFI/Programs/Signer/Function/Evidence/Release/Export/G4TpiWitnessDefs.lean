/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbCt0Witness
public import CertiFFI.Card.Rules.Release.Export.SveV1Closed
public import CertiFFI.Card.Bridge.ModelIface.Arch.Export.QuietPoll
public import CertiFFI.Card.Bridge.ModelIface.Step.Export.TpiChoiceOff

@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Function.Evidence.Release.Export.G4TpiWitness
set_option autoImplicit false
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView
open IsaWitness.Std.UserView.PollPub
open CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbCt0Witness (stK regsK regs_stK)
open CertiFFI.Card.Rules.Release.Export
open IsaWitness.Release IsaWitness.Release.Export

/-- `regsK` with the IRQ mask bit flipped. -/
def regsI : Regs := (Loc.pstate .I).copy
  { regsK with PSTATE := { regsK.PSTATE with I := ~~~regsK.PSTATE.I } } regsK

/-- `stK true` with `PSTATE.I` flipped. -/
def stI : State := { stK true with regs := regsI }

/-- The agreement set: `pollPubReads` with `PSTATE.EL` and `PSTATE.nRW`. -/
def tpiV : List Loc := pollPubReads ++ [Loc.pstate .EL, Loc.pstate .nRW]

/-- Every source requested. -/
def reqAll : InterruptReq := ⟨true, true, true, true, true, true, false⟩

end CertiFFI.Programs.Signer.Function.Evidence.Release.Export.G4TpiWitness
