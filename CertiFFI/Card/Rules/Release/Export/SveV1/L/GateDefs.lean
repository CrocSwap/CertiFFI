/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Arch.Interface.Defs.Exception.Internal.EntryIesb
public import IsaWitness.ModelIface.Decode.Export.InstructionData.FormsStep.SveV1.P.AccessPath

@[expose] public noncomputable section

open IsaWitness.Std
open IsaWitness.Std.SveV1
open Sail ArmFull ArmFull.Functions
namespace CertiFFI.Card.Rules.Std.SveV1

open Exception

set_option autoImplicit false

def ByteStopL (s : State) (result : EStateM.Result (Sail.Error exception) State Unit) : Prop :=
  (∃ t, GateFrame s t ∧ result = .error (.User (.Error_Undefined ())) t) ∨
  ∃ (before : State) (el : BitVec 2) (rec : ExceptionRecord),
    GateFrame s before ∧ Iesb.EntryCtx el before ∧ CatchQuiet before ∧
    result = AArch64_TakeException el rec before.regs._PC 0 before

end CertiFFI.Card.Rules.Std.SveV1
