/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Decode.Export.InstructionData.FormsStep.SveV1.P.AccessPath
public import IsaWitness.ModelIface.Step.Interface.SveV1.V.Byte

@[expose] public noncomputable section

open IsaWitness.Std
open IsaWitness.Std.SveV1
open Sail ArmFull
namespace CertiFFI.Card.Rules.Std.SveV1
open IsaWitness.Std.UserView

set_option autoImplicit false
open IsaWitness.Std.SimdLength
open IsaWitness.ModelIface.Decode.FormsStep.SveAccessCheck

variable {real : Type} [SailReal real] {x s z t : State} {w : BitVec 32}

def LoadGateBI (s z : State) : Prop :=
  let entry := {s with regs := Register.SEE.set DeltaKey.ld1bBi.desc.see s.regs}
  let b := featureAt entry.regs .FEAT_BTI
  (withVL fun _ => gate b (EodCases.eodW b (checkSVE .done))).run entry =
    .error (.User (.Error_ExceptionTaken ())) z ∧ SveGateReceipt entry.regs z

def LoadAbortBI (s z : State) (a : Ld1bBi.Fields) : Prop :=
  let entry := {s with regs := Register.SEE.set DeltaKey.ld1bBi.desc.see s.regs}
  ∃ u, GateFrame entry u ∧ CycleExecReady u ∧
    (Ld1bBi.finish a (lengthAt s.regs).toNat).run u =
      .error (.User (.Error_ExceptionTaken ())) z ∧
    Ld1bBi.AbortTrace a (lengthAt s.regs).toNat u z

end CertiFFI.Card.Rules.Std.SveV1
