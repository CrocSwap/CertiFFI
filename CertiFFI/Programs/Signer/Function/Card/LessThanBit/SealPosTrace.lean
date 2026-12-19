/- SPDX-License-Identifier: Apache-2.0 -/
module
public import OSWitness.Deploy.MemLink.Interface

@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Function.Card.LessThanBit.SealPosWitness
open OSWitness.Deploy.MemLink OSWitness.Machine IsaWitness.Std IsaWitness.Std.MemModel.Bridge
set_option autoImplicit false

/-- An empty bridge trace (no events). -/
def emptyTrace : HwTrace :=
  { log := [], mem := ∅, obs := fun _ => 0, singleThreaded := True }

/-- A state whose PC is `pc`. -/
def stPC (pc : BitVec 64) : State :=
  { (default : State) with regs := { (default : State).regs with _PC := pc } }

/-- A cycle record starting at PC `pc`. -/
def obsAt (pc : BitVec 64) : CycleObs := ⟨emptyTrace, stPC pc, stPC pc⟩

/-- Two recorded cycles: cycle 0 at PC 0, cycle 1 at PC 4, nothing after. -/
def P2 : CycleProj :=
  { obs := fun _ n => if n = 0 then some (obsAt 0#64) else if n = 1 then some (obsAt 4#64) else none }

end CertiFFI.Programs.Signer.Function.Card.LessThanBit.SealPosWitness
