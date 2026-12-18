/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Step.Export.InstructionData.DataVA
public import IsaWitness.Cycle.Interface.SveV1.MExit
public import IsaWitness.ModelIface.Step.Interface.SveV1.V.Trap
public import IsaWitness.ModelIface.Step.Export.InstructionData.TracePrefix

@[expose] public noncomputable section
open IsaWitness.Std
open IsaWitness.Std.SveV1
open Sail Sail.ConcurrencyInterfaceV1 ArmFull
open IsaWitness.Std

namespace CertiFFI.Card.Rules.Std.SveV1
open Leak

set_option autoImplicit false

def LoadExit (s : State) (p : BytePlan) (d : Fin 32) (acc : AccessDescriptor)
    (res : EStateM.Result (Sail.Error exception) State Unit) : Prop :=
  (∃ t, res = .ok () t ∧ EventsPrefix s t ∧
    dataVATraceV3 (eventDelta s t) = p.rows false p.lanes ∧
    t.regs.PSTATE = s.regs.PSTATE ∧
    Register.SPESampleInFlight.get t.regs = Register.SPESampleInFlight.get s.regs ∧
    ∀ i < p.vlBits / 8, i ∉ p.lanes → (t.regs._Z[d]).extractLsb' (8 * i) 8 = 0#8) ∨
  ∃ i t, res = .error (.User (.Error_ExceptionTaken ())) t ∧
    SveAbortTrace (p.va i) acc s.regs t ∧ Register.SPESampleInFlight.get t.regs = false ∧
    TransferFault dataVATraceV3 s t p false

end CertiFFI.Card.Rules.Std.SveV1
