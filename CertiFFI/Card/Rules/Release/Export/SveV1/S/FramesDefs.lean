/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Arch.Interface.Exception.Entry

@[expose] public noncomputable section

open IsaWitness.Std

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std

namespace CertiFFI.Card.Rules.Std.SveV1

set_option autoImplicit false

def StoreFrame (r : Regs) (z : State) : Prop :=
  z.regs.PSTATE.EL ≠ EL0 ∧ z.regs.gpr = r.gpr ∧ z.regs.SP_EL0 = r.SP_EL0 ∧
  z.regs.bank_BitVec_64 (Exception.elrOf z.regs.PSTATE.EL) = r._PC ∧
  z.regs.PSTATE.N = r.PSTATE.N ∧ z.regs.PSTATE.Z = r.PSTATE.Z ∧
  z.regs.PSTATE.C = r.PSTATE.C ∧ z.regs.PSTATE.V = r.PSTATE.V

def StoreFrames (s : State) (res : EStateM.Result (Sail.Error exception) State Unit) : Prop :=
  (∃ t, res = .ok () t ∧ t.regs = s.regs) ∨
    ∃ z, res = .error (.User (.Error_ExceptionTaken ())) z ∧ StoreFrame s.regs z

end CertiFFI.Card.Rules.Std.SveV1
