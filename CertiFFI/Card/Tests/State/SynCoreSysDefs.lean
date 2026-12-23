/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Tests.State.SynCoreDefs
public import CertiFFI.Card.Tests.State.W11.RamDefs
public import IsaWitness.ModelIface.Core.Interface.Vocab

@[expose] public noncomputable section

open CertiFFI.Card.Tests.State.W11
set_option autoImplicit false
namespace CertiFFI.Card.Rules.Release.Export.SynCore
open CertiFFI.Card.Tests.State
variable [d : Input]
open IsaWitness.Std

open Sail ArmFull

def base : State := @stS ⟨fun _ => 0, CertiFFI.Card.Tests.State.W11.st.regs.gpr, CertiFFI.Card.Tests.State.W11.st.regs.SP_EL0, false, 0#2⟩

section Regs
end Regs
section ClosedForms
end ClosedForms
end CertiFFI.Card.Rules.Release.Export.SynCore
