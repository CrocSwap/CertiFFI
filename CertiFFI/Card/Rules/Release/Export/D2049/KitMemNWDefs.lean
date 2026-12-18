/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Tests.State.W11.RamDefs
public import IsaWitness.ModelIface.Core.Interface.Vocab

@[expose] public noncomputable section
open CertiFFI.Card.Tests.State.W11
namespace CertiFFI.Card.Rules.Release.Export.D2049.KitMemNW
open Sail ArmFull
open IsaWitness.Std

open CertiFFI.Card.Tests.State.W11 (st)
set_option autoImplicit false

/-- W11's state with `TCR_EL2.TBI0` (bit 37) clear. -/
def stX : State :=
  { st with
    regs := { st.regs with
      bank_BitVec_64 := st.regs.bank_BitVec_64.set .TCR_EL2
        (st.regs.bank_BitVec_64 .TCR_EL2 &&& ~~~0x2000000000#64) } }

end CertiFFI.Card.Rules.Release.Export.D2049.KitMemNW
