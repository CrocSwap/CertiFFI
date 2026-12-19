/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Tests.State.W11.RamDefs

@[expose] public noncomputable section
open Sail ArmFull IsaWitness.Std IsaWitness.Std.Translate
namespace CertiFFI.Card.Tests.State.W11
set_option autoImplicit false

def GoodCode (cc : Translate.Cfg) (aa : AccessDescriptor) : Prop :=
  ∀ alt ∈ (translate cc (memOf st) (accessOf aa true) st.regs._PC).alts,
    alt.update = none ∧ ∃ a g p, alt.outcome = .ok 0x20000 a g p

end CertiFFI.Card.Tests.State.W11
