/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Tests.State.W11L.RamDefs

@[expose] public noncomputable section
namespace CertiFFI.Card.Tests.State.W11L
set_option autoImplicit false

def tbM (l : Nat) : Nat := l * 4096

/-- The valid slot of each table: index 0 at levels 0-2, `leafSlot` at level 3. -/
def entL (l : Nat) : Nat := if l = 3 then leafSlot else tbM l

end CertiFFI.Card.Tests.State.W11L
