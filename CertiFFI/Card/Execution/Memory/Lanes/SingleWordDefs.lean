/- SPDX-License-Identifier: Apache-2.0 -/
module

@[expose] public noncomputable section
namespace CertiFFI.Card.Execution.Memory.Lanes
set_option autoImplicit false

def singleLoad (w : BitVec 32) : Prop :=
  w &&& 0xbf400000#32 = 0x0d400000#32

end CertiFFI.Card.Execution.Memory.Lanes
