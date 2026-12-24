/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Interrupt.BtypeFree
public import CertiFFI.Card.Interrupt.Template
public import CertiFFI.Card.Interrupt.Entry.ReadInventory

/-! Capture the controls and guarded-page view on the same state as
each entry witness. The separate MRS proof does not use FormData. -/
public section
namespace CertiFFI.Card.Interrupt.Entry
open CertiFFI.Card.Interrupt
set_option autoImplicit false
set_option maxRecDepth 40000

theorem decoderCovered : Covered (openReads decoderReads) := by
  unfold Covered
  decide +kernel

end CertiFFI.Card.Interrupt.Entry
end
