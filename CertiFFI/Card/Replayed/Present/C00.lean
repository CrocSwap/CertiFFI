/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Replayed.Present.Direct
/-! `ReadsPresent` for positions 0 to 3000 of the call order of `__TopLevel`. -/

set_option Elab.async false
set_option maxRecDepth 100000

#present_direct_range ArmFull.Functions.__TopLevel 0 3000
