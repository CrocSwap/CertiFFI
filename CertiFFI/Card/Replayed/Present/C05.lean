/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Replayed.Present.Direct
public import CertiFFI.Card.Replayed.Present.C04
/-! `ReadsPresent` for positions 15000 to 17200 of the call order of `__TopLevel`. -/

set_option Elab.async false
set_option maxRecDepth 100000

#present_direct_range ArmFull.Functions.__TopLevel 15000 17200
