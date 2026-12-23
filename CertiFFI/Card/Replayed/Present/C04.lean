/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Replayed.Present.Direct
public import CertiFFI.Card.Replayed.Present.C03
/-! `ReadsPresent` for positions 12000 to 15000 of the call order of `__TopLevel`. -/

set_option Elab.async false
set_option maxRecDepth 100000

#present_direct_range ArmFull.Functions.__TopLevel 12000 15000
