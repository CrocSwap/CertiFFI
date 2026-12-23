/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Replayed.Present.Direct
public import CertiFFI.Card.Replayed.Present.C01
/-! `ReadsPresent` for positions 6000 to 9000 of the call order of `__TopLevel`. -/

set_option Elab.async false
set_option maxRecDepth 100000

#present_direct_range ArmFull.Functions.__TopLevel 6000 9000
