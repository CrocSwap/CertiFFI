/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Replayed.Present.Direct
public import CertiFFI.Card.Replayed.Present.C02
/-! `ReadsPresent` for positions 9000 to 12000 of the call order of `__TopLevel`. -/

set_option Elab.async false
set_option maxRecDepth 100000

#present_direct_range ArmFull.Functions.__TopLevel 9000 12000
