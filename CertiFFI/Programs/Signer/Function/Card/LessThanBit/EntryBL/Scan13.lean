/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Card.LessThanBit.EntryBL.Census

/-! Separate kernel reductions keep the peak memory of one check bounded. -/
public section
namespace CertiFFI.Programs.Signer.Function.Card.LessThanBit.EntryBL
set_option maxRecDepth 4096
set_option maxHeartbeats 4000000

theorem scan26 : band 26 = proposed 26 := by decide +kernel
theorem scan27 : band 27 = proposed 27 := by decide +kernel

end CertiFFI.Programs.Signer.Function.Card.LessThanBit.EntryBL
