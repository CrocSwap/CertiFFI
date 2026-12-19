/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Card.LessThanBit.EntryBL.Census

/-! Separate kernel reductions keep the peak memory of one check bounded. -/
public section
namespace CertiFFI.Programs.Signer.Function.Card.LessThanBit.EntryBL
set_option maxRecDepth 4096
set_option maxHeartbeats 4000000

theorem scan8 : band 8 = proposed 8 := by decide +kernel
theorem scan9 : band 9 = proposed 9 := by decide +kernel

end CertiFFI.Programs.Signer.Function.Card.LessThanBit.EntryBL
