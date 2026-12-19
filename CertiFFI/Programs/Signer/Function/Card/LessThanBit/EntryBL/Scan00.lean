/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Card.LessThanBit.EntryBL.Census

/-! Separate kernel reductions keep the peak memory of one check bounded. -/
public section
namespace CertiFFI.Programs.Signer.Function.Card.LessThanBit.EntryBL
set_option maxRecDepth 4096
set_option maxHeartbeats 4000000

theorem scan0 : band 0 = proposed 0 := by decide +kernel
theorem scan1 : band 1 = proposed 1 := by decide +kernel

end CertiFFI.Programs.Signer.Function.Card.LessThanBit.EntryBL
