/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Card.LessThanBit.EntryBL.Census

/-! Separate kernel reductions keep the peak memory of one check bounded. -/
public section
namespace CertiFFI.Programs.Signer.Function.Card.LessThanBit.EntryBL
set_option maxRecDepth 4096
set_option maxHeartbeats 4000000

theorem scan22 : band 22 = proposed 22 := by decide +kernel
theorem scan23 : band 23 = proposed 23 := by decide +kernel

end CertiFFI.Programs.Signer.Function.Card.LessThanBit.EntryBL
