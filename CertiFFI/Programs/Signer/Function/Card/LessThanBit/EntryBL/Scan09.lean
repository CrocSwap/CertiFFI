/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Card.LessThanBit.EntryBL.Census

/-! Separate kernel reductions keep the peak memory of one check bounded. -/
public section
namespace CertiFFI.Programs.Signer.Function.Card.LessThanBit.EntryBL
set_option maxRecDepth 4096
set_option maxHeartbeats 4000000

theorem scan18 : band 18 = proposed 18 := by decide +kernel
theorem scan19 : band 19 = proposed 19 := by decide +kernel

end CertiFFI.Programs.Signer.Function.Card.LessThanBit.EntryBL
