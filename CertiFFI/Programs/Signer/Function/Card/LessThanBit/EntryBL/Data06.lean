/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Card.LessThanBit.EntryBL.Data

/-! Separate kernel reductions keep the peak memory of one check bounded. -/
public section
namespace CertiFFI.Programs.Signer.Function.Card.LessThanBit.EntryBL
set_option maxRecDepth 4096
set_option maxHeartbeats 4000000

theorem data24 : dataBand 24 = true := by decide +kernel
theorem data25 : dataBand 25 = true := by decide +kernel
theorem data26 : dataBand 26 = true := by decide +kernel
theorem data27 : dataBand 27 = true := by decide +kernel

end CertiFFI.Programs.Signer.Function.Card.LessThanBit.EntryBL
