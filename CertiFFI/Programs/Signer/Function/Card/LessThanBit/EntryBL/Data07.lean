/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Card.LessThanBit.EntryBL.Data

/-! Separate kernel reductions keep the peak memory of one check bounded. -/
public section
namespace CertiFFI.Programs.Signer.Function.Card.LessThanBit.EntryBL
set_option maxRecDepth 4096
set_option maxHeartbeats 4000000

theorem data28 : dataBand 28 = true := by decide +kernel
theorem data29 : dataBand 29 = true := by decide +kernel
theorem data30 : dataBand 30 = true := by decide +kernel
theorem data31 : dataBand 31 = true := by decide +kernel

end CertiFFI.Programs.Signer.Function.Card.LessThanBit.EntryBL
