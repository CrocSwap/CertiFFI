/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Card.LessThanBit.EntryBL.Data

/-! Separate kernel reductions keep the peak memory of one check bounded. -/
public section
namespace CertiFFI.Programs.Signer.Function.Card.LessThanBit.EntryBL
set_option maxRecDepth 4096
set_option maxHeartbeats 4000000

theorem data60 : dataBand 60 = true := by decide +kernel
theorem data61 : dataBand 61 = true := by decide +kernel
theorem data62 : dataBand 62 = true := by decide +kernel
theorem data63 : dataBand 63 = true := by decide +kernel

end CertiFFI.Programs.Signer.Function.Card.LessThanBit.EntryBL
