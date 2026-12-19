/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Card.LessThanBit.EntryBL.Data

/-! Separate kernel reductions keep the peak memory of one check bounded. -/
public section
namespace CertiFFI.Programs.Signer.Function.Card.LessThanBit.EntryBL
set_option maxRecDepth 4096
set_option maxHeartbeats 4000000

theorem data48 : dataBand 48 = true := by decide +kernel
theorem data49 : dataBand 49 = true := by decide +kernel
theorem data50 : dataBand 50 = true := by decide +kernel
theorem data51 : dataBand 51 = true := by decide +kernel

end CertiFFI.Programs.Signer.Function.Card.LessThanBit.EntryBL
