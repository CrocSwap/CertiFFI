/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Card.LessThanBit.EntryBL.Data

/-! Separate kernel reductions keep the peak memory of one check bounded. -/
public section
namespace CertiFFI.Programs.Signer.Function.Card.LessThanBit.EntryBL
set_option maxRecDepth 4096
set_option maxHeartbeats 4000000

theorem data52 : dataBand 52 = true := by decide +kernel
theorem data53 : dataBand 53 = true := by decide +kernel
theorem data54 : dataBand 54 = true := by decide +kernel
theorem data55 : dataBand 55 = true := by decide +kernel

end CertiFFI.Programs.Signer.Function.Card.LessThanBit.EntryBL
