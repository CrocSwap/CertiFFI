/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Evidence.Release.Function.IsCanonical.MemFields
public import CertiFFI.Programs.Signer.Function.Evidence.Release.Function.IsCanonical.Code
public import CertiFFI.Card.Rules.Release.Export.LineCert.Next
/-!
# `Release.Function.IsCanonical.Mem`: the early exit's decoded words (D2496 Ph1)

The fields of segment E's words: the four `ldp` (offset), the eight 64-bit `orr` (shifted register,
shift 0) and the 32-bit `mov w0, wzr`, the `tst`, the `b.eq` and the `ret`. Each encoding is the
word (closed `decide +kernel`).
-/
@[expose] public section
open IsaWitness.Forms.Impl
namespace CertiFFI.Programs.Signer.Function.Evidence.Release.Function.IsCanonical
open IsaWitness.Release IsaWitness.Release.Export CertiFFI.Card.Rules.Release.Export
open CertiFFI.Card.Rules.Release.Export
open IsaWitness.Release.Export

theorem enc_0 : Forms.LoadStore.LdpOffset.encode x0 = word 0 := by decide +kernel
theorem enc_1 : Forms.LoadStore.LdpOffset.encode x1 = word 1 := by decide +kernel
theorem enc_2 : Forms.LoadStore.LdpOffset.encode x2 = word 2 := by decide +kernel
theorem enc_6 : Forms.LoadStore.LdpOffset.encode x6 = word 6 := by decide +kernel

theorem enc_3 : Forms.LogicalShift.Orr.data.encode x3 = word 3 := by decide +kernel
theorem enc_4 : Forms.LogicalShift.Orr.data.encode x4 = word 4 := by decide +kernel
theorem enc_5 : Forms.LogicalShift.Orr.data.encode x5 = word 5 := by decide +kernel
theorem enc_7 : Forms.LogicalShift.Orr.data.encode x7 = word 7 := by decide +kernel
theorem enc_8 : Forms.LogicalShift.Orr.data.encode x8 = word 8 := by decide +kernel
theorem enc_9 : Forms.LogicalShift.Orr.data.encode x9 = word 9 := by decide +kernel
theorem enc_10 : Forms.LogicalShift.Orr.data.encode x10 = word 10 := by decide +kernel
theorem enc_13 : Forms.LogicalShift.Orr.data.encode x13 = word 13 := by decide +kernel

theorem enc_11 : Forms.LogicalImm.Ands.data.encode x11 = word 11 := by decide +kernel
theorem enc_12 : Forms.Branch.BCond.encode x12 = word 12 := by decide +kernel
theorem enc_14 : Forms.Branch.RET.encode x14 = word 14 := by decide +kernel

end CertiFFI.Programs.Signer.Function.Evidence.Release.Function.IsCanonical
