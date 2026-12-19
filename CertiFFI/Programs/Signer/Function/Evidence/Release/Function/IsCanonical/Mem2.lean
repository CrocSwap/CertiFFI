/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Evidence.Release.Function.IsCanonical.Mem2Fields
public import CertiFFI.Programs.Signer.Function.Evidence.Release.Function.IsCanonical.Mem
/-!
# `Release.Function.IsCanonical.Mem2`: the fields of words 15-25 (D2496 Ph1 I2)

The frame (`stp` pre-index, `str`, two `stp`), `mov x29, sp`, `mov w0, #40`, the four packing
`orr`s (`lsl #32`) and the `bl` to the allocator, each with its encoding by `decide`.
-/
@[expose] public section
set_option autoImplicit false
open IsaWitness.Forms.Impl

namespace CertiFFI.Programs.Signer.Function.Evidence.Release.Function.IsCanonical
open IsaWitness.Release IsaWitness.Release.Export
open CertiFFI.Card.Rules.Release.Export
open IsaWitness.Release.Export

theorem enc_15 : Forms.LoadStore.StpPre.encode x15 = word 15 := by decide +kernel
theorem enc_16 : Forms.LoadStore.StrImmU.encode x16 = word 16 := by decide +kernel
theorem enc_17 : Forms.LoadStore.StpOffset.encode x17 = word 17 := by decide +kernel
theorem enc_18 : Forms.LoadStore.StpOffset.encode x18 = word 18 := by decide +kernel
theorem enc_19 : Forms.AddSubImm.Add.data.encode x19 = word 19 := by decide +kernel
theorem enc_20 : Forms.MoveWide.Movz.data.encode x20 = word 20 := by decide +kernel
theorem enc_21 : Forms.LogicalShift.Orr.data.encode x21 = word 21 := by decide +kernel
theorem enc_22 : Forms.LogicalShift.Orr.data.encode x22 = word 22 := by decide +kernel
theorem enc_23 : Forms.LogicalShift.Orr.data.encode x23 = word 23 := by decide +kernel
theorem enc_24 : Forms.LogicalShift.Orr.data.encode x24 = word 24 := by decide +kernel
theorem enc_25 : Forms.Branch.BL.encode x25 = word 25 := by decide +kernel

end CertiFFI.Programs.Signer.Function.Evidence.Release.Function.IsCanonical
