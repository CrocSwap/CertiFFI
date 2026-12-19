/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Evidence.Release.Function.IsCanonical.Mem3Fields
public import CertiFFI.Programs.Signer.Function.Evidence.Release.Function.IsCanonical.Mem2
/-!
# `Release.Function.IsCanonical.Mem3`: the fields of words 26-35 (D2496 Ph1 I3b)

Segment B, after the allocator returns: the limb and header stores into the new object (three
`stp`), the modulus pointer load (`adrp`, two `ldr`), the header copy (`ldrh`, `mov w8, #1`),
`mov x19, x0` and the `bl` to `lessThanBit`, each with its encoding by `decide`.
-/
@[expose] public section
set_option autoImplicit false
open IsaWitness.Forms.Impl

namespace CertiFFI.Programs.Signer.Function.Evidence.Release.Function.IsCanonical
open IsaWitness.Release IsaWitness.Release.Export
open CertiFFI.Card.Rules.Release.Export
open IsaWitness.Release.Export

theorem enc_26 : Forms.LoadStore.StpOffset.encode x26 = word 26 := by decide +kernel
theorem enc_27 : Forms.AddressRelative.Adrp.encode x27 = word 27 := by decide +kernel
theorem enc_28 : Forms.LoadStore.LdrhImmU.encode x28 = word 28 := by decide +kernel
theorem enc_29 : Forms.LoadStore.LdrImmU.encode x29 = word 29 := by decide +kernel
theorem enc_30 : Forms.MoveWide.Movz.data.encode x30 = word 30 := by decide +kernel
theorem enc_31 : Forms.LogicalShift.Orr.data.encode x31 = word 31 := by decide +kernel
theorem enc_32 : Forms.LoadStore.StpOffset.encode x32 = word 32 := by decide +kernel
theorem enc_33 : Forms.LoadStore.LdrImmU.encode x33 = word 33 := by decide +kernel
theorem enc_34 : Forms.LoadStore.StpOffset.encode x34 = word 34 := by decide +kernel
theorem enc_35 : Forms.Branch.BL.encode x35 = word 35 := by decide +kernel

end CertiFFI.Programs.Signer.Function.Evidence.Release.Function.IsCanonical
