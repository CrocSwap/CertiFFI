/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Card.LessThanBit.CT0WLdpTLabels
public import CertiFFI.Programs.Signer.Function.Evidence.Release.Export.CT0LdpInvariant

@[expose] public section
namespace CertiFFI.Programs.Signer.Function.Card.LessThanBit.CT0WLdpT
open IsaWitness.Std IsaWitness.ModelIface.Model IsaWitness.Std.TwoRun IsaWitness.Forms CertiFFI.Programs.Signer.Function.Card.LessThanBit.CT0WAluX CertiFFI.Programs.Signer.Function.Evidence.Release.Export.CT0LdpCard
set_option autoImplicit false

variable (base pa pb : BitVec 64) (sec : Nat → Prop) (r0 : Regs)
variable {base pa pb sec r0}
variable {real : Type} [SailReal real]

/-- The template at word `k` with every static premise discharged: what is left is the closure
facts of `ltbIX k` and its two `X` frames. -/
abbrev O9bLFrom (k : Nat) (x : Impl.Forms.LoadStore.LdpOffset.Fields) : Prop :=
  LdpCoreInv r0 (ltbIX base pa pb sec r0 k) →
  (∀ v s, ltbIX base pa pb sec r0 k s →
    ltbIX base pa pb sec r0 k { s with regs := Impl.Forms.AddSubShift.writeX64 x.Rt v s.regs }) →
  (∀ v s, ltbIX base pa pb sec r0 k s →
    ltbIX base pa pb sec r0 k { s with regs := Impl.Forms.AddSubShift.writeX64 x.Rt2 v s.regs }) →
  O9bWordL base pa pb sec r0 real k x

end CertiFFI.Programs.Signer.Function.Card.LessThanBit.CT0WLdpT
