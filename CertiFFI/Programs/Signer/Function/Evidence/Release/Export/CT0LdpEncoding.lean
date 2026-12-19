/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Bridge.Release.TwoRun.RetOffDefs

@[expose] public section
namespace CertiFFI.Programs.Signer.Function.Evidence.Release.Export.CT0LdpCard
open Sail ArmFull IsaWitness.ModelIface.Model IsaWitness.Std
open IsaWitness.Forms
set_option autoImplicit false

/-- `w` encodes the signed-offset 64-bit `LDP` with fields `x`, with the rule's static field
facts. -/
def LdpEnc (w : BitVec 32) (x : Impl.Forms.LoadStore.LdpOffset.Fields) : Prop :=
  w = Impl.Forms.LoadStore.LdpOffset.data.encode x ∧
  Impl.Forms.LoadStore.LdpOffset.tc x = true ∧ x.sf = 1#1 ∧
  Impl.Forms.LoadStore.LdpOffset.ovLDP x = false ∧ x.Rn.toNat ≠ 31 ∧ x.Rt ≠ x.Rn ∧
  x.Rt2 ≠ x.Rn

noncomputable instance (w : BitVec 32) (x : Impl.Forms.LoadStore.LdpOffset.Fields) :
    Decidable (LdpEnc w x) :=
  inferInstanceAs (Decidable (_ ∧ _))

end CertiFFI.Programs.Signer.Function.Evidence.Release.Export.CT0LdpCard
