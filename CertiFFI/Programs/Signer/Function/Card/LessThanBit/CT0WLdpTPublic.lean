/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Card.LessThanBit.CT0Public

@[expose] public section
namespace CertiFFI.Programs.Signer.Function.Card.LessThanBit.CT0WLdpT
open IsaWitness.Std
set_option autoImplicit false

/-- The next public set stays inside the current one minus the two written registers. -/
def HSub2 (k : Nat) (r1 r2 : BitVec 5) : Prop :=
  ∀ l ∈ ltbPub (k + 1), (l ∈ ltbPub k ∧
    (IsaWitness.Forms.Impl.LdstKit.xFp r1).all (fun w => !w.overlaps l) = true) ∧
    (IsaWitness.Forms.Impl.LdstKit.xFp r2).all (fun w => !w.overlaps l) = true

end CertiFFI.Programs.Signer.Function.Card.LessThanBit.CT0WLdpT
