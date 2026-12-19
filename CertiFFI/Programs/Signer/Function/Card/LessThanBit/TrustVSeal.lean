/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.OS.Standard.V1AbiDefs

@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Function.Card.LessThanBit
open IsaWitness.Std IsaWitness.ModelIface.Model IsaWitness.Std.Cycle IsaWitness.Std.UserView IsaWitness.Std.UserView.Abi OSWitness.Machine OSWitness.Contract
set_option autoImplicit false

/-- The signer has sealed (Doug A1, a frame-record marker): the frame-pointer chain from `x29`
reaches a frame record whose saved LR is `lb + sealOff`. For the signer, `sealOff = Facts.sealOff`,
the return address of the post-seal `bl` to sign at `Facts.cardCallOff`: never materialised, stored or
branched to except by that `bl`, after `seccomp` returned (runtime-arch, seal-marker-2026-12-16).
A user-side fact, so it is the run's (by `hys`). It is a frame RECORD on the chain, not just "some
stack word": random pre-seal stack bytes could equal the value. -/
def Sealed (lb : BitVec 64) (sealOff : Nat) (u : UserSide) : Prop :=
  ∃ fps : List (BitVec 64), fps.head? = some ((CertiFFI.Card.OS.Standard.abiView u).gpr 29) ∧
    (∀ i fp fp', fps[i]? = some fp → fps[i + 1]? = some fp' → read64 (CertiFFI.Card.OS.Standard.abiView u) fp = some fp') ∧
    ∃ fp, fps.getLast? = some fp ∧ read64 (CertiFFI.Card.OS.Standard.abiView u) (addr fp 8) = some (addr lb sealOff)

end CertiFFI.Programs.Signer.Function.Card.LessThanBit
