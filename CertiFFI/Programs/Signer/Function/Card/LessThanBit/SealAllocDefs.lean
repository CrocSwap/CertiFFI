/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Card.LessThanBit.SealAllocLayout
public import CertiFFI.Card.OS.Standard.V1AbiDefs

@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Function.Card.LessThanBit
open OSWitness.Contract IsaWitness.Std.UserView.Abi
set_option autoImplicit false

/-- **D2367 seal-time allocator fact** over a user side `u` (the recorded seal-cycle start).
Every read EXISTS (reviewer-2 MED-1: an unreadable or zero root, or an unreadable slot, must FAIL
the fact, not skip it): the root is readable and non-null; every level-1 slot is readable; every
level-2 slot of a non-null level-1 entry is readable; every non-null page struct's owner word is
readable and is exactly `TPIDR_EL0`; every abandoned-page counter is readable and 0. (Under D2376
these reads move to the contract content view in the follow-up; until then they are over
`CertiFFI.Card.OS.Standard.abiView`, where the seal-time residency R1 holds.) -/
def SealAlloc (L : AllocLayout) (u : UserSide) : Prop :=
  L.WF ∧
  (∃ l1, read64 (CertiFFI.Card.OS.Standard.abiView u) L.pageMap = some l1 ∧ l1 ≠ 0 ∧
    ∀ i, i < L.l1Len → ∃ l2, read64 (CertiFFI.Card.OS.Standard.abiView u) (addr l1 (8 * i)) = some l2 ∧
      (l2 ≠ 0 → ∀ j, j < L.l2Len → ∃ pg, read64 (CertiFFI.Card.OS.Standard.abiView u) (addr l2 (8 * j)) = some pg ∧
        (pg ≠ 0 → read64 (CertiFFI.Card.OS.Standard.abiView u) pg = some u.regs.tlsRW))) ∧
  ∀ a ∈ L.abandoned, read64 (CertiFFI.Card.OS.Standard.abiView u) a = some 0

end CertiFFI.Programs.Signer.Function.Card.LessThanBit
