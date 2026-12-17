/- SPDX-License-Identifier: Apache-2.0 -/
module

public import CertiFFI.Generic.Card.LessThanBit.TrustV

/-!
# CertiFFI.Generic.Card.LessThanBit.SealAlloc

Doug D2367: allocator page ownership is a MEASURED SEAL-TIME FACT. It is not OPEN and not an
entry assumption. It is a clause of the D2311 start instance (`StartSeal`, on the user side of the
recorded seal-cycle start `s0`; boss 18:23Z). Definitions only. No premise, no axiom.

The allocator is the Lean runtime's mimalloc v3 (`mi_version` = 30405 in the measured image): a
global two-level page map, no segments (runtime-arch 18:30Z, from `mi_free`). `(r)`-class: the
layout is generic over images on the same runtime; an image instantiates `AllocLayout` from its
facts.
* The page of a pointer `p`: `L2 = L1[p >>> l1Shift]`, `page = L2[(p >>> l2Shift) &&& l2Mask]`,
  with `L1 = *pageMap`. A null entry means not mimalloc's.
* The owner word is `mi_page_t.xthread_id`, the 8 bytes at OFFSET 0 of the page struct, compared to
  `TPIDR_EL0`. The low 2 bits are flags. The fast local free path needs exact equality.
`SealAlloc L u` (concurrency's `SealOwn` + no abandoned pages, D2367; exact equality per concurrency
18:30Z): every page struct the page map names has owner word exactly `TPIDR_EL0` (flags 0), and
every abandoned-page counter reads 0. Quantifying over the whole map, not over a heap walk, makes
it independent of how the consumer enumerates pages. concurrency's per-image bridging fact (a live
cell's page = its map lookup) connects it to `Rep.Heap.pages`.
-/

@[expose] public section
set_option autoImplicit false

namespace CertiFFI.Generic.Card.LessThanBit
open IsaWitness.Std IsaWitness.ModelIface.Model IsaWitness.Std.Cycle IsaWitness.Std.UserView
open IsaWitness.Std.UserView.Abi OSWitness.Machine OSWitness.Contract OSWitness.Standard
open OSWitness.Deploy

/-- The allocator layout an image instantiates from its facts. -/
structure AllocLayout where
  /-- The address of the page-map root pointer (`_mi_page_map`). -/
  pageMap : BitVec 64
  /-- Level-1 entries scanned (`2 ^ (VA bits − l1Shift)`). -/
  l1Len : Nat
  /-- Level-2 entries per level-1 entry (`l2Mask + 1`). -/
  l2Len : Nat
  /-- The addresses of the abandoned-page counters (subprocess / arena), each 8 bytes. -/
  abandoned : List (BitVec 64)

/-- Well-formedness of a layout (reviewer-2 LOW-1): both map levels are non-empty and at least one
abandoned-page counter is named, so neither clause of `SealAlloc` can hold vacuously through the
layout. The image's instance must also take these numbers from its facts (checked where it is
instantiated). -/
def AllocLayout.WF (L : AllocLayout) : Prop :=
  0 < L.l1Len ∧ 0 < L.l2Len ∧ L.abandoned ≠ []

/-- **D2367 seal-time allocator fact** over a user side `u` (the recorded seal-cycle start).
Every read EXISTS (reviewer-2 MED-1: an unreadable or zero root, or an unreadable slot, must FAIL
the fact, not skip it): the root is readable and non-null; every level-1 slot is readable; every
level-2 slot of a non-null level-1 entry is readable; every non-null page struct's owner word is
readable and is exactly `TPIDR_EL0`; every abandoned-page counter is readable and 0. (Under D2376
these reads move to the contract content view in the follow-up; until then they are over
`abiView`, where the seal-time residency R1 holds.) -/
def SealAlloc (L : AllocLayout) (u : UserSide) : Prop :=
  L.WF ∧
  (∃ l1, read64 (abiView u) L.pageMap = some l1 ∧ l1 ≠ 0 ∧
    ∀ i, i < L.l1Len → ∃ l2, read64 (abiView u) (addr l1 (8 * i)) = some l2 ∧
      (l2 ≠ 0 → ∀ j, j < L.l2Len → ∃ pg, read64 (abiView u) (addr l2 (8 * j)) = some pg ∧
        (pg ≠ 0 → read64 (abiView u) pg = some u.regs.tlsRW))) ∧
  ∀ a ∈ L.abandoned, read64 (abiView u) a = some 0

/-- reviewer-2's planted case fails: a zero root refutes `SealAlloc`. -/
theorem not_sealAlloc_of_root_zero {L : AllocLayout} {u : UserSide}
    (h0 : read64 (abiView u) L.pageMap = some 0) : ¬ SealAlloc L u := by
  rintro ⟨-, ⟨l1, h, hne, -⟩, -⟩
  rw [h0] at h
  exact hne (Option.some.inj h).symm

/-- An unreadable root refutes `SealAlloc`. -/
theorem not_sealAlloc_of_root_none {L : AllocLayout} {u : UserSide}
    (h0 : read64 (abiView u) L.pageMap = none) : ¬ SealAlloc L u := by
  rintro ⟨-, ⟨l1, h, -, -⟩, -⟩
  rw [h0] at h
  cases h

end CertiFFI.Generic.Card.LessThanBit
