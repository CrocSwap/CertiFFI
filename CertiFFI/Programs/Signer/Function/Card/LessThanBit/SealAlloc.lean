/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Card.LessThanBit.SealAllocLayout
public import CertiFFI.Programs.Signer.Function.Card.LessThanBit.SealAllocDefs

public import CertiFFI.Programs.Signer.Function.Card.LessThanBit.TrustV

/-!
# CertiFFI.Programs.Signer.Function.Card.LessThanBit.SealAlloc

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

namespace CertiFFI.Programs.Signer.Function.Card.LessThanBit
open IsaWitness.Std IsaWitness.ModelIface.Model IsaWitness.Std.Cycle IsaWitness.Std.UserView
open IsaWitness.Std.UserView.Abi OSWitness.Machine OSWitness.Contract OSWitness.Standard
open OSWitness.Deploy

/-- reviewer-2's planted case fails: a zero root refutes `SealAlloc`. -/
theorem not_sealAlloc_of_root_zero {L : AllocLayout} {u : UserSide}
    (h0 : read64 (CertiFFI.Card.OS.Standard.abiView u) L.pageMap = some 0) : ¬ SealAlloc L u := by
  rintro ⟨-, ⟨l1, h, hne, -⟩, -⟩
  rw [h0] at h
  exact hne (Option.some.inj h).symm

/-- An unreadable root refutes `SealAlloc`. -/
theorem not_sealAlloc_of_root_none {L : AllocLayout} {u : UserSide}
    (h0 : read64 (CertiFFI.Card.OS.Standard.abiView u) L.pageMap = none) : ¬ SealAlloc L u := by
  rintro ⟨-, ⟨l1, h, -, -⟩, -⟩
  rw [h0] at h
  cases h

end CertiFFI.Programs.Signer.Function.Card.LessThanBit
