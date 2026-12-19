/- SPDX-License-Identifier: Apache-2.0 -/
module

@[expose] public section
namespace CertiFFI.Programs.Signer.Function.Card.LessThanBit
set_option autoImplicit false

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

end CertiFFI.Programs.Signer.Function.Card.LessThanBit
