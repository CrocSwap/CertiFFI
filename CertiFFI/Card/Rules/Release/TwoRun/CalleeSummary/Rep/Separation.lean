/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Rep.Heap
public import CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Rep.Object
public import CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Rep.CountFrame
/-!
# `CalleeSummary.Rep.Separation`

Ported from lean-runtime cfc6ef4c `Representation/Separation.lean` (D2309).
-/
@[expose] public section

namespace CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Rep
set_option autoImplicit true
universe u



namespace Region

theorem disjoint_symm (first second : Region) (apart : first.Disjoint second) :
    second.Disjoint first := apart.symm

theorem disjoint_subregions (first second a b : Region)
    (apart : first.Disjoint second) (containsA : first.Contains a) (containsB : second.Contains b) :
    a.Disjoint b := by
  unfold Disjoint Contains at *
  omega

theorem slice_contains (region : Region) (bounds : region.WellFormed)
    (offset size : Nat) (positive : 0 < size) (fits : offset + size ≤ region.bytes) :
    region.Contains ⟨region.base + BitVec.ofNat 64 offset, size⟩ := by
  have address := CountStore.offset_toNat region.base region.bytes offset bounds (by omega)
  unfold Contains
  simp only
  rw [address]
  omega

theorem byte_not_inside (first second : Region) (apart : first.Disjoint second)
    (address : BitVec 64) (inside : InRegion first.base first.bytes address) :
    ¬InRegion second.base second.bytes address := by
  unfold Disjoint InRegion at *
  omega

end Region
namespace Heap

theorem private_metadata_apart (heap : Heap α) (state : Mach) (related : heap.Related state)
    (page : Page) (pageMember : page ∈ heap.pages)
    (region : PrivateRegion) (regionMember : region ∈ heap.privateRegions)
    (differentKind : region.kind ≠ .allocator page.id) : region.region.Disjoint page.metadata := by
  obtain ⟨metadata, member, kind, same⟩ := related.pageMetadata page pageMember
  have different : region.id ≠ metadata.id := by
    intro equalId
    have equal := eq_of_nodup_keys PrivateRegion.id heap.privateRegions related.privateIds
      region metadata regionMember member equalId
    exact differentKind (equal ▸ kind)
  rw [← same]
  exact related.privateApart region regionMember metadata member different

theorem page_metadata_apart (heap : Heap α) (state : Mach) (related : heap.Related state)
    (first : Page) (firstMember : first ∈ heap.pages)
    (second : Page) (secondMember : second ∈ heap.pages) (different : first.id ≠ second.id) :
    first.metadata.Disjoint second.metadata := by
  obtain ⟨region, member, kind, same⟩ := related.pageMetadata first firstMember
  rw [← same]
  apply heap.private_metadata_apart state related second secondMember region member
  rw [kind]
  exact fun h => different (PrivateKind.allocator.inj h)

end Heap

end CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Rep
