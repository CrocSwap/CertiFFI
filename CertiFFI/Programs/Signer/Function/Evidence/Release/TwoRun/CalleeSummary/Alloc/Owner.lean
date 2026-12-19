/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.Alloc.Certificate
@[expose] public section
namespace CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.Alloc
open CertiFFI.Card.Rules.Release.TwoRun
open CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary
open CertiFFI.Programs.Signer.Function.Evidence.Release.Export.CalleeSummary.Alloc Rep
set_option autoImplicit false

/-- The selected page's v3 owner word is unchanged by the warm allocation. -/
theorem owner_frame {α : Type} {heap : Heap α} {root : Root} {caller : List Root}
    {pg : Page} {rest : List Page} {spec : ScalarCtor α} {M : Mach}
    {sp tls base : BitVec 64} {tail : List (BitVec 64)}
    (entry : Entry heap root caller pg rest spec M sp tls)
    (active : pg.active = base :: tail) (hs : 32 ≤ sp.toNat) :
    readLE (warmMap M sp tls) pg.base 8 = readLE M.mem pg.base 8 := by
  obtain ⟨rel, -, -, pages, -, -, -, -, selected, stack, thread, -⟩ := entry
  have pm : pg ∈ heap.pages := by rw [pages]; exact List.mem_cons_self
  have old := rel.pages pg pm
  have head := old.activeHead
  rw [active, List.headD_cons] at head
  have bm : base ∈ pg.blocks := old.partition.mem_iff.mp (by simp [active])
  obtain ⟨r, hr, -, same⟩ := rel.pageMetadata pg pm
  have dis := rel.blocksPrivate pg pm base bm r hr
  rw [same] at dis
  have bound : pg.base.toNat + pg.metadataBytes ≤ 2^64 := old.metadataBounds
  have block : base.toNat + pg.usableBytes ≤ 2^64 := (old.geometry base bm).2.2.2
  have := old.metadataFits
  have := old.usableHeader
  change base.toNat + pg.usableBytes ≤ pg.base.toNat ∨
    pg.base.toNat + pg.metadataBytes ≤ base.toNat at dis
  have owner : pg.metadata.Contains ⟨pg.base, 8⟩ := by
    change pg.base.toNat ≤ pg.base.toNat ∧
      pg.base.toNat + 8 ≤ pg.base.toNat + pg.metadataBytes
    omega
  have hp : readLE (prefixMap M sp tls) pg.base 8 = readLE M.mem pg.base 8 := by
    apply MemoryFrame.read_frame _ _ _ (prefix_frame M sp tls hs) _ _ (by omega)
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    · obtain ⟨u, hu, ku, cu⟩ := stack
      have sep := heap.private_metadata_apart M rel pg pm u hu
        (by rw [ku]; exact PrivateKind.noConfusion)
      exact Region.disjoint_subregions _ _ _ _ (Or.symm sep) owner cu
    · obtain ⟨u, hu, ku, cu⟩ := thread
      have sep := heap.private_metadata_apart M rel pg pm u hu
        (by rw [ku]; exact PrivateKind.noConfusion)
      exact Region.disjoint_subregions _ _ _ _ (Or.symm sep) owner
        ⟨cu.1, Nat.le_trans (Nat.add_le_add_left (by decide : 8 ≤ 16) _) cu.2⟩
  rw [← hp, warmMap, selected, head, bodyMap]
  apply readLE_congr
  intro j hj
  have h8 := toNat_add_ofNat (a := pg.base) (j := 8) (by omega)
  have h16 := toNat_add_ofNat (a := pg.base) (j := 16) (by omega)
  have h4 := toNat_add_ofNat (a := base) (j := 4) (by omega)
  have hx := toNat_add_ofNat (a := pg.base) (j := j) (by omega)
  rw [writeLE_out _ _ _ _ (by omega), writeLE_out _ _ _ _ (by omega),
    writeLE_out _ _ _ _ (by omega), writeLE_out _ _ _ _ (by omega)]

end CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.Alloc
