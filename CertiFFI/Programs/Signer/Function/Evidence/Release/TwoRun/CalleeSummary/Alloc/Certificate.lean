/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.Alloc.Stores
public import CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.Alloc.BodyEffects
public import CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.Alloc.Rooted
/-! Heap part of the rooted warm certificate at the seven-store byte map. -/
@[expose] public section
namespace CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.Alloc
open CertiFFI.Card.Rules.Release.TwoRun
open CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary
open CertiFFI.Programs.Signer.Function.Evidence.Release.Export.CalleeSummary.Alloc Rep
set_option autoImplicit false

theorem prefix_frame (M : Mach) (sp tls : BitVec 64) (h : 32 ≤ sp.toNat) :
    MemoryFrame [⟨sp - 32#64, 32⟩, ⟨tls + 32#64, 8⟩] M
      ⟨prefixMap M sp tls, M.gpr⟩ := by
  have a : (sp - 32#64).toNat = sp.toNat - 32 := by
    rw [BitVec.toNat_sub_of_le (by exact h)]; rfl
  have b : (sp - 16#64).toNat = sp.toNat - 16 := by
    rw [BitVec.toNat_sub_of_le (by change 16 ≤ sp.toNat; omega)]; rfl
  intro x away
  have h1 := away _ List.mem_cons_self
  have h2 := away _ (List.mem_cons_of_mem _ List.mem_cons_self)
  simp only [InRegion] at h1 h2
  simp only [prefixMap]
  rw [writeLE_out _ _ _ _ (by omega), writeLE_out _ _ _ _ (by omega),
    writeLE_out _ _ _ _ (by omega)]

/-- Seven actual byte-map stores, X0 and the saved-register frame suffice for the
full heap transition. No facts about intermediate heaps or saved roots are needed. -/
theorem certificate {α : Type} {heap : Heap α} {root : Root} {caller : List Root}
    {pg : Page} {rest : List Page} {spec : ScalarCtor α} {M T : Mach}
    {sp tls base : BitVec 64} {tail : List (BitVec 64)}
    (entry : Entry heap root caller pg rest spec M sp tls)
    (active : pg.active = base :: tail) (hs : 32 ≤ sp.toNat)
    (mem : T.mem = warmMap M sp tls) (h0 : T.gpr.get ⟨0, by decide⟩ = base)
    (abi : ∀ i : Fin 31, Stable i → T.gpr.get i = M.gpr.get i) :
    (heap.allocateAtHead pg rest base tail spec).Related T := by
  refine rooted entry active _ (prefix_frame M sp tls hs) ?_ abi
  obtain ⟨rel, -, -, pages, -, -, -, requested, selected, -⟩ := entry
  have pm : pg ∈ heap.pages := by rw [pages]; exact List.mem_cons_self
  have old := rel.pages pg pm
  have head := old.activeHead
  have chain := old.activeChain
  rw [active, List.headD_cons] at head
  rw [active, Rep.Alloc.FreeChain] at chain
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
  rw [← old.used]
  refine body_effects (by omega) (by omega) (by omega)
    (pg.used_bound _ _ _ old).2 h0 ?_
  rw [mem, warmMap, selected]
  simp only [head, chain.1, requested]
  congr 1
  simp

end CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.Alloc
