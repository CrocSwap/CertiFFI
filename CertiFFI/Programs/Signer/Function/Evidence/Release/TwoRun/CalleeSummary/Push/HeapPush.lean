/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.Push.HeapMirror
public import CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Rep.PrivateStore
public import CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Rep.SArrayBeginUpdate
public import CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Rep.SArrayCommitRaw
public import CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Rep.SArrayMemoryFrame
public import CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.Push.Guards
/-!
# `Release.TwoRun.CalleeSummary.Push.HeapPush`: the push fast path on the heap relation (D2309 C1)

`pushed_core`: from an exclusive entry reading (`Entry` at `⟨m, g0⟩`, the entry view mirroring
`m` on the heap's bytes), the heap after push's four stores (`Ent.mAt m`) and return GPRs
(`gAt 19`) is related, holding `X0` as an exclusive live ByteArray with `value ++ [byte]`,
keeping `rest` and `tail`, with the same cells, pages and private regions. The steps, in
program order: the frame record and saved `X19` (`private_store`), `begin_update` to size
`n + 1`, the byte and the size (`raw_store`), `commit_raw`, the register writes
(`mem_eq_frame`: roots avoid `X8`/`X9`).
-/
@[expose] public section
namespace CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.Push
open CertiFFI.Card.Rules.Release.TwoRun
open CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary
open CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Rep CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Rep.SArray
open CertiFFI.Programs.Signer.Function.Evidence.Release.Export.CalleeSummary.Push (Entry BHeap BCell bytesOf)
set_option autoImplicit false

/-- A read inside a range where two byte maps agree. -/
theorem readLE_keep {m m' : ByteMap} {x : BitVec 64} {w lo hi : Nat} (hx : x.toNat + w ≤ 2 ^ 64)
    (hlo : lo ≤ x.toNat) (hhi : x.toNat + w ≤ hi)
    (hk : ∀ y : BitVec 64, lo ≤ y.toNat → y.toNat < hi → m' y = m y) :
    readLE m' x w = readLE m x w :=
  readLE_congr fun j hj => by
    have := toNat_add_ofNat (a := x) (j := j) (by omega)
    exact hk _ (by omega) (by omega)

/-- `Vector.get` is indexing. -/
theorem vget (v : Vector (BitVec 64) 31) (i : Fin 31) : v.get i = v[i.val] := rfl

namespace Ent
variable (e : Ent)

/-- At the return every GPR but `X8`, `X9` is the entry's. -/
theorem g19_lo (i : Nat) (h : i < 31) (h8 : i ≠ 8) (h9 : i ≠ 9) : (e.gAt 19)[i] = e.g0[i] := by
  by_cases hh : 19 ≤ i
  · exact e.g19_hi i hh h
  · simp only [Ent.gAt, Ent.stepG, Vector.getElem_setIfInBounds]
    have : (30 = i) = False := by simp; omega
    have : (29 = i) = False := by simp; omega
    have : (19 = i) = False := by simp; omega
    have : (9 = i) = False := by simp; omega
    have : (8 = i) = False := by simp; omega
    simp_all

/-- `mAt` keeps every byte off the frame, the pushed byte and the size word. -/
theorem mAt_out (h : e.Ok) (m : ByteMap) {x : BitVec 64}
    (hs : x.toNat < e.sp.toNat - 32 ∨ e.sp.toNat ≤ x.toNat)
    (hb : x.toNat ≠ e.a.toNat + e.n.toNat + 24)
    (hm : x.toNat < e.a.toNat + 8 ∨ e.a.toNat + 16 ≤ x.toNat) : e.mAt m x = m x := by
  obtain ⟨-, room, -, ⟨sp1, sp2⟩, -, aL, -, -, -, -, -, -⟩ := h
  have hsp32 : (e.sp - 32#64).toNat = e.sp.toNat - 32 := by
    rw [BitVec.toNat_sub]; simp; omega
  have hsp16 : (e.sp - 16#64).toNat = e.sp.toNat - 16 := by
    rw [BitVec.toNat_sub]; simp; omega
  have ha8 : (e.a + 8#64).toNat = e.a.toNat + 8 := by
    rw [BitVec.toNat_add]; simp; omega
  have hn : e.n.toNat < 2 ^ 64 := e.n.isLt
  have han : (e.a + e.n + 24#64).toNat = e.a.toNat + e.n.toNat + 24 := by
    rw [BitVec.toNat_add, BitVec.toNat_add]; simp; omega
  simp only [Ent.mAt, writeLE]
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_right (by omega)]

end Ent

set_option maxHeartbeats 1000000 in
/-- **The push fast path hkOs the heap relation** (see the module doc). -/
theorem pushed_core (e : Ent) (hok : e.Ok) (heap : BHeap) (target : BCell) (rest : List BCell)
    (owner : Root) (tail : List Root) (value : List (BitVec 8)) (m : ByteMap)
    (hmV : ∀ x, bytesOf heap.geometry x → e.V x = some (m x))
    (he : Entry heap target rest owner tail value (Mach.mk m e.g0) e.sp)
    (hx : target.Exclusive heap.geometry.roots) :
    ∃ (heap' : BHeap) (cell : BCell), heap'.geometry.cells = heap.geometry.cells ∧
      heap'.geometry.pages = heap.geometry.pages ∧
      heap'.geometry.privateRegions = heap.geometry.privateRegions ∧
      heap'.Related (Mach.mk (e.mAt m) (e.gAt 19)) ∧ cell ∈ heap'.cells ∧ cell.base = e.a ∧
      cell.phase = .live (value ++ [Ent.le e.g0[1] 0]) ∧ cell.spec.IsByteArray ∧
      cell.Exclusive heap'.geometry.roots ∧
      (∀ c, c ∈ rest → c ∈ heap'.cells) ∧
      (∀ r, r ∈ tail → r ∈ heap'.geometry.roots) := by
  have hrc := rc_of_exclusive he hx
  obtain ⟨rel, cells, roots, owned, reference, location, live, byteArray, scratch,
    ⟨region, rmem, stack, contains⟩, slots⟩ := he
  have hok' := hok
  obtain ⟨-, room, -, ⟨sp1, sp2⟩, -, aL, disjSO, -, -, -, vN, vC⟩ := hok'
  have tmem : target ∈ heap.cells := by rw [cells]; exact List.mem_cons_self
  have omem : owner ∈ heap.geometry.roots := by rw [roots]; exact List.mem_cons_self
  have trel := rel.cells target tmem
  have ids : (heap.cells.map SArray.Cell.id).Nodup := by
    have h := rel.footprint.objectIds
    rw [rel.footprintCells, List.map_map] at h
    exact h
  -- the owner root reads `X0`
  have hbase : target.base = e.a := by
    have r := rel.roots owner omem
    unfold SArray.RootRelated at r
    rw [reference] at r
    obtain ⟨cell, cm, cid, cread, -⟩ := r
    have same : cell = target :=
      eq_of_nodup_keys SArray.Cell.id heap.cells ids cell target cm tmem cid
    subst same
    rw [location] at cread
    rw [← cread]
    rfl
  -- layout
  have eb : target.spec.elementSize = 1 := byteArray.1
  have hlay : target.spec.request.layout.bytes = 24 + 1 * target.spec.capacity := by
    rw [target.spec.layout, eb]; rfl
  have hfits := target.spec.request.fits
  have hwf := trel.wellFormed.2.2
  simp only [SArray.Cell.object] at hwf
  rw [hbase] at hwf
  have husable : 24 + target.spec.capacity ≤ target.spec.request.usableBytes := by omega
  have hin : ∀ x : BitVec 64, e.a.toNat ≤ x.toNat →
      x.toNat < e.a.toNat + target.spec.request.usableBytes → bytesOf heap.geometry x := by
    intro x h1 h2
    refine .inl ⟨target.footprint, ?_, ?_⟩
    · rw [rel.footprintCells]; exact List.mem_map_of_mem tmem
    · show InRegion target.base _ x
      rw [hbase]; exact ⟨h1, h2⟩
  have ha8 : (e.a + 8#64).toNat = e.a.toNat + 8 := by rw [BitVec.toNat_add]; simp; omega
  have ha16 : (e.a + 16#64).toNat = e.a.toNat + 16 := by rw [BitVec.toNat_add]; simp; omega
  have ha4 : (e.a + 4#64).toNat = e.a.toNat + 4 := by rw [BitVec.toNat_add]; simp; omega
  have ha6 : (e.a + 6#64).toNat = e.a.toNat + 6 := by rw [BitVec.toNat_add]; simp; omega
  have ha7 : (e.a + 7#64).toNat = e.a.toNat + 7 := by rw [BitVec.toNat_add]; simp; omega
  -- size and capacity from the mirrored view
  have rdN : readLE m (e.a + 8#64) 8 = e.n := readLE_of_field fun j hj => by
    have hj' := toNat_add_ofNat (a := e.a + 8#64) (j := j) (by omega)
    have h1 := vN j hj
    rw [hmV _ (hin _ (by omega) (by omega))] at h1
    exact Option.some.inj h1
  have rdC : readLE m (e.a + 16#64) 8 = e.c := readLE_of_field fun j hj => by
    have hj' := toNat_add_ofNat (a := e.a + 16#64) (j := j) (by omega)
    have h1 := vC j hj
    rw [hmV _ (hin _ (by omega) (by omega))] at h1
    exact Option.some.inj h1
  have hmeta := trel.metadata
  simp only [SArray.Cell.MetadataRelated, live] at hmeta
  obtain ⟨hsz, hmn, hmc⟩ := hmeta
  have hsize : target.size = e.n.toNat := by
    rw [hbase] at hmn
    change readLE m (e.a + 8#64) 8 = _ at hmn
    rw [rdN] at hmn
    rw [hmn, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hcap : target.spec.capacity = e.c.toNat := by
    rw [hbase] at hmc
    change readLE m (e.a + 16#64) 8 = _ at hmc
    rw [rdC] at hmc
    rw [hmc, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  -- the header at entry
  have hdr := trel.header
  simp only [SArray.Cell.HeaderRelated, live] at hdr
  have hdr0 : Header.read target.base (Mach.mk m e.g0) =
      {rc := 1#32, size := 0#16, other := target.headerOther, tag := 248#8} := by
    obtain ⟨h1, h2, h3⟩ := hdr
    have h0 : (Header.read target.base (Mach.mk m e.g0)).rc = 1#32 := hrc
    rw [← h0, ← h1, ← h2, ← h3]
  -- address arithmetic
  have hsp32 : (e.sp - 32#64).toNat = e.sp.toNat - 32 := by rw [BitVec.toNat_sub]; simp; omega
  have hsp16 : (e.sp - 16#64).toNat = e.sp.toNat - 16 := by rw [BitVec.toNat_sub]; simp; omega
  have hn : e.n.toNat < 2 ^ 64 := e.n.isLt
  have han : (e.a + e.n + 24#64).toNat = e.a.toNat + e.n.toNat + 24 := by
    rw [BitVec.toNat_add, BitVec.toNat_add]; simp; omega
  -- what `mAt` hkOs on the object
  have hkO : ∀ y : BitVec 64, e.a.toNat ≤ y.toNat → y.toNat < e.a.toNat + 24 + e.c.toNat →
      y.toNat ≠ e.a.toNat + e.n.toNat + 24 →
      (y.toNat < e.a.toNat + 8 ∨ e.a.toNat + 16 ≤ y.toNat) → e.mAt m y = m y :=
    fun y h1 h2 h3 h4 => e.mAt_out hok m (by omega) h3 h4
  -- stack containment and slots
  simp only [Region.Contains] at contains
  have c1 : region.region.Contains ⟨e.sp - 32#64, 16⟩ := by
    simp only [Region.Contains]; omega
  have c2 : region.region.Contains ⟨e.sp - 16#64, 8⟩ := by
    simp only [Region.Contains]; omega
  have sl1 : ∀ root, root ∈ heap.geometry.roots → ∀ slot, root.location = .slot slot →
      (Region.mk slot 8).Disjoint ⟨e.sp - 32#64, 16⟩ := by
    intro root hr slot hl
    have := slots root hr slot hl
    simp only [Region.Disjoint] at this ⊢; omega
  have sl2 : ∀ root, root ∈ heap.geometry.roots → ∀ slot, root.location = .slot slot →
      (Region.mk slot 8).Disjoint ⟨e.sp - 16#64, 8⟩ := by
    intro root hr slot hl
    have := slots root hr slot hl
    simp only [Region.Disjoint] at this ⊢; omega
  -- 1, 2: the frame record and the saved `X19`
  have s1 : StoreEffect 16 (e.sp - 32#64) ((e.g0[30] ++ e.g0[29]).cast (by decide))
      (Mach.mk m e.g0)
      (Mach.mk (writeLE m (e.sp - 32#64) 16 ((e.g0[30] ++ e.g0[29]).cast (by decide))) e.g0) :=
    ⟨by omega, rfl⟩
  have r1 := SArray.Heap.private_store heap _ _ rel region rmem stack 16 _ _ s1 c1 sl1
    (fun _ _ _ _ => rfl)
  have s2 : StoreEffect 8 (e.sp - 16#64) e.g0[19]
      (Mach.mk (writeLE m (e.sp - 32#64) 16 ((e.g0[30] ++ e.g0[29]).cast (by decide))) e.g0)
      (Mach.mk (writeLE (writeLE m (e.sp - 32#64) 16 ((e.g0[30] ++ e.g0[29]).cast (by decide)))
        (e.sp - 16#64) 8 e.g0[19]) e.g0) :=
    ⟨by omega, rfl⟩
  have r2 := SArray.Heap.private_store heap _ _ r1 region rmem stack 8 _ _ s2 c2 sl2
    (fun _ _ _ _ => rfl)
  -- 3: begin the update to size `n + 1`
  have rB := SArray.Heap.begin_update heap _ r2 target rest cells hx (e.n.toNat + 1)
    (by omega) owner tail roots owned reference
  -- 4, 5: the byte and the size
  have s3 : StoreEffect 1 (e.a + e.n + 24#64) (e.g0[1].extractLsb' 0 8)
      (Mach.mk (writeLE (writeLE m (e.sp - 32#64) 16 ((e.g0[30] ++ e.g0[29]).cast (by decide)))
        (e.sp - 16#64) 8 e.g0[19]) e.g0)
      (Mach.mk (writeLE (writeLE (writeLE m (e.sp - 32#64) 16
        ((e.g0[30] ++ e.g0[29]).cast (by decide))) (e.sp - 16#64) 8 e.g0[19])
        (e.a + e.n + 24#64) 1 (e.g0[1].extractLsb' 0 8)) e.g0) :=
    ⟨by omega, rfl⟩
  have r3 := SArray.Heap.raw_store _ _ _ rB _ List.mem_cons_self rfl 1 _ _ s3
    (by simp only [Region.Contains, Rep.Heap.cellRegion, SArray.Cell.footprint]; rw [hbase]; omega)
    (fun _ _ _ _ => rfl)
  have s4 : StoreEffect 8 (e.a + 8#64) (e.n + 1#64)
      (Mach.mk (writeLE (writeLE (writeLE m (e.sp - 32#64) 16
        ((e.g0[30] ++ e.g0[29]).cast (by decide))) (e.sp - 16#64) 8 e.g0[19])
        (e.a + e.n + 24#64) 1 (e.g0[1].extractLsb' 0 8)) e.g0)
      (Mach.mk (e.mAt m) e.g0) :=
    ⟨by omega, rfl⟩
  have r4 := SArray.Heap.raw_store _ _ _ r3 _ List.mem_cons_self rfl 8 _ _ s4
    (by simp only [Region.Contains, Rep.Heap.cellRegion, SArray.Cell.footprint]; rw [hbase]; omega)
    (fun _ _ _ _ => rfl)
  -- 6: commit `value ++ [byte]`
  have hdr4 : Header.read target.base (Mach.mk (e.mAt m) e.g0) =
      Header.read target.base (Mach.mk m e.g0) := by
    rw [hbase]
    have hk : ∀ y : BitVec 64, e.a.toNat ≤ y.toNat → y.toNat < e.a.toNat + 8 →
        e.mAt m y = m y := fun y h1 h2 => hkO y h1 (by omega) (by omega) (.inl h2)
    simp only [Header.read]
    congr 1
    all_goals (refine readLE_keep ?_ ?_ ?_ hk <;> omega)
  have hlen : value.length = e.n.toNat := by
    rw [byte_array_length heap _ rel target tmem byteArray value live, hsize]
  have rC := SArray.Heap.commit_raw _ _ r4 _ rest rfl rfl _ tail rfl rfl reference
    (value ++ [Ent.le e.g0[1] 0]) (hdr4.trans hdr0) ⟨?meta1, ?meta2⟩ ?payload
  case meta1 =>
    have := s4.readback
    change readLE (e.mAt m) (target.base + 8#64) 8 = _
    rw [hbase, this]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat] <;> omega
  case meta2 =>
    change readLE (e.mAt m) (target.base + 16#64) 8 = _
    rw [hbase, readLE_keep (lo := e.a.toNat + 16) (hi := e.a.toNat + 24) (by omega) (by omega)
      (by omega) (fun y h1 h2 => hkO y (by omega) (by omega) (by omega) (.inr h1)), ← hbase]
    exact hmc
  case payload =>
    apply (byteArray.2 _ _ _).mpr
    apply List.ext_getElem
    · simp only [List.length_append, List.length_singleton, List.length_ofFn, hlen, eb]
      omega
    · intro i h1 h2
      rw [List.getElem_ofFn]
      simp only [SArray.Cell.dataBytes, SArray.Cell.dataAddress]
      have hi : i < e.n.toNat + 1 := by
        simp only [List.length_append, List.length_singleton, hlen] at h1; omega
      have hX : (target.base + BitVec.ofNat 64 (prefixBytes + i)).toNat =
          e.a.toNat + 24 + i := by
        rw [hbase, toNat_add_ofNat (by simp only [prefixBytes]; omega)]
        simp only [prefixBytes]; omega
      rcases (by omega : i < e.n.toNat ∨ i = e.n.toNat) with hl | rfl
      · rw [List.getElem_append_left (by omega)]
        rw [hkO _ (by omega) (by omega) (by omega) (by omega)]
        exact byte_array_read heap _ rel target tmem byteArray value live i (by omega)
      · rw [List.getElem_append_right (by omega)]
        simp only [hlen, Nat.sub_self, List.getElem_singleton]
        simp only [Ent.mAt, writeLE]
        rw [ite_eq_right (by omega), ite_eq_left (by omega)]
        rw [hX, han, show e.a.toNat + 24 + e.n.toNat - (e.a.toNat + e.n.toNat + 24) = 0 by omega]
        apply BitVec.eq_of_toNat_eq
        simp [Ent.le, BitVec.extractLsb'_toNat]
  -- the exclusive result
  have hexcl := SArray.Cell.raw_to_owned_exclusive _ _ _ (r4.cells _ List.mem_cons_self) rfl _
    tail rfl rfl reference (value ++ [Ent.le e.g0[1] 0])
  -- 7: the return GPRs (roots avoid `X8`, `X9`)
  have r5 := SArray.Heap.mem_eq_frame _ _ (Mach.mk (e.mAt m) (e.gAt 19)) rC rfl (by
    intro root hr
    obtain ⟨r0, hr0, hl0⟩ :
        ∃ r0, r0 ∈ heap.geometry.roots ∧ r0.location = root.location := by
      rcases List.mem_cons.mp hr with h | h
      · exact ⟨owner, omem, by rw [h]⟩
      · exact ⟨root, by rw [roots]; exact List.mem_cons_of_mem _ h, rfl⟩
    cases hloc : root.location with
    | register reg =>
        rw [hloc] at hl0
        obtain ⟨h8, h9, -⟩ := scratch r0 hr0 reg hl0
        simp only [Location.read]
        rw [vget, vget, e.g19_lo reg.val reg.isLt h8 h9]
    | slot slot => simp only [Location.read])
  refine ⟨_, _, ?_, ?_, ?_, r5, List.mem_cons_self, hbase, rfl, byteArray, hexcl,
    fun c hc => List.mem_cons_of_mem _ hc, fun r hr => List.mem_cons_of_mem _ hr⟩ <;> rfl

end CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.Push
