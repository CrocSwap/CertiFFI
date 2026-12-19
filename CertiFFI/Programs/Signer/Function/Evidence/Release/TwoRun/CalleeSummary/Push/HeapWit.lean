/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.Push.HeapPush
/-!
# `Release.TwoRun.CalleeSummary.Push.HeapWit`: the push heap pre is satisfiable (D2309 C1, A')

A concrete byte-array heap on an abstract machine (no Sail image): one allocator page with two
64-byte blocks, the target ByteArray `[0xab, 0xcd]` (capacity 8, `rc = 1`, owned by `X0`) and
another live ByteArray owned by `X3` and borrowed by `X2`; the page metadata and a stack frame
are private regions. `heapWit`: it is a `FastX` entry reading with an exclusive target, a
non-empty `rest`, a borrowed caller root on another cell, low VAs, matching trace entry data
(`Ent.Ok`, the view mirroring the bytes), and `pushed_core`'s post holds at the return machine.
-/
@[expose] public section
namespace CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.Push.HeapWit
open CertiFFI.Card.Rules.Release.TwoRun
open CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary
open CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Rep
open CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Rep.SArray
open CertiFFI.Programs.Signer.Function.Evidence.Release.Export.CalleeSummary.Push (Entry BHeap BCell bytesOf FastX rcOf)
set_option autoImplicit false

def B1 : BitVec 64 := 0x100000#64
def B2 : BitVec 64 := 0x100040#64
def PG : BitVec 64 := 0x0F0000#64
def SP : BitVec 64 := 0x200040#64

def layout : Layout := ⟨32, 8, by decide, by decide⟩
def request : AllocRequest := ⟨layout, 64, 0, by decide, by decide⟩
def spec : Spec (List (BitVec 8)) := byteArraySpec request 8 rfl

def v0 : BitVec 8 := 0xab#8
def v1 : BitVec 8 := 0xcd#8

def target : BCell :=
  { id := 0, page := some 0, base := B1, spec := spec, size := 2, linear := false,
    phase := .live [v0, v1] }
def other : BCell :=
  { id := 1, page := some 0, base := B2, spec := spec, size := 0, linear := false,
    phase := .live [] }

def owner : Root := ⟨0, .register 0, .object 0, .owned⟩
def ownO : Root := ⟨1, .register 3, .object 1, .owned⟩
def borO : Root := ⟨2, .register 2, .object 1, .borrowed⟩

def page : Page :=
  { id := 0, base := PG, metadataBytes := 32, usableBytes := 64, alignment := 16, sizeClass := 0,
    blocks := [B1, B2], active := [], localFree := [] }
def metaR : PrivateRegion := ⟨0, .allocator 0, ⟨PG, 32⟩⟩
def stackR : PrivateRegion := ⟨1, .stack, ⟨0x200000#64, 64⟩⟩

def geom : Rep.Heap Unit :=
  { permissions := ⟨fun _ => True, fun _ => True⟩,
    cells := [target.footprint, other.footprint], roots := [owner, ownO, borO],
    pages := [page], privateRegions := [metaR, stackR], nextObject := 2, nextRoot := 3,
    nextPage := 1, nextPrivate := 2 }
def heapW : BHeap := ⟨[target, other], geom⟩

/-- The bytes: headers (`rc = 1`, `other = 1`, tag `248`), sizes, capacities, the target's two
data bytes, and the page's used/capacity counts; zero elsewhere. -/
def mem : ByteMap := fun x =>
  if x = B1 then 1#8 else if x = B1 + 6#64 then 1#8 else if x = B1 + 7#64 then 248#8
  else if x = B1 + 8#64 then 2#8 else if x = B1 + 16#64 then 8#8
  else if x = B1 + 24#64 then v0 else if x = B1 + 25#64 then v1
  else if x = B2 then 1#8 else if x = B2 + 6#64 then 1#8 else if x = B2 + 7#64 then 248#8
  else if x = B2 + 16#64 then 8#8
  else if x = PG + 16#64 then 2#8 else if x = PG + 20#64 then 2#8
  else 0#8

def gpr : Vector (BitVec 64) 31 :=
  ((Vector.replicate 31 0#64).set 0 B1).set 2 B2 |>.set 3 B2

def M : Mach := ⟨mem, gpr⟩

theorem pageRel : page.Related geom.cells geom.permissions M := by
  refine {
    metadataFits := by decide
    metadataBounds := by show PG.toNat + 32 ≤ 2 ^ 64; decide
    usableHeader := by decide
    alignmentPositive := by decide
    capacityBound := by decide
    uniqueBlocks := by decide
    partition := ?_
    activeHead := by decide +kernel
    localHead := by decide +kernel
    used := by decide +kernel
    capacity := by decide +kernel
    activeChain := trivial
    localChain := trivial
    geometry := ?_
    blocksApart := ?_
    allocatedClass := ?_
    metadataReadable := fun _ _ => trivial
    metadataWritable := fun _ _ => trivial
    blockReadable := fun _ _ _ _ => trivial
    blockWritable := fun _ _ _ _ => trivial }
  · exact List.Perm.refl _
  · intro base hb
    simp only [page, List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl <;> simp only [Page.block, Region.WellFormed] <;> decide
  · intro a ha b hb hne
    simp only [page, List.mem_cons, List.not_mem_nil, or_false] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
      first | exact absurd rfl hne | (simp only [Page.block, Region.Disjoint]; decide)
  · intro cell hc _
    simp only [geom, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl <;> decide

theorem footRel : geom.FootprintRelated M := by
  refine {
    wellFormed := ?_, pages := ?_, objectIds := by decide, objectBases := by decide,
    rootIds := by decide, rootLocations := by decide, pageIds := by decide,
    privateIds := by decide, objectFresh := ?_, rootFresh := ?_, pageFresh := ?_,
    privateFresh := ?_, rootAdmitted := ?_, rootSlot := ?_, rootSlotsApart := ?_,
    cellPages := ?_, pageMetadata := ?_, privateBounds := ?_, privateApart := ?_,
    cellsApart := ?_, cellsPrivate := ?_, blocksPrivate := ?_, pagesApart := ?_,
    freeCells := ?_, cellReadable := fun _ _ _ _ => trivial,
    cellWritable := fun _ _ _ _ => trivial, privateReadable := fun _ _ _ _ => trivial,
    privateWritable := fun _ _ _ _ => trivial }
  · intro cell h
    simp only [geom, heapW, page, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl <;> simp only [Rep.Cell.object, LiveObject.WellFormed] <;> decide
  · intro p h
    simp only [geom, heapW, page, List.mem_cons, List.not_mem_nil, or_false] at h
    subst h; exact pageRel
  · intro cell h
    simp only [geom, heapW, page, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl <;> decide
  · intro root h
    simp only [geom, heapW, page, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl <;> decide
  · intro p h
    simp only [geom, heapW, page, List.mem_cons, List.not_mem_nil, or_false] at h
    subst h; decide
  · intro r h
    simp only [geom, heapW, page, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl <;> decide
  · intro root h
    simp only [geom, heapW, page, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl <;> trivial
  · intro root h a hl
    simp only [geom, heapW, page, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl <;> cases hl
  · intro r1 h1 r2 h2 _ a b ha hb
    simp only [geom, heapW, page, List.mem_cons, List.not_mem_nil, or_false] at h1
    rcases h1 with rfl | rfl | rfl <;> cases ha
  · intro cell h id hid
    simp only [geom, heapW, page, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl <;> (cases hid; exact ⟨page, List.mem_cons_self, rfl⟩)
  · intro p h
    simp only [geom, heapW, page, List.mem_cons, List.not_mem_nil, or_false] at h
    subst h; exact ⟨metaR, List.mem_cons_self, rfl, rfl⟩
  · intro r h
    simp only [geom, heapW, page, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl <;> (simp only [Region.WellFormed]; decide)
  · intro r1 h1 r2 h2 hne
    simp only [geom, heapW, page, List.mem_cons, List.not_mem_nil, or_false] at h1 h2
    rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl <;>
      first | exact absurd rfl hne | (simp only [Region.Disjoint]; decide)
  · intro c1 h1 c2 h2 hne
    simp only [geom, heapW, page, List.mem_cons, List.not_mem_nil, or_false] at h1 h2
    rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl <;>
      first | exact absurd rfl hne | (simp only [LiveObject.Disjoint, Rep.Cell.object]; decide)
  · intro c h r hr
    simp only [geom, heapW, page, List.mem_cons, List.not_mem_nil, or_false] at h hr
    rcases h with rfl | rfl <;> rcases hr with rfl | rfl <;>
      (simp only [Rep.Heap.cellRegion, Region.Disjoint]; decide)
  · intro p h b hb r hr
    simp only [geom, heapW, page, List.mem_cons, List.not_mem_nil, or_false] at h
    subst h
    simp only [geom, heapW, page, List.mem_cons, List.not_mem_nil, or_false] at hb hr
    rcases hb with rfl | rfl <;> rcases hr with rfl | rfl <;>
      (simp only [Page.block, Region.Disjoint]; decide)
  · intro p1 h1 p2 h2 hne
    simp only [geom, heapW, page, List.mem_cons, List.not_mem_nil, or_false] at h1 h2
    subst h1 h2; exact absurd rfl hne
  · intro p h b hb
    simp only [geom, heapW, page, List.mem_cons, List.not_mem_nil, or_false] at h
    subst h; simp at hb

theorem relW : heapW.Related M := by
  refine {
    footprintCells := rfl
    footprint := footRel
    cells := ?_
    roots := ?_
    unpagedPersistent := ?_ }
  · intro cell h
    simp only [heapW, geom, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl <;>
      exact ⟨(by simp only [SArray.Cell.object, LiveObject.WellFormed]; decide), (by decide),
        (by simp only [SArray.Cell.HeaderRelated, target, other]; decide +kernel),
        (by simp only [SArray.Cell.MetadataRelated, target, other]; decide +kernel),
        (by
          simp only [SArray.Cell.PayloadRelated, target, other, spec, byteArraySpec]
          decide +kernel),
        (by simp only [SArray.Cell.CountsRelated, target, other]; decide +kernel)⟩
  · intro root h
    simp only [heapW, geom, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl
    · exact ⟨target, List.mem_cons_self, rfl, by decide +kernel, .inl rfl⟩
    · exact ⟨other, List.mem_cons_of_mem _ List.mem_cons_self, rfl, by decide +kernel, .inl rfl⟩
    · exact ⟨other, List.mem_cons_of_mem _ List.mem_cons_self, rfl, by decide +kernel, .inr rfl⟩
  · intro cell h hp
    simp only [heapW, geom, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl <;> cases hp

theorem entryW : Entry heapW target [other] owner [ownO, borO] [v0, v1] M SP := by
  refine ⟨relW, rfl, rfl, rfl, rfl, rfl, rfl, byteArraySpec_isByteArray _ _ _, ?_, ?_, ?_⟩
  · intro root h reg hl
    simp only [heapW, geom, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl <;> (cases hl; decide)
  · exact ⟨stackR, List.mem_cons_of_mem _ List.mem_cons_self, rfl,
      by simp only [Region.Contains]; decide⟩
  · intro root h a hl
    simp only [heapW, geom, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl <;> cases hl

theorem exclW : target.Exclusive heapW.geometry.roots := ⟨⟨_, rfl⟩, by decide, by decide⟩

theorem fastW : FastX heapW target [other] owner [ownO, borO] [v0, v1] M SP :=
  ⟨entryW, by decide, by decide +kernel⟩

/-- The trace entry data, at the nonzero load base `0xaaaad5a40000` (D2440). -/
def eW : Ent := ⟨gpr, SP, 1#32, 2#64, 8#64, fun x => some (mem x), 0xaaaad5a40000#64⟩

theorem okW : eW.Ok where
  rc1 := rfl
  room := by decide
  spAl := by decide
  spLo := by decide
  aAl := by decide +kernel
  aLo := by decide +kernel
  disjSO := by decide +kernel
  disjCS := by decide +kernel
  disjCO := by decide +kernel
  vRc := by decide +kernel
  vN := by decide +kernel
  vC := by decide +kernel
  hb := by unfold CertiFFI.Card.Rules.Release.Export.KitPie.Aligned; decide
  hl := by unfold CertiFFI.Card.Rules.Release.Export.KitPie.LowImage; decide

theorem lowW : LowVAs (bytesOf heapW.geometry) := by
  intro x hx
  apply CertiFFI.Card.Rules.Release.Export.KitMem.Untagged.of_lt
  rcases hx with ⟨c, hc, hr⟩ | ⟨p, hp, hr | ⟨b, hb, hr⟩⟩ | ⟨r, hr', hr⟩
  · simp only [heapW, geom, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl <;> exact Nat.lt_of_lt_of_le hr.2 (by decide)
  · simp only [heapW, geom, List.mem_cons, List.not_mem_nil, or_false] at hp
    subst hp; exact Nat.lt_of_lt_of_le hr.2 (by decide)
  · simp only [heapW, geom, List.mem_cons, List.not_mem_nil, or_false] at hp
    subst hp
    simp only [page, List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl <;> exact Nat.lt_of_lt_of_le hr.2 (by decide)
  · simp only [heapW, geom, List.mem_cons, List.not_mem_nil, or_false] at hr'
    rcases hr' with rfl | rfl <;> exact Nat.lt_of_lt_of_le hr.2 (by decide)

/-- **The push heap pre is satisfiable, and its post is reached** (reviewer A'). -/
theorem heapWit : ∃ (heap : BHeap) (target : BCell) (rest : List BCell) (owner : Root)
    (tail : List Root) (value : List (BitVec 8)) (m : ByteMap) (e : Ent),
    e.Ok ∧ LowVAs (bytesOf heap.geometry) ∧
    (∀ x, bytesOf heap.geometry x → e.V x = some (m x)) ∧
    FastX heap target rest owner tail value (Mach.mk m e.g0) e.sp ∧
    target.Exclusive heap.geometry.roots ∧ rest ≠ [] ∧
    (∃ r, r ∈ tail ∧ r.mode = .borrowed ∧ ∃ c, c ∈ rest ∧ r.value = .object c.id) ∧
    ∃ (heap' : BHeap) (cell : BCell), heap'.Related (Mach.mk (e.mAt m) (e.gAt 19)) ∧
      cell ∈ heap'.cells ∧ cell.base = e.a ∧ cell.phase = .live (value ++ [Ent.le e.g0[1] 0]) ∧
      cell.Exclusive heap'.geometry.roots ∧ (∀ c, c ∈ rest → c ∈ heap'.cells) ∧
      (∀ r, r ∈ tail → r ∈ heap'.geometry.roots) := by
  obtain ⟨heap', cell, -, -, -, rel', cm, cb, cp, -, cx, hrest, htail⟩ :=
    pushed_core eW okW heapW target [other] owner [ownO, borO] [v0, v1] mem (fun _ _ => rfl)
      entryW exclW
  exact ⟨heapW, target, [other], owner, [ownO, borO], [v0, v1], mem, eW, okW, lowW,
    fun _ _ => rfl, fastW, exclW, by simp,
    ⟨borO, by simp, rfl, other, List.mem_cons_self, rfl⟩,
    heap', cell, rel', cm, cb, cp, cx, hrest, htail⟩

end CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.Push.HeapWit
