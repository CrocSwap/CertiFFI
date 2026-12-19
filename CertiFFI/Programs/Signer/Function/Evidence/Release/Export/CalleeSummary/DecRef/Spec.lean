/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Evidence.Release.Export.CalleeSummary.Alloc.Spec
/-!
# `Release.Export.CalleeSummary.DecRef.Spec`: what `lean_dec_ref_cold` on RC1 means (D2309)

Entry facts of the cold release of a uniquely owned scalar-constructor object (`Entry`, ported
from lean-runtime cfc6ef4c `RC/Linux/ColdEntry.Entry` without its LNSym machine facts; the
`mi_free` page lookup reads through the explicit page-map slot `mapSlot`, whose address is a
link-layout constant of the image), the fast guard (`Local`: the page belongs to this thread and
keeps another allocated block, so the block goes to the page's local free list without
retirement), and the post (`Released`: the heap without the target and its owner root, with the
block at the head of the page's local free list, related at the return state).

The historical signer's `lean_dec_ref_cold` and `mi_free` equal
lean-runtime's certified words except link-layout words (the two atomic-helper calls and the
`mi_free` call in `lean_dec_ref_cold`; the `adrp` and map-load immediate in `mi_free`).

Slow paths are NAMED OPEN obligations: `OpenRetire` (the last block of a page: `_mi_page_retire`)
and `OpenRemote` (a page owned by another thread: `mi_free_generic_mt` / `mi_free_block_mt`).
Shared (multi-threaded, atomic) counts, managed children and big naturals are outside the ported
single-threaded scalar heap model, so no entry reading of this spec reaches them.

**Tag scope (D2473).** Every heap byte VA in the pre and post is `KitMem.Untagged` (`LowVAs`:
below `2 ^ 55`, zero TBI tag), and so are the frame record and the return word (`Ok`, `RetOk`).
Tagged caller pointers are outside this spec. The memory frame (`Defs.MemFrame`) is modulo the
TBI tag: a tagged twin of a written byte may change. The store premise `WriteNoAlias` reads its
footprint modulo the tag, so a tagged twin no longer refutes it under `TBI0 = 1` (its exact
form, `WriteNoAliasX`, is refuted: the D2157 contrast).
-/
@[expose] public section
open IsaWitness.Std IsaWitness.ModelIface.Model IsaWitness.Std.Cycle
open CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary
open CertiFFI.Card.Rules.Release.Export.CalleeSummary CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Rep

namespace CertiFFI.Programs.Signer.Function.Evidence.Release.Export.CalleeSummary.DecRef
open IsaWitness.Release IsaWitness.Release.Export
set_option autoImplicit false

/-- `mi_free`'s page lookup for the object in `X0` (lean-runtime `Free.Linux.EntryPrefix`). -/
def object (M : Mach) : BitVec 64 := M.gpr.get ⟨0, by decide⟩
def mapPointer (M : Mach) (mapSlot : BitVec 64) : BitVec 64 := readLE M.mem mapSlot 8
def segmentOffset (M : Mach) : BitVec 64 := (object M >>> 26) &&& 0x3ffffffff8#64
def pageIndex (M : Mach) : BitVec 64 := (object M >>> 16) &&& 0x1fff#64
def segmentSlot (M : Mach) (mapSlot : BitVec 64) : BitVec 64 :=
  mapPointer M mapSlot + segmentOffset M
def segmentPointer (M : Mach) (mapSlot : BitVec 64) : BitVec 64 :=
  readLE M.mem (segmentSlot M mapSlot) 8
def pageSlot (M : Mach) (mapSlot : BitVec 64) : BitVec 64 :=
  segmentPointer M mapSlot + (pageIndex M <<< 3)
def selectedPage (M : Mach) (mapSlot : BitVec 64) : BitVec 64 :=
  readLE M.mem (pageSlot M mapSlot) 8

/-- The cold-release entry facts shared by every path (lean-runtime `ColdScalar.Entry` minus
`remaining`, the owner-thread check and the LNSym machine facts). `sp` is the entry SP (frame
`[sp - 64, sp)`). -/
def Entry {α : Type} (heap : Rep.Heap α) (pg : Page) (restPages : List Page)
    (target : Cell α) (restCells : List (Cell α)) (value : α) (owner : Root) (tail : List Root)
    (M : Mach) (sp mapSlot : BitVec 64) : Prop :=
  -- related
  (heap.Related M) ∧
  -- pages
  (heap.pages = pg :: restPages) ∧
  -- cells
  (heap.cells = target :: restCells) ∧
  -- onPage
  (target.page = some pg.id) ∧
  -- live
  (target.phase = .live value) ∧
  -- unique
  (credits heap.roots .owned target.id = 1) ∧
  -- noBorrows
  (credits heap.roots .borrowed target.id = 0) ∧
  -- roots
  (heap.roots = owner :: tail) ∧
  -- owned
  (owner.mode = .owned) ∧
  -- reference
  (owner.value = .object target.id) ∧
  -- ticket
  (owner.location = .register ⟨0, by decide⟩) ∧
  -- stack
  (∃ region, region ∈ heap.privateRegions ∧ region.kind = .stack ∧
    region.region.Contains ⟨sp - 64#64, 64⟩) ∧
  -- tailStack
  (∀ root, root ∈ tail → ∃ address, root.location = .slot address) ∧
  -- slotsAway
  (∀ root, root ∈ tail → ∀ address, root.location = .slot address →
    (Region.mk address 8).Disjoint ⟨sp - 64#64, 64⟩) ∧
  -- selected
  (selectedPage M mapSlot = pg.base) ∧
  -- nonzero
  (pg.base ≠ 0#64) ∧
  -- mapRead
  (∃ region, region ∈ heap.privateRegions ∧ region.kind = .other ∧
    region.region.Contains ⟨mapSlot, 8⟩) ∧
  -- segmentRead
  (∃ region, region ∈ heap.privateRegions ∧ region.kind = .other ∧
    region.region.Contains ⟨segmentSlot M mapSlot, 8⟩) ∧
  -- pageRead
  (∃ region, region ∈ heap.privateRegions ∧ region.kind = .other ∧
    region.region.Contains ⟨pageSlot M mapSlot, 8⟩)

/-- A cold-release path guard. -/
abbrev Guard (α : Type) := Rep.Heap α → Page → List Page → Cell α → List (Cell α) → α → Root →
  List Root → Mach → BitVec 64 → BitVec 64 → BitVec 64 → Prop

/-- The fast path: this thread owns the page and the page keeps another allocated block. -/
def Local (α : Type) : Guard α :=
  fun heap pg restPages target restCells value owner tail M sp mapSlot tls =>
    Entry heap pg restPages target restCells value owner tail M sp mapSlot ∧
      readLE M.mem pg.base 8 = tls ∧ 0 < (pg.allocated restCells).length

/-- Slow path: the last allocated block of a local page (page retirement). -/
def Retire (α : Type) : Guard α :=
  fun heap pg restPages target restCells value owner tail M sp mapSlot tls =>
    Entry heap pg restPages target restCells value owner tail M sp mapSlot ∧
      readLE M.mem pg.base 8 = tls ∧ (pg.allocated restCells).length = 0

/-- Slow path: a page owned by another thread (multi-threaded free). -/
def Remote (α : Type) : Guard α :=
  fun heap pg restPages target restCells value owner tail M sp mapSlot tls =>
    Entry heap pg restPages target restCells value owner tail M sp mapSlot ∧
      readLE M.mem pg.base 8 ≠ tls

/-- The heap after the release: the target and its owner root are gone, and the block heads the
page's local free list (lean-runtime `freedHeap`, i.e. `freeLocalHead ∘ disposedHeap`). -/
def freed {α : Type} (heap : Rep.Heap α) (pg : Page) (restPages : List Page) (target : Cell α)
    (restCells : List (Cell α)) (tail : List Root) : Rep.Heap α :=
  { heap with
    cells := restCells
    roots := tail
    pages := { pg with localFree := target.base :: pg.localFree } :: restPages }

/-- A state's cold-release entry for value type `α` under guard `G`, with page-map slot
`mapSlot`.
Tag scope (D2473): every heap byte VA is `KitMem.Untagged` (`LowVAs`); caller pointers with a
nonzero TBI tag are out of scope. -/
def PreAt (α : Type) (mapSlot : BitVec 64) (G : Guard α) (s : State) : Prop :=
  ∃ (heap : Rep.Heap α) (pg : Page) (restPages : List Page) (target : Cell α)
    (restCells : List (Cell α)) (value : α) (owner : Root) (tail : List Root) (m : ByteMap),
    LowVAs (Push.bytesOf' heap) ∧ Mirrors s m (Push.bytesOf' heap) ∧
      G heap pg restPages target restCells value owner tail (machOf s m) s.regs.SP_EL0 mapSlot
        (Alloc.tpidr s)

/-- **The release post** (fast path): for every entry reading of `s`, `freed heap …` is related
at `t`, mirrored on its bytes. -/
def Released (α : Type) (mapSlot : BitVec 64) (s t : State) : Prop :=
  ∀ (heap : Rep.Heap α) (pg : Page) (restPages : List Page) (target : Cell α)
    (restCells : List (Cell α)) (value : α) (owner : Root) (tail : List Root) (m : ByteMap),
    Mirrors s m (Push.bytesOf' heap) →
    Entry heap pg restPages target restCells value owner tail (machOf s m) s.regs.SP_EL0 mapSlot →
    ∃ m' : ByteMap, Mirrors t m' (Push.bytesOf' heap) ∧
      (freed heap pg restPages target restCells tail).Related (machOf t m')

/-- **The release post for slow paths**: some heap without the target and its owner root is
related at `t` (the allocator's own page state may differ). -/
def ReleasedAny (α : Type) (mapSlot : BitVec 64) (s t : State) : Prop :=
  ∀ (heap : Rep.Heap α) (pg : Page) (restPages : List Page) (target : Cell α)
    (restCells : List (Cell α)) (value : α) (owner : Root) (tail : List Root) (m : ByteMap),
    Mirrors s m (Push.bytesOf' heap) →
    Entry heap pg restPages target restCells value owner tail (machOf s m) s.regs.SP_EL0 mapSlot →
    ∃ (heap' : Rep.Heap α) (m' : ByteMap), Mirrors t m' (Push.bytesOf' heap') ∧
      heap'.Related (machOf t m') ∧ heap'.cells = restCells ∧ heap'.roots = tail

section Open
variable {Q : ∀ {α : Type}, State → Call α → Prop} {V : Prog → Prop}
  (I : IsaWitness.Forms.Api.Instance Q V) (hI : I.data = IsaWitness.Forms.Export.data)
  [IsaWitness.Forms.Export.Inventory.MissingSysValid Q V]
  (real : Type) [SailReal real] [SailReal.Laws real] (inv : InventoryWitnesses)

/-- **OPEN (dec_ref_cold, retire)**: releasing the last block of a local page returns with
`ReleasedAny`. Never a hypothesis. -/
def OpenRetire (α : Type) (mapSlot : BitVec 64) (C : Summary) : Prop :=
  Open I hI real inv C (PreAt α mapSlot (Retire α)) (ReleasedAny α mapSlot)

/-- **OPEN (dec_ref_cold, remote)**: releasing a block of another thread's page returns with
`ReleasedAny`. Never a hypothesis. -/
def OpenRemote (α : Type) (mapSlot : BitVec 64) (C : Summary) : Prop :=
  Open I hI real inv C (PreAt α mapSlot (Remote α)) (ReleasedAny α mapSlot)

end Open
end CertiFFI.Programs.Signer.Function.Evidence.Release.Export.CalleeSummary.DecRef
