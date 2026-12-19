/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Rules.Release.Export.CalleeSummary.Defs
public import CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.HeapAt
public import CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Rep.Allocation
public import CertiFFI.Programs.Signer.Function.Evidence.Release.Export.CalleeSummary.Push.Spec
/-!
# `Release.Export.CalleeSummary.Alloc.Spec`: what `lean_alloc_small_object_core` means (D2309)

Entry facts of a small-object allocation (`Entry`, ported from lean-runtime cfc6ef4c
`Alloc/Linux/RootedWarmEntry.Entry` without its LNSym machine facts; `TPIDR_EL0` is the explicit
parameter `tls`), the warm guard (`Warm`: the selected page has a nonempty active free list), and
the post shared by every path (`Allocated`: `X0` is a fresh raw cell of the requested spec held
by a storage root, in a heap related at the return state).

The historical signer's `lean_alloc_small_object_core` is lean-runtime's 27-word warm
image except word 6, `add x8, x8, #0, lsl #12` (TLS-LE relaxation; lean-runtime has a NOP), and the
OOM call word. The slow path is a NAMED OPEN obligation: `OpenGeneric` (empty active list:
`_mi_malloc_generic`, which also covers page retirement/refill). Out-of-memory termination is
outside it: its content claims a successful return, so it also asserts that memory is available.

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

namespace CertiFFI.Programs.Signer.Function.Evidence.Release.Export.CalleeSummary.Alloc
open IsaWitness.Release IsaWitness.Release.Export CertiFFI.Card.Rules.Release.Export
set_option autoImplicit false

/-- `TPIDR_EL0` of a state (the EL0 thread pointer). -/
noncomputable def tpidr (s : State) : BitVec 64 := ArmFull.Register.TPIDR_EL0.get s.regs

/-- The requested size: `W0`. -/
def inputSize (M : Mach) : BitVec 32 := (M.gpr.get ⟨0, by decide⟩).truncate 32
/-- The size rounded to words, as the warm path computes it. -/
def roundedSize (M : Mach) : BitVec 64 :=
  (BitVec.zeroExtend 64 (inputSize M) + 7#64) &&& 0x1fffffff8#64
/-- The thread's (counter, heap) pair at `tls + 32`. -/
def threadPair (M : Mach) (tls : BitVec 64) : BitVec 128 := readLE M.mem (tls + 32#64) 16
def heapBase (M : Mach) (tls : BitVec 64) : BitVec 64 := (threadPair M tls).extractLsb' 64 64
/-- The heap's small-page slot for the rounded size. -/
def pageSlot (M : Mach) (tls : BitVec 64) : BitVec 64 :=
  heapBase M tls + roundedSize M + 0x118#64
/-- The selected page. -/
def page (M : Mach) (tls : BitVec 64) : BitVec 64 := readLE M.mem (pageSlot M tls) 8

/-- Registers the warm path keeps (callee-saved). -/
def Stable (i : Fin 31) : Prop := 19 ≤ i.val ∧ i.val ≤ 28

/-- The allocation entry facts shared by every path (lean-runtime `RootedWarmEntry.Entry` minus
`active` and the LNSym machine facts). `sp` is the entry SP (frame `[sp - 32, sp)`), `tls` is
`TPIDR_EL0`. -/
def Entry {α : Type} (heap : Rep.Heap α) (root : Root) (callerTail : List Root)
    (pg : Page) (rest : List Page) (spec : ScalarCtor α) (M : Mach) (sp tls : BitVec 64) :
    Prop :=
  -- related
  (heap.Related M) ∧
  -- roots
  (heap.roots = root :: callerTail) ∧
  -- location
  (root.location = .register ⟨19, by decide⟩) ∧
  -- pages
  (heap.pages = pg :: rest) ∧
  -- usable
  (spec.request.usableBytes = pg.usableBytes) ∧
  -- sizeClass
  (spec.request.sizeClass = pg.sizeClass) ∧
  -- alignment
  (spec.request.layout.alignment ∣ pg.alignment) ∧
  -- requested
  (inputSize M = BitVec.ofNat 32 spec.request.layout.bytes) ∧
  -- selected
  (page M tls = pg.base) ∧
  -- stack
  (∃ region, region ∈ heap.privateRegions ∧ region.kind = .stack ∧
    region.region.Contains ⟨sp - 32#64, 32⟩) ∧
  -- thread
  (∃ region, region ∈ heap.privateRegions ∧ region.kind = .tls ∧
    region.region.Contains ⟨tls + 32#64, 16⟩) ∧
  -- lookup
  (∃ region, region ∈ heap.privateRegions ∧ region.kind = .other ∧
    region.region.Contains ⟨pageSlot M tls, 8⟩) ∧
  -- surviving
  (∀ other, other ∈ callerTail → ∀ index, other.location = .register index →
    Stable index) ∧
  -- slotsAway
  (∀ other, other ∈ heap.roots → ∀ address, other.location = .slot address →
    (Region.mk address 8).Disjoint ⟨sp - 32#64, 32⟩)

/-- The warm path: the selected page's active free list is `base :: tail`. -/
def Warm {α : Type} (heap : Rep.Heap α) (root : Root) (callerTail : List Root) (pg : Page)
    (rest : List Page) (spec : ScalarCtor α) (M : Mach) (sp tls : BitVec 64) : Prop :=
  Entry heap root callerTail pg rest spec M sp tls ∧ ∃ base tail, pg.active = base :: tail

/-- Slow path: the active free list is empty (`_mi_malloc_generic`). -/
def Empty {α : Type} (heap : Rep.Heap α) (root : Root) (callerTail : List Root) (pg : Page)
    (rest : List Page) (spec : ScalarCtor α) (M : Mach) (sp tls : BitVec 64) : Prop :=
  Entry heap root callerTail pg rest spec M sp tls ∧ pg.active = []

/-- A state's allocation entry for value type `α` under guard `G`.
Tag scope (D2473): every heap byte VA is `KitMem.Untagged` (`LowVAs`); caller pointers with a
nonzero TBI tag are out of scope. -/
def PreAt (α : Type) (G : Rep.Heap α → Root → List Root → Page → List Page → ScalarCtor α →
    Mach → BitVec 64 → BitVec 64 → Prop) (s : State) : Prop :=
  ∃ (heap : Rep.Heap α) (root : Root) (callerTail : List Root) (pg : Page) (rest : List Page)
    (spec : ScalarCtor α) (m : ByteMap),
    LowVAs (Push.bytesOf' heap) ∧ Mirrors s m (Push.bytesOf' heap) ∧
      G heap root callerTail pg rest spec (machOf s m) s.regs.SP_EL0 (tpidr s)

/-- **The allocation post** (every path): for every entry reading of `s`, some heap related at
`t` holds `X0` as a fresh raw cell of the requested spec, held by a storage root in `X0`; every
entry cell and every caller root (`callerTail`) is kept.
Tag scope (D2473): every heap byte VA is `KitMem.Untagged` (`LowVAs`); caller pointers with a
nonzero TBI tag are out of scope. -/
def Allocated (α : Type) (s t : State) : Prop :=
  ∀ (heap : Rep.Heap α) (root : Root) (callerTail : List Root) (pg : Page) (rest : List Page)
    (spec : ScalarCtor α) (m : ByteMap),
    Mirrors s m (Push.bytesOf' heap) →
    Entry heap root callerTail pg rest spec (machOf s m) s.regs.SP_EL0 (tpidr s) →
    ∃ (heap' : Rep.Heap α) (cell : Cell α) (m' : ByteMap),
      LowVAs (Push.bytesOf' heap') ∧ Mirrors t m' (Push.bytesOf' heap') ∧
      heap'.Related (machOf t m') ∧ cell ∈ heap'.cells ∧ cell.id ∉ heap.cells.map Cell.id ∧
      t.regs.gpr[0] = cell.base ∧ cell.spec = spec ∧ cell.phase = .raw ∧
      (∀ c, c ∈ heap.cells → c ∈ heap'.cells) ∧ (∀ r, r ∈ callerTail → r ∈ heap'.roots)

section Open
variable {Q : ∀ {α : Type}, State → Call α → Prop} {V : Prog → Prop}
  (I : IsaWitness.Forms.Api.Instance Q V) (hI : I.data = IsaWitness.Forms.Export.data)
  [IsaWitness.Forms.Export.Inventory.MissingSysValid Q V]
  (real : Type) [SailReal real] [SailReal.Laws real] (inv : InventoryWitnesses)

/-- **OPEN (alloc, generic)**: with an empty active list, `_mi_malloc_generic` refills or
retires pages and returns with `Allocated` (this content asserts no OOM). Never a hypothesis. -/
def OpenGeneric (α : Type) (C : Summary) : Prop :=
  Open I hI real inv C (PreAt α Empty) (Allocated α)

end Open
end CertiFFI.Programs.Signer.Function.Evidence.Release.Export.CalleeSummary.Alloc
