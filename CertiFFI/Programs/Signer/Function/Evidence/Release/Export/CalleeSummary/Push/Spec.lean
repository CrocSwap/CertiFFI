/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Rules.Release.Export.CalleeSummary.Defs
public import CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.HeapAt
public import CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Rep.SArrayByteArray
/-!
# `Release.Export.CalleeSummary.Push.Spec`: what `lean_byte_array_push` means (D2309 Ph3)

The entry facts of a push call (`Entry`, ported from lean-runtime cfc6ef4c
`SArray/Linux/PublicPushEntry.Entry` without its LNSym machine facts: image, error flag and SP
alignment become IsaWitness site facts), the fast-path guard (`Fast`: spare capacity and an
exclusive target), and the post shared by every path (`Pushed`: the result `X0` is an exclusive
live ByteArray holding `value ++ [byte]`, in a heap related at the return state).

Slow paths are NAMED OPEN obligations (`OpenNoRoom`, `OpenShared`): the same post from the entry
facts with the fast-path guard replaced by its failure. They are never hypotheses.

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

namespace CertiFFI.Programs.Signer.Function.Evidence.Release.Export.CalleeSummary.Push
open IsaWitness.Release IsaWitness.Release.Export CertiFFI.Card.Rules.Release.Export
set_option autoImplicit false

/-- ByteArray heaps and cells. -/
abbrev BHeap := Rep.SArray.Heap (List (BitVec 8))
abbrev BCell := Rep.SArray.Cell (List (BitVec 8))

/-- The bytes a heap relation reads: object extents, allocator pages (metadata and blocks) and
private regions (stack, TLS, allocator). -/
def bytesOf (h : Rep.Heap Unit) (x : BitVec 64) : Prop :=
  (∃ c ∈ h.cells, InRegion c.base c.spec.request.usableBytes x) ∨
  (∃ p ∈ h.pages, InRegion p.base p.metadataBytes x ∨ ∃ b ∈ p.blocks, InRegion b p.usableBytes x) ∨
  (∃ r ∈ h.privateRegions, InRegion r.region.base r.region.bytes x)

/-- `bytesOf` for a heap of any value type. -/
def bytesOf' {α : Type} (h : Rep.Heap α) (x : BitVec 64) : Prop :=
  (∃ c ∈ h.cells, InRegion c.base c.spec.request.usableBytes x) ∨
  (∃ p ∈ h.pages, InRegion p.base p.metadataBytes x ∨ ∃ b ∈ p.blocks, InRegion b p.usableBytes x) ∨
  (∃ r ∈ h.privateRegions, InRegion r.region.base r.region.bytes x)

/-- The push entry facts shared by every path (lean-runtime `PublicPush.Entry` minus `room`,
`exclusive` and the LNSym machine facts). `sp` is the entry SP; the callee frame is
`[sp - 32, sp)`. -/
def Entry (heap : BHeap) (target : BCell) (rest : List BCell) (owner : Root)
    (tail : List Root) (value : List (BitVec 8)) (M : Mach) (sp : BitVec 64) : Prop :=
  -- related
  (heap.Related M) ∧
  -- cells
  (heap.cells = target :: rest) ∧
  -- roots
  (heap.geometry.roots = owner :: tail) ∧
  -- owned
  (owner.mode = .owned) ∧
  -- reference
  (owner.value = .object target.id) ∧
  -- location
  (owner.location = .register ⟨0, by decide⟩) ∧
  -- live
  (target.phase = .live value) ∧
  -- byteArray
  (target.spec.IsByteArray) ∧
  -- scratch
  (∀ root, root ∈ heap.geometry.roots → ∀ reg, root.location = .register reg →
    reg.val ≠ 8 ∧ reg.val ≠ 9 ∧ reg.val ≠ 19 ∧ reg.val ≠ 29 ∧ reg.val ≠ 30) ∧
  -- stack
  (∃ region, region ∈ heap.geometry.privateRegions ∧ region.kind = .stack ∧
    region.region.Contains ⟨sp - 32#64, 32⟩) ∧
  -- slots
  (∀ root, root ∈ heap.geometry.roots → ∀ address, root.location = .slot address →
    (Region.mk address 8).Disjoint ⟨sp - 32#64, 32⟩)

/-- A path guard over the entry data. -/
abbrev Guard := BHeap → BCell → List BCell → Root → List Root → List (BitVec 8) → Mach →
  BitVec 64 → Prop

/-- The fast path: spare capacity and an exclusive target. -/
def Fast : Guard := fun heap target rest owner tail value M sp =>
  Entry heap target rest owner tail value M sp ∧ target.size < target.spec.capacity ∧
    target.Exclusive heap.geometry.roots

/-- Slow path: no spare capacity (growth). -/
def NoRoom : Guard := fun heap target rest owner tail value M sp =>
  Entry heap target rest owner tail value M sp ∧ target.spec.capacity ≤ target.size

/-- Slow path: the target is not exclusive (shared, persistent, or borrowed: copy). -/
def Shared : Guard := fun heap target rest owner tail value M sp =>
  Entry heap target rest owner tail value M sp ∧ ¬ target.Exclusive heap.geometry.roots

/-- The pushed byte: the low byte of `W1`. -/
def byte (s : State) : BitVec 8 := (s.regs.gpr[1]).truncate 8

/-- A state's push entry under guard `G`: some heap, mirrored on its bytes, meets `G`.
Tag scope (D2473): every heap byte VA is `KitMem.Untagged` (`LowVAs`); caller pointers with a
nonzero TBI tag are out of scope. -/
def PreAt (G : Guard) (s : State) : Prop :=
  ∃ (heap : BHeap) (target : BCell) (rest : List BCell) (owner : Root) (tail : List Root)
    (value : List (BitVec 8)) (m : ByteMap),
    LowVAs (bytesOf heap.geometry) ∧ Mirrors s m (bytesOf heap.geometry) ∧
      G heap target rest owner tail value (machOf s m) s.regs.SP_EL0

/-- **The push post** (every path): for every entry reading of `s`, some heap related at `t`
(mirrored on its bytes) holds the result `X0` as an exclusive live ByteArray with
`value ++ [byte s]`, and keeps every other cell (`rest`) and every caller root (`tail`).
Tag scope (D2473): every heap byte VA is `KitMem.Untagged` (`LowVAs`); caller pointers with a
nonzero TBI tag are out of scope. -/
def Pushed (s t : State) : Prop :=
  ∀ (heap : BHeap) (target : BCell) (rest : List BCell) (owner : Root) (tail : List Root)
    (value : List (BitVec 8)) (m : ByteMap),
    Mirrors s m (bytesOf heap.geometry) →
    Entry heap target rest owner tail value (machOf s m) s.regs.SP_EL0 →
    ∃ (heap' : BHeap) (cell : BCell) (m' : ByteMap),
      LowVAs (bytesOf heap'.geometry) ∧ Mirrors t m' (bytesOf heap'.geometry) ∧
      heap'.Related (machOf t m') ∧ cell ∈ heap'.cells ∧ t.regs.gpr[0] = cell.base ∧
      cell.phase = .live (value ++ [byte s]) ∧ cell.spec.IsByteArray ∧
      cell.Exclusive heap'.geometry.roots ∧
      (∀ c, c ∈ rest → c ∈ heap'.cells) ∧ (∀ r, r ∈ tail → r ∈ heap'.geometry.roots)

section Open
variable {Q : ∀ {α : Type}, State → Call α → Prop} {V : Prog → Prop}
  (I : IsaWitness.Forms.Api.Instance Q V) (hI : I.data = IsaWitness.Forms.Export.data)
  [IsaWitness.Forms.Export.Inventory.MissingSysValid Q V]
  (real : Type) [SailReal real] [SailReal.Laws real] (inv : InventoryWitnesses)

/-- **OPEN (push, no room)**: the growth path returns with `Pushed`. Never a hypothesis. -/
def OpenNoRoom (C : Summary) : Prop := Open I hI real inv C (PreAt NoRoom) Pushed

/-- **OPEN (push, shared)**: the copy path for a non-exclusive target returns with `Pushed`.
Never a hypothesis. -/
def OpenShared (C : Summary) : Prop := Open I hI real inv C (PreAt Shared) Pushed

end Open
end CertiFFI.Programs.Signer.Function.Evidence.Release.Export.CalleeSummary.Push
