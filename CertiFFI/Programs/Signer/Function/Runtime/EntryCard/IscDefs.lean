/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Runtime.EntryCard.Defs
public import CertiFFI.Programs.Signer.Function.Card.IsCanonical.ContractRepack
public import CertiFFI.Programs.Signer.Function.Evidence.Release.Export.CalleeSummary.Alloc.Spec

/-! D2707–D2710. IsCanonical's function-entry contract XI. Every component
is a fixed definition. A caller chooses the entry data `e` and nothing else. -/
@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Runtime.EntryCard
open OSWitness.Standard OSWitness.Linux OSWitness.Contract OSWitness.Machine OSWitness.Deploy
open CertiFFI.Programs.Signer.Function.Card.LessThanBit
open CertiFFI.Programs.Signer.Function.Card.IsCanonical
open CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary
open CertiFFI.Programs.Signer.Function.Evidence.Release.Export.CalleeSummary
open CertiFFI.Card.OS.Standard (abiView)
open IsaWitness.Std (State)
open IsaWitness.Std.UserView
set_option autoImplicit false

/-- The stack bytes the call may write: `iscDepth` bytes below the entry SP. -/
def iscScratch (sp0 : VA) : Rep.Region := ⟨sp0 - BitVec.ofNat 64 iscDepth, iscDepth⟩

/-- The thread heap's page slot for the 40-byte request, read through `TPIDR_EL0`. -/
def iscSlot (s : State) (m : ByteMap) : VA :=
  Alloc.heapBase (machOf s m) (Alloc.tpidr s) + 40#64 + 0x118#64

/-- The two-level page map sends the object address `a` to the page record `pg`. -/
def PageMapped (r : LaunchRecord) (s : State) (a pg : VA) : Prop :=
  ∃ l1 l2, Seal.WordAt s (r.base + BitVec.ofNat 64 Facts.miPageMapOff) l1 ∧
    Seal.WordAt s (l1 + ((a >>> 26) &&& 0x3ffffffff8#64)) l2 ∧
    Seal.WordAt s (l2 + (((a >>> 16) &&& 0x1fff#64) <<< 3)) pg

/-- Warm thread-local allocator profile for the call's one 40-byte request,
in the heap representation the allocation and free contracts consume. The
selected page has a nonempty active list (direct pop) and already holds a
live cell (the later local free does not retire it). -/
structure Warm {α : Type} (heap : Rep.Heap α) (pg : Rep.Page) (rest : List Rep.Page)
    (spec : Rep.ScalarCtor α) (arg : Rep.Root) (callerRoots : List Rep.Root) (m : ByteMap)
    (r : LaunchRecord) (e : IscE Scalar) (s : State) : Prop where
  low : LowVAs (Push.bytesOf' heap)
  mirrors : Mirrors s m (Push.bytesOf' heap)
  related : heap.Related (machOf s m)
  pages : heap.pages = pg :: rest
  request : spec.request.layout.bytes = 40
  usable : spec.request.usableBytes = pg.usableBytes
  sizeClass : spec.request.sizeClass = pg.sizeClass
  alignment : spec.request.layout.alignment ∣ pg.alignment
  selected : readLE m (iscSlot s m) 8 = pg.base
  active : pg.active ≠ []
  occupied : 1 ≤ (pg.allocated heap.cells).length
  owner : Seal.WordAt s pg.base (Alloc.tpidr s)
  mapped : ∀ b ∈ pg.active, PageMapped r s b pg.base
  stack : ∃ region ∈ heap.privateRegions, region.kind = .stack ∧
    region.region.Contains (iscScratch e.sp0)
  thread : ∃ region ∈ heap.privateRegions, region.kind = .tls ∧
    region.region.Contains ⟨Alloc.tpidr s + 32#64, 16⟩
  lookup : ∃ region ∈ heap.privateRegions, region.kind = .other ∧
    region.region.Contains ⟨iscSlot s m, 8⟩
  roots : heap.roots = arg :: callerRoots
  argument : arg.location = .register ⟨0, by decide⟩
  held : ∀ root ∈ callerRoots, ∃ a, root.location = .slot a ∧
    (Rep.Region.mk a 8).Disjoint (iscScratch e.sp0)

def Runtime (r : LaunchRecord) (e : IscE Scalar) (s : State) : Prop :=
  ∃ (α : Type) (heap : Rep.Heap α) (pg : Rep.Page) (rest : List Rep.Page)
    (spec : Rep.ScalarCtor α) (arg : Rep.Root) (callerRoots : List Rep.Root) (m : ByteMap),
    Warm heap pg rest spec arg callerRoots m r e s

/-- The pinned image at entry: read-only data and text bytes of the file,
the text executable, and the relocated slot of the modulus object. -/
structure ImageAt (r : LaunchRecord) (s : State) : Prop where
  readOnly : ∀ j < Facts.load0Filesz, ∃ b, hexByteAt SignerImage.seg0 j = some b ∧
    userMem s (Seal.addr r (Facts.load0Vaddr + j)) = some b
  text : ∀ j < Facts.load1Filesz, ∃ b, hexByteAt SignerImage.seg1 j = some b ∧
    userMem s (Seal.addr r (Facts.load1Vaddr + j)) = some b ∧
    (IsaWitness.Std.Translate.el0FetchPA? s (Seal.addr r (Facts.load1Vaddr + j))).isSome
  slot : Seal.WordAt s (Seal.addr r Facts.dataSlot) (Seal.addr r Facts.dataSlot.value)
  bound : r.base.toNat + Facts.load2Vaddr + Facts.load2Memsz ≤ 2^55
  aligned : r.base.toNat % 4096 = 0

structure XI (r : LaunchRecord) (e : IscE Scalar) (k : LinuxK) (s : State) : Prop where
  env : Environment r (SignerFootprint r) k s
  footprint : ∀ v, iscFv r e.pa e.sp0 v → SignerFootprint r v
  scratch : ∀ v, Rep.InRegion (iscScratch e.sp0).base iscDepth v → SignerFootprint r v
  object : e.pa.toNat % 8 = 0
  link : e.ret.toNat % 4 = 0
  entry : iscEntry iscLimbs (r.base + isCanonicalOff) e (userSide s)
  system : iscSysW (r.base + isCanonicalOff) e s
  reserve : r.stackLo.toNat + iscDepth ≤ e.sp0.toNat ∧ e.sp0.toNat ≤ r.stackHi.toNat
  writable : ∀ j < iscDepth, (IsaWitness.Std.Leak.el0WritePA? s
    ((iscScratch e.sp0).base + BitVec.ofNat 64 j)).isSome
  image : ImageAt r s
  runtime : Runtime r e s

def IscEntryWitness : Prop := ∃ r e k s, XI r e k s

end CertiFFI.Programs.Signer.Runtime.EntryCard
end
