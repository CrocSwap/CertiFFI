/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Runtime.EntryCard.Defs
public import CertiFFI.Programs.Signer.Function.Card.IsCanonical.ContractRepack
public import CertiFFI.Card.Rules.Release.Export.KitMemDefs
public import CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Step.CodeImageDefs
public import CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Step.MrsDefs

/-! D2707–D2712. IsCanonical's function-entry contract XI. Every component
is a fixed definition over the entry state. A caller chooses the entry data
`e` and nothing else. The allocator words `IscRt` are read from that state. -/
@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Runtime.EntryCard
open OSWitness.Standard OSWitness.Linux OSWitness.Contract OSWitness.Machine OSWitness.Deploy
open CertiFFI.Programs.Signer.Function.Card.LessThanBit
open CertiFFI.Programs.Signer.Function.Card.IsCanonical
open CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary
open CertiFFI.Card.Rules.Release.Export (KitMem.WriteNoAlias)
open CertiFFI.Card.OS.Standard (abiView)
open IsaWitness.Std (State)
open IsaWitness.Std.Cycle (seeReset)
open IsaWitness.Std.UserView
open IsaWitness.Release.Export.ReadReadyView (NormalLeaf)
set_option autoImplicit false

/-- A byte range: first address and length. -/
abbrev Span := VA × Nat

/-- Two ranges share no address, as numbers (no wrap is assumed elsewhere). -/
def Apart (x y : Span) : Prop := x.1.toNat + x.2 ≤ y.1.toNat ∨ y.1.toNat + y.2 ≤ x.1.toNat

instance (x y : Span) : Decidable (Apart x y) := by unfold Apart; infer_instance

/-- The allocator words the call reads at entry. -/
structure IscRt where
  /-- `TPIDR_EL0`. -/
  tls : VA
  /-- The thread's counter `[tls + 32]` and heap `[tls + 40]`. -/
  cnt : VA
  heap : VA
  /-- The heap's page for the 40-byte request, `[heap + 40 + 280]`. -/
  pg : VA
  /-- The page's free list head `[pg + 8]` and its link `[blk]`. -/
  blk : VA
  nxt : VA
  /-- The word at `[pg + 16]`. Its low half is the page's `used` count. -/
  count : VA
  /-- The page's local free list head `[pg + 24]`. -/
  freed : VA
  /-- The two page-map levels of `blk`. -/
  l1 : VA
  l2 : VA

namespace IscRt
variable (a : IscRt)

def slot : VA := a.heap + 40#64 + 280#64
def used : BitVec 32 := a.count.setWidth 32
def l1Slot : VA := a.l1 + ((a.blk >>> 26) &&& 0x3ffffffff8#64)
def l2Slot : VA := a.l2 + (((a.blk >>> 16) &&& 0x1fff#64) <<< 3)

/-- Every byte the call may store to: the stack reserve, the thread counter,
the 40-byte block, and the page's head, count and local free words. -/
def stores (sp0 : VA) : List Span :=
  [(sp0 - BitVec.ofNat 64 iscDepth, iscDepth), (a.tls + 32#64, 8), (a.blk, 40), (a.pg + 8#64, 24)]

/-- The words and objects the call loads and never stores to. -/
def words (r : LaunchRecord) (pa : VA) : List Span :=
  [(pa, 72), (a.tls + 40#64, 8), (a.slot, 8), (a.pg, 8),
    (r.base + BitVec.ofNat 64 Facts.miPageMapOff, 8), (a.l1Slot, 8), (a.l2Slot, 8),
    (Seal.addr r Facts.got.dataSlot, 8), (Seal.addr r Facts.dataSlot, 8),
    (Seal.addr r Facts.dataSlot.value, 40)]

end IscRt

/-- What the call must leave alone besides `IscRt.words`: the three load
segments, the four bytes at the return address, the caller's stack from the
entry SP up, and the kernel-read rseq words (`rseq_cs` and `flags`). -/
def iscKept (r : LaunchRecord) (e : IscE Scalar) : List Span :=
  [(Seal.addr r Facts.load0Vaddr, Facts.load0Filesz), (Seal.addr r Facts.load1Vaddr, Facts.load1Filesz),
    (Seal.addr r Facts.load2Vaddr, Facts.load2Memsz), (e.ret, 4),
    (e.sp0, r.stackHi.toNat - e.sp0.toNat), (r.rseqArea + 8#64, 12)]

/-- The functions the call enters: the small-object allocation, the
comparator, the object free and the page free it tail-calls. -/
def iscCallees (r : LaunchRecord) : List Span :=
  [(Seal.addr r Facts.allocSmallCoreOff, Facts.allocSmallCoreSize),
    (Seal.addr r Facts.lessThanBitOff, Facts.lessThanBitSize),
    (Seal.addr r Facts.freeObjectFnOff, Facts.freeObjectFnSize),
    (Seal.addr r Facts.miFreeOff, Facts.miFreeSize)]

/-- Warm thread-local allocator profile for the call's one 40-byte request,
as machine words of the entry state. The selected page is owned by this
thread, its free list is nonempty (direct pop), its `used` count is at
least one (so the later local free does not retire it; no fact about any
live object is claimed), and the page map sends the block back to the page. Every store byte is EL0-writable and aliases nothing; every store range
is apart from every other store range and from everything only read, and
lies in the caller's working set. -/
structure Warm (a : IscRt) (r : LaunchRecord) (e : IscE Scalar) (s : State) : Prop where
  thread : ArmFull.Register.TPIDR_EL0.get (seeReset s).regs = a.tls
  trap : Step.FgtTpidrOff (seeReset s).regs
  counter : Seal.WordAt s (a.tls + 32#64) a.cnt
  heap : Seal.WordAt s (a.tls + 40#64) a.heap
  selected : Seal.WordAt s a.slot a.pg
  owner : Seal.WordAt s a.pg a.tls
  head : Seal.WordAt s (a.pg + 8#64) a.blk
  page : a.pg ≠ 0#64
  warm : a.blk ≠ 0#64
  next : Seal.WordAt s a.blk a.nxt
  count : Seal.WordAt s (a.pg + 16#64) a.count
  occupied : 1 ≤ a.used.toNat ∧ a.used.toNat < 2^31
  freed : Seal.WordAt s (a.pg + 24#64) a.freed
  root : Seal.WordAt s (r.base + BitVec.ofNat 64 Facts.miPageMapOff) a.l1
  level1 : Seal.WordAt s a.l1Slot a.l2
  level2 : Seal.WordAt s a.l2Slot a.pg
  aligned : ∀ x ∈ a.stores e.sp0 ++ a.words r e.pa, x.1.toNat % 8 = 0
  bound : ∀ x ∈ a.stores e.sp0 ++ a.words r e.pa ++ iscKept r e, x.1.toNat + x.2 ≤ 2^55
  reserve : iscDepth ≤ e.sp0.toNat
  low : a.tls.toNat + 48 ≤ 2^55 ∧ a.heap.toNat + 328 ≤ 2^55 ∧ a.pg.toNat + 32 ≤ 2^55
  apart : (a.stores e.sp0).Pairwise Apart ∧
    ∀ x ∈ a.stores e.sp0, ∀ y ∈ a.words r e.pa ++ iscKept r e, Apart x y
  alias : ∀ x ∈ a.stores e.sp0, ∀ i < x.2,
    KitMem.WriteNoAlias (seeReset s) (x.1 + BitVec.ofNat 64 i) 1
  writable : ∀ x ∈ a.stores e.sp0, ∀ i < x.2,
    (IsaWitness.Std.Translate.el0Write? (seeReset s) (x.1 + BitVec.ofNat 64 i)).isSome
  normal : ∀ x ∈ a.stores e.sp0 ++ a.words r e.pa, ∀ i < x.2,
    NormalLeaf (seeReset s) (x.1 + BitVec.ofNat 64 i)
  covered : ∀ x ∈ a.stores e.sp0 ++ a.words r e.pa, ∀ i < x.2,
    SignerFootprint r (x.1 + BitVec.ofNat 64 i)

def Runtime (r : LaunchRecord) (e : IscE Scalar) (s : State) : Prop := ∃ a : IscRt, Warm a r e s

/-- The pinned image at entry: the file's read-only data, its text as a
fetchable code image with backed walks, and the relocated slots that lead
to the modulus object. -/
structure ImageAt (r : LaunchRecord) (s : State) : Prop where
  readOnly : ∀ j < Facts.load0Filesz, ∃ b, hexByteAt SignerImage.seg0 j = some b ∧
    userMem s (Seal.addr r (Facts.load0Vaddr + j)) = some b
  text : Step.CodeImg (seeReset s) (Seal.addr r Facts.load1Vaddr) Facts.load1Filesz
    (fun j => (hexByteAt SignerImage.seg1 j).getD 0)
  got : Seal.WordAt s (Seal.addr r Facts.got.dataSlot) (Seal.addr r Facts.dataSlot)
  slot : Seal.WordAt s (Seal.addr r Facts.dataSlot) (Seal.addr r Facts.dataSlot.value)
  bound : r.base.toNat + Facts.load2Vaddr + Facts.load2Memsz ≤ 2^55
  aligned : r.base.toNat % 4096 = 0

/-- System facts the callees' entries need beyond `EntryS`. -/
structure Quiet (s : State) : Prop where
  btype : s.regs.PSTATE.BTYPE = 0#2
  absent : IsaWitness.Std.featureAt s.regs .FEAT_NV2 = false ∧ IsaWitness.Std.featureAt s.regs .FEAT_GCS = false ∧
    IsaWitness.Std.featureAt s.regs .FEAT_PMUv3_ICNTR = false
  ls64 : IsaWitness.Std.featureAt (seeReset s).regs .FEAT_LS64 = false
  tlb : ArmFull.Register.__tlb_enabled.get s.regs = false
  a64 : s.regs.«__ThisInstrEnc» ≠ .__T16

structure XI (r : LaunchRecord) (e : IscE Scalar) (k : LinuxK) (s : State) : Prop where
  env : Environment r (SignerFootprint r) k s
  footprint : ∀ v, iscFv r e.pa e.sp0 v → SignerFootprint r v
  link : e.ret.toNat % 4 = 0
  outside : ∀ x ∈ iscCallees r, ∀ j < x.2, e.ret ≠ x.1 + BitVec.ofNat 64 j
  entry : iscEntry iscLimbs (r.base + isCanonicalOff) e (userSide s)
  system : iscSysW (r.base + isCanonicalOff) e s
  quiet : Quiet s
  stack : r.stackLo.toNat + iscDepth ≤ e.sp0.toNat ∧ e.sp0.toNat ≤ r.stackHi.toNat
  image : ImageAt r s
  runtime : Runtime r e s

def IscEntryWitness : Prop := ∃ r e k s, XI r e k s

end CertiFFI.Programs.Signer.Runtime.EntryCard
end
