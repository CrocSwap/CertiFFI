/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Card.PublicInverseLoop.ABIDefs

@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Function.Card.PublicInverseLoop
open CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary
open CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Rep
open CertiFFI.Programs.Signer.Function.Evidence.Release.Export.CalleeSummary
open IsaWitness.Std
set_option autoImplicit false

def covered (h : LiveHeap) (kind : PrivateKind) (addr : BitVec 64) (len : Nat) : Prop :=
  ∃ r ∈ h.privateRegions, r.kind = kind ∧ r.region.Contains ⟨addr,len⟩

def mapWord (h : LiveHeap) (addr : BitVec 64) : Prop :=
  addr.toNat % 8 = 0 ∧ addr.toNat + 8 ≤ 2^55 ∧ covered h .other addr 8

/-- The page map is checked on allocated and currently free blocks alike. -/
def mappedBlock (lb : BitVec 64) (h : LiveHeap) (m : ByteMap)
    (s : State) (p : Page) (b : BitVec 64) : Prop :=
  let slot := lb + BitVec.ofNat 64 Facts.miPageMapOff
  let M : Mach := ⟨m, s.regs.gpr.set 0 b⟩
  mapWord h slot ∧ DecRef.mapPointer M slot ≠ 0 ∧
  (DecRef.mapPointer M slot).toNat + (DecRef.segmentOffset M).toNat + 8 ≤ 2^55 ∧
  mapWord h (DecRef.segmentSlot M slot) ∧ DecRef.segmentPointer M slot ≠ 0 ∧
  (DecRef.segmentPointer M slot).toNat + 8 * (DecRef.pageIndex M).toNat + 8 ≤ 2^55 ∧
  mapWord h (DecRef.pageSlot M slot) ∧ DecRef.selectedPage M slot = p.base ∧
  b.toNat % 8 = 0

/-- A retained owner excludes retirement when a different cell is freed. -/
def reserve (h : LiveHeap) (p : Page) : Prop :=
  ∃ c ∈ h.cells, c.page = some p.id ∧ (∃ v, c.phase = .live v) ∧
    ∃ r ∈ h.roots, survivor r ∧ r.mode = .owned ∧ r.value = .object c.id

def localPages (lb : BitVec 64) (h : LiveHeap) (m : ByteMap) (s : State) : Prop :=
  ∀ p ∈ h.pages, p.base ≠ 0 ∧ p.base.toNat % 8 = 0 ∧
    readLE m p.base 8 = Alloc.tpidr s ∧ reserve h p ∧
    ∀ b ∈ p.blocks, mappedBlock lb h m s p b

/-- Cold releases do not replenish the active free list. The call graph has
at most two allocations per positive iteration. -/
def allocationSpace (h : LiveHeap) (m : ByteMap) (s : State) : Prop :=
  let tls := Alloc.tpidr s
  let M : Mach := ⟨m, s.regs.gpr.set 0 40⟩
  tls.toNat % 8 = 0 ∧ tls.toNat + 48 ≤ 2^55 ∧ covered h .tls (tls + 32) 16 ∧
  (Alloc.heapBase M tls).toNat + 328 ≤ 2^55 ∧ mapWord h (Alloc.pageSlot M tls) ∧
  ∃ p ∈ h.pages, p.base = Alloc.page M tls ∧ 40 ≤ p.usableBytes ∧
    8 ∣ p.alignment ∧ 2 * inputCount s ≤ p.active.length

/-- A zero-count call can still reach cold release. Skip runtime setup only
when both decremented heap objects have an independent surviving owner or
are persistent. -/
def retainedOrPersistent (h : LiveHeap) (i : Fin 31) : Prop :=
  ∃ r ∈ h.roots, r.location = .register i ∧
    ∃ c ∈ h.cells, r.value = .object c.id ∧ ((∃ v, c.phase = .persistent v) ∨
      ∃ owner ∈ h.roots, survivor owner ∧ owner.mode = .owned ∧ owner.value = .object c.id)

def noCalls (h : LiveHeap) (s : State) : Prop :=
  inputCount s = 0 ∧ retainedOrPersistent h 3 ∧ retainedOrPersistent h 4

/-- A retained borrow must have an owner that survives the call. -/
def loans (h : LiveHeap) : Prop :=
  ∀ r ∈ h.roots, r.mode = .borrowed →
    ∃ owner ∈ h.roots, survivor owner ∧ owner.mode = .owned ∧ owner.value = r.value

def resources (lb : BitVec 64) (h : LiveHeap) (m : ByteMap) (s : State) : Prop :=
  loans h ∧ (noCalls h s ∨
    (covered h .stack (s.regs.SP_EL0 - 224) 224 ∧ localPages lb h m s ∧
      (inputCount s = 0 ∨ allocationSpace h m s)))

end CertiFFI.Programs.Signer.Function.Card.PublicInverseLoop
