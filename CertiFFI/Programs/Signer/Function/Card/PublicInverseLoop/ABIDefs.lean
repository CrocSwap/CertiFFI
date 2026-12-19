/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Card.PublicInverseLoop.ControlDefs
public import CertiFFI.Programs.Signer.Function.Card.PublicInverseLoop.HeapInputs
public import CertiFFI.Programs.Signer.Function.Card.PublicInverseLoop.Mem.Frame

@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Function.Card.PublicInverseLoop
open CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary
open CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Rep
open CertiFFI.Card.Rules.Release.Export
open IsaWitness.Std IsaWitness.Std.Translate IsaWitness.Std.Leak
set_option autoImplicit false

abbrev LiveHeap := Heap (Fin 32 → BitVec 8)

def inputCount (s : State) : Nat := (s.regs.gpr[0].truncate 32).toNat

/-- A register points into the same represented heap as all the other roots. -/
def rooted (h : LiveHeap) (i : Fin 31) (mode : RootMode) : Prop :=
  ∃ r ∈ h.roots, r.location = .register i ∧ r.mode = mode ∧
    ∃ c ∈ h.cells, r.value = .object c.id ∧ c.spec.request.layout.bytes = 40 ∧
      c.spec.tag = 0 ∧ c.base.toNat % 8 = 0 ∧
      ∃ v, c.phase = .live v ∨ c.phase = .persistent v

def globals (lb : BitVec 64) (s : State) : Prop :=
  ∀ i : Fin 40,
    el0ReadByte? s (lb + BitVec.ofNat 64 (x5Off + i.val)) = x5Data[i.val]? ∧
    el0ReadByte? s (lb + BitVec.ofNat 64 (x6Off + i.val)) = x6Data[i.val]?

def survivor (r : Root) : Prop :=
  match r.location with
  | .register i => 19 ≤ i.val ∧ i.val ≤ 28
  | .slot _ => True

/-- The caller owns the fresh X21 object and lends it once in X2. -/
def lentOnce (h : LiveHeap) : Prop :=
  ∃ c ∈ h.cells, (∃ v, c.phase = .live v) ∧
    (∃ r ∈ h.roots, r.location = .register 21 ∧ r.value = .object c.id) ∧
    credits h.roots .owned c.id = 1 ∧ credits h.roots .borrowed c.id = 1

def arguments (lb : BitVec 64) (h : LiveHeap) (s : State) : Prop :=
  inputCount s ≤ callerCount ∧
  s.regs.gpr[1] = s.regs.gpr[4] ∧ s.regs.gpr[1] = s.regs.gpr[19] ∧
  s.regs.gpr[2] = s.regs.gpr[21] ∧
  s.regs.gpr[5] = lb + BitVec.ofNat 64 x5Off ∧ s.regs.gpr[6] = lb + BitVec.ofNat 64 x6Off ∧
  rooted h 1 .borrowed ∧ rooted h 2 .borrowed ∧ rooted h 3 .owned ∧
  rooted h 4 .owned ∧ rooted h 5 .owned ∧ rooted h 6 .owned ∧
  rooted h 19 .owned ∧ rooted h 21 .owned ∧
  (∀ r ∈ h.roots, survivor r ∨ ∃ i : Fin 31, 1 ≤ i.val ∧ i.val ≤ 6 ∧ r.location = .register i) ∧
  globals lb s ∧ lentOnce h

/-- Allow stack scratch, allocator metadata, managed blocks and the allocation
count at TLS + 32. A zero count does not enter the allocator.
In particular Rep logical permissions on read-only globals grant no writes. -/
def footprint (h : LiveHeap) (s : State) (x : BitVec 64) : Prop :=
  InRegion (s.regs.SP_EL0 - 224#64) 224 x ∨
  (inputCount s ≠ 0 ∧ InRegion
    (CertiFFI.Programs.Signer.Function.Evidence.Release.Export.CalleeSummary.Alloc.tpidr s + 32#64)
    8 x) ∨
  ∃ p ∈ h.pages, InRegion p.base p.metadataBytes x ∨ ∃ b ∈ p.blocks, InRegion b p.usableBytes x

def callerKept (h h' : LiveHeap) (s t : State) : Prop :=
  ∀ r ∈ h.roots, survivor r → r ∈ h'.roots ∧
    ∀ c ∈ h.cells, r.value = .object c.id → c ∈ h'.cells ∧
      ∀ i, 8 ≤ i → i < c.spec.request.layout.bytes →
        el0ReadByte? t (c.base + BitVec.ofNat 64 i) = el0ReadByte? s (c.base + BitVec.ofNat 64 i)

def outgoing (h h' : LiveHeap) : Prop :=
  (∀ r ∈ h'.roots, (r ∈ h.roots ∧ survivor r) ∨ r.location = .register 0) ∧
  ∃ c ∈ h'.cells, c.Exclusive h'.roots ∧
    ∃ r ∈ h'.roots, r.location = .register 21 ∧ r.value = .object c.id

def returned (lb : BitVec 64) (h : LiveHeap) (s t : State) : Prop :=
  returnsToCaller s t ∧ KitMem.OwnWritesView s t (KitMem.TagClosed (footprint h s)) ∧
  globals lb t ∧ (inputCount s = 0 → t.regs.gpr[0] = lb + BitVec.ofNat 64 x6Off) ∧
  ∃ h' m', HeapAt h' m' t ∧ rooted h' 0 .owned ∧ callerKept h h' s t ∧ outgoing h h'

end CertiFFI.Programs.Signer.Function.Card.PublicInverseLoop
