/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Cycle.Interface.CallContractV2
/-!
# The Lean heap as an abstract predicate (runtime-premise plan §4, S3.1). Definitions only.

Lean-runtime-specific, program-agnostic (D1743). The ghost heap the allocator contracts carry, tied
to memory by an ABSTRACT representation predicate, so that mimalloc's representation is not fixed
now and a later proof can supply the real invariant (separation-logic "abstract predicate").

* `Heap`: the live blocks (address, byte size).
* `InBlock b va`: `va ∈ [b.1, b.1 + b.2)`; `BlocksDisjoint`.
* `HeapModel`: `Rep v h` ("memory holds a valid heap with live blocks `h`"), `region v` (where heap
  blocks may lie), `private_ v` (allocator-owned: metadata, the TLS heap fields at `tpidr + 0x20`,
  free blocks, and the UNMAPPED addresses the allocator may map; reviewer-3 R-B). Both sets depend
  on the view and may contain unmapped addresses.
* `Layout`: what the launch record fixes and the heap must stay clear of: the stack RESERVATION
  (rlimit plus guard gap, not the current VMA), the PROTECTED part of the image, and the
  environment pages ([vdso]/[vvar]). The protected image is text, `.rodata`, the GOT and the
  `.data`/`.bss` objects the card relies on (for M2 the signer's slot `Facts.dataSlot`): it must EXCLUDE the
  allocator's own static state (mimalloc's `mi_theap_main`, `mi_process_heap_main`,
  `_mi_stats_main` in `.data`, its arena/subproc globals in `.bss`), which the slow path writes and
  which belongs in `private_` (reviewer-3 R4: with all of `.data` in `image`, `AllocSmall` is false
  for the real allocator).
* `HeapModel.Sound M L KW`: the four soundness conditions of §4 (a conjunction, not a structure:
  C-split forbids Prop-typed projections in Defs).

**Content, not residency (burn-3 R5).** Everything here reads a `CallViewW` (interface v2: with EL0
write permission). `Rep` and `Sound.stable` read `.mem`; the plan requires them to read CONTENT
(`space.content`, resident or stored). A Join that instantiates these contracts over OSWitness must
therefore use a projection whose `.mem` is the content (or accept that `stable` then says nothing
across a residency change: weaker for the caller, never unsound, since `stable` is a hypothesis-side
fact of the premise).
-/
@[expose] public section
namespace CertiFFI.Generic.Runtime
open IsaWitness.Std.UserView.Abi IsaWitness.Std.Cycle.Call
set_option autoImplicit false

/-- The ghost heap: the allocated blocks, as (address, byte size). -/
structure Heap where
  live : List (VA × Nat)

/-- `va ∈ [b.1, b.1 + b.2)`. -/
def InBlock (b : VA × Nat) (va : VA) : Prop :=
  ∃ j, j < b.2 ∧ va = addr b.1 j

/-- Two blocks share no byte. -/
def BlocksDisjoint (a b : VA × Nat) : Prop :=
  ∀ va, InBlock a va → ¬ InBlock b va

/-- An abstract model of the Lean heap (design §4). -/
structure HeapModel where
  /-- Memory (read through the call view) holds a valid heap whose live blocks are `h.live`. -/
  Rep : CallViewW → Heap → Prop
  /-- Where heap blocks may lie. -/
  region : CallViewW → VA → Prop
  /-- Allocator-owned bytes, including unmapped addresses it may map later (reviewer-3 R-B). -/
  private_ : CallViewW → VA → Prop

/-- The launch-record ranges the heap must avoid (design §4, N4). `KW` is passed separately, as in
the contracts. -/
structure Layout where
  /-- The stack reservation: rlimit plus guard gap below the stack top. -/
  stackResv : VA → Prop
  /-- The protected part of the loaded image (text, `.rodata`, GOT, the card's `.data` objects),
  EXCLUDING the allocator's static state (R4). -/
  image : VA → Prop
  /-- [vdso] and [vvar]. -/
  envPages : VA → Prop

/-- `M` is SOUND for layout `L` and kernel/environment-written bytes `KW` (design §4):
* `region` and `private_` avoid the stack reservation, the image, [vdso]/[vvar] and `KW`;
* under `Rep`, live blocks lie in `region` and outside `private_`, and are pairwise disjoint;
* `Rep` is STABLE under any view change that keeps `tpidr` and changes neither the bytes nor the
  read/write/execute permission of any `private_` byte (R-C, L3). Live-block contents, every
  register but `tpidr`, and every byte outside `private_` may change, so the caller's own stores
  into its objects keep `Rep`. -/
def HeapModel.Sound (M : HeapModel) (L : Layout) (KW : VA → Prop) : Prop :=
  -- outside
  (∀ v va, (M.region v va ∨ M.private_ v va) →
    ¬ L.stackResv va ∧ ¬ L.image va ∧ ¬ L.envPages va ∧ ¬ KW va) ∧
  -- live blocks in region, outside private_
  (∀ v h, M.Rep v h → ∀ b ∈ h.live, ∀ va, InBlock b va → M.region v va ∧ ¬ M.private_ v va) ∧
  -- live blocks pairwise disjoint
  (∀ v h, M.Rep v h → h.live.Pairwise BlocksDisjoint) ∧
  -- stability
  (∀ v v' h, M.Rep v h → v'.tpidr = v.tpidr →
    (∀ va, M.private_ v va →
      v'.mem va = v.mem va ∧ v'.readable va = v.readable va ∧ v'.exec va = v.exec va ∧
        v'.writable va = v.writable va) →
    M.Rep v' h)

end CertiFFI.Generic.Runtime
end
