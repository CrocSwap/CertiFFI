/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Bridge.UserView.Interface.Abi
/-!
# `Release.TwoRun.CalleeSummary.Meta.AllocMeta`: the allocator-only heap relation (D2497 P3b', C1)

Boss D2507 (C1): phasec's `HeapModel.Rep` must be stable under every change outside the
allocator's private bytes (`HeapModel.Sound`, stability), so it may read neither the callers'
object headers nor register roots, unlike the summaries' `Rep.Heap.Related`. `AllocMeta` reads
only mimalloc's own state, through an EL0 `View`, in the v2 image's layout (`mi_page_s`, read off
`mi_usable_size` / `mi_page_usable_aligned_size_of` / `mi_free` / the warm alloc words, d69f2a75):

* page `p`: owner thread `[p]` (= TPIDR_EL0 for this thread's pages), `free` head `[p + 8]`,
  `used` u32 `[p + 16]`, `capacity` u16 `[p + 20]`, `local_free` head `[p + 24]`, `block_size`
  `[p + 40]`, page start `p + 8 * [p + 48]` (u32); block `i < capacity` at `start + i * bsize`;
* the page map (`mi_free`): `L1 := [mapBase]`, `L2 := [L1 + ((x >> 26) & 0x3ffffffff8)]`,
  `page(x) := [L2 + 8 * ((x >> 16) & 0x1fff)]`;
* the thread's heap: `[tls + 40]`; its direct page for the 40-byte class `[heap + 40 + 280]`.

The field offsets are REVERSE-ENGINEERED from the d69f2a75 binary (no mimalloc source is pinned);
the D2049 witness (P7) reads a real v2 heap page so they are exercised, not only self-consistent.
Scope (reviewer-2 LOW-1): the owner word is not constrained, so a remote or abandoned page's
blocks, and blocks waiting in `xthread_free` (`+32`, unmodelled), sit in `alloc` without being the
calling thread's live blocks; their mutation is the OPEN remote-path premise, not this relation.

Everything is a function of the view: the pages are the page map's values, each page's geometry
and free chains are read from memory, so the private bytes (`privMeta`) are determined by the view
(reviewer-2 C1 (1): ownership moves with the state: a popped block leaves them, a freed one
re-enters). Definitions only.
-/
@[expose] public section
namespace CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.Meta
open IsaWitness.Std.UserView.Abi
set_option autoImplicit false

/-- The 8-byte little-endian word at `a`. -/
def rd64 (v : View) (a : VA) : Option (BitVec 64) := (readLE v a 8).map (BitVec.ofNat 64)

/-- The page the page map at `mapBase` assigns to address `x` (`mi_free`'s three loads). -/
def pageOf (v : View) (mapBase x : VA) : Option VA := do
  let l1 ← rd64 v mapBase
  let l2 ← rd64 v (l1 + ((x >>> 26) &&& 0x3ffffffff8#64))
  rd64 v (l2 + ((x >>> 16) &&& 0x1fff#64) * 8#64)

/-- A page's geometry, as read from its struct. -/
structure PageG where
  base : VA
  bsize : Nat
  start : VA
  cap : Nat

/-- Block `i` of a page. -/
def PageG.block (g : PageG) (i : Nat) : VA := g.start + BitVec.ofNat 64 (i * g.bsize)

/-- All block bases of a page. -/
def PageG.blocks (g : PageG) : List VA := (List.range g.cap).map g.block

/-- `va` lies in a block of `g` starting at `b`. -/
def PageG.InBlockAt (g : PageG) (b va : VA) : Prop :=
  ∃ j, j < g.bsize ∧ va = b + BitVec.ofNat 64 j

/-- The page struct bytes `[base, base + 64)`. -/
def PageG.InStruct (g : PageG) (va : VA) : Prop :=
  ∃ j, j < 64 ∧ va = g.base + BitVec.ofNat 64 j

/-- The geometry read from the struct at `p`. -/
def PageAt (v : View) (p : VA) (g : PageG) : Prop :=
  g.base = p ∧ readLE v (addr p 40) 8 = some g.bsize ∧
  (∃ off, readLE v (addr p 48) 4 = some off ∧ g.start = p + BitVec.ofNat 64 (8 * off)) ∧
  readLE v (addr p 20) 2 = some g.cap

/-- A free chain from `head` (`0` ends it), each node's first word the next node. -/
def Chain (v : View) : VA → List VA → Prop
  | head, [] => head = 0#64
  | head, b :: bs => head = b ∧ b ≠ 0#64 ∧ ∃ nx, rd64 v b = some nx ∧ Chain v nx bs

/-- A page's allocator state: geometry, both free chains, the allocated rest, the `used` count,
and no wrap below `2^55` (the D2473 untagged scope). -/
def PageMeta (v : View) (g : PageG) (free loc alloc : List VA) : Prop :=
  PageAt v g.base g ∧ 8 ≤ g.bsize ∧ 0 < g.cap ∧
  g.base.toNat + 64 ≤ g.start.toNat ∧ g.start.toNat + g.cap * g.bsize ≤ 2 ^ 55 ∧
  (∃ hd, rd64 v (addr g.base 8) = some hd ∧ Chain v hd free) ∧
  (∃ hd, rd64 v (addr g.base 24) = some hd ∧ Chain v hd loc) ∧
  List.Perm (free ++ loc ++ alloc) g.blocks ∧
  readLE v (addr g.base 16) 4 = some alloc.length

/-- One page of the heap with its partition. -/
structure PageS where
  g : PageG
  free : List VA
  loc : List VA
  alloc : List VA

/-- `va` is in `[lo, lo + n)` (no wrap below `2^55`). -/
def InArena (lo : VA) (n : Nat) (va : VA) : Prop :=
  lo.toNat ≤ va.toNat ∧ va.toNat < lo.toNat + n ∧ lo.toNat + n ≤ 2 ^ 55

/-- **The allocator-only relation** over the arena `[lo, lo + n)` (an `M` parameter, fixed in P7
from the v2 process's mimalloc arena):
the pages `P` (distinct bases) are EXACTLY the page map's nonzero targets for arena addresses
(canonical, reviewer-2 MED-2 (ii)), each meets `PageMeta` with its struct and blocks in the arena
(MED-2 (i)), the page map sends every byte of every block to its page. Structs are disjoint from
other structs and blocks. A descriptor may be external (at the v2 isCanonical allocation call
20 of 25 descriptors have a null map entry at their own address). The
thread's heap word and its 40-byte direct page are in place, and live blocks are `(b, n)` with
`b` allocated in some page and `n ≤ bsize`. -/
def AllocMeta (v : View) (lo : VA) (n : Nat) (mapBase tls : VA) (P : List PageS)
    (live : List (VA × Nat)) : Prop :=
  (P.map (·.g.base)).Nodup ∧
  (∀ x p, InArena lo n x → pageOf v mapBase x = some p → p ≠ 0#64 → ∃ q ∈ P, q.g.base = p) ∧
  (∀ q ∈ P, ∀ va, (q.g.InStruct va ∨ ∃ b ∈ q.g.blocks, q.g.InBlockAt b va) →
    InArena lo n va) ∧
  (∀ q ∈ P, PageMeta v q.g q.free q.loc q.alloc) ∧
  (∀ q ∈ P, ∀ b ∈ q.g.blocks, ∀ va, q.g.InBlockAt b va → pageOf v mapBase va = some q.g.base) ∧
  (∀ q ∈ P, q.g.base ≠ 0#64 ∧ ∀ va, q.g.InStruct va → ∀ r ∈ P,
    (r.g.InStruct va → r.g.base = q.g.base) ∧ ∀ b ∈ r.g.blocks, ¬ r.g.InBlockAt b va) ∧
  (∃ heap pg, rd64 v (addr tls 40) = some heap ∧ rd64 v (addr heap 320) = some pg ∧
    (pg = 0#64 ∨ ∃ q ∈ P, q.g.base = pg ∧ 40 ≤ q.g.bsize)) ∧
  (∀ bn ∈ live, ∃ q ∈ P, bn.1 ∈ q.alloc ∧ bn.2 ≤ q.g.bsize) ∧
  (live.map (·.1)).Nodup

/-- The page-map words `pageOf` reads for `x`: the L1 pointer word at `mapBase`, the L1 entry and
the L2 entry (8 bytes each; reviewer-2 MED-1). -/
def MapWord (v : View) (mapBase x va : VA) : Prop :=
  (∃ j, j < 8 ∧ va = addr mapBase j) ∨
  (∃ l1, rd64 v mapBase = some l1 ∧
    ∃ j, j < 8 ∧ va = addr (l1 + ((x >>> 26) &&& 0x3ffffffff8#64)) j) ∨
  (∃ l1 l2, rd64 v mapBase = some l1 ∧
    rd64 v (l1 + ((x >>> 26) &&& 0x3ffffffff8#64)) = some l2 ∧
    ∃ j, j < 8 ∧ va = addr (l2 + ((x >>> 16) &&& 0x1fff#64) * 8#64) j)

/-- The allocator's private bytes under `P`: page structs, every byte of every free block (both
chains), the page-map words of every arena address, the TLS heap words, and the direct-page
slot. -/
def privMeta (v : View) (lo : VA) (n : Nat) (mapBase tls : VA) (P : List PageS) (va : VA) :
    Prop :=
  (∃ x, InArena lo n x ∧ MapWord v mapBase x va) ∨
  (∃ q ∈ P, q.g.InStruct va) ∨
  (∃ q ∈ P, ∃ b, (b ∈ q.free ∨ b ∈ q.loc) ∧ q.g.InBlockAt b va) ∨
  (∃ j, j < 16 ∧ va = addr tls (32 + j)) ∨
  (∃ heap, rd64 v (addr tls 40) = some heap ∧ ∃ j, j < 8 ∧ va = addr heap (320 + j))

end CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.Meta
