/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Generic.Runtime.Defs.Heap
/-!
# Allocator callee contracts (runtime-premise plan §4, S3.2). Definitions only.

Two `CallContract Heap`s over a `HeapModel M`, the ghost state being the heap:
* `AllocSmall M sz K`: `lean_alloc_small_object_core` for a constant `sz` (M2: 40).
* `FreeSmallCtor M K`: `lean_free_object` on a constructor object (tag 0).

`K` is the stack bound of the WHOLE call tree (slow and OOM paths included); for M2 it is the
premise constant of row D-ALLOCSTACK (8192). Both contracts write `M.private_ v` at the ENTRY view
(R-B: a slow path that maps new pages writes inside it); free also writes the freed block.

Lean object header (lean.h `lean_object`, little-endian): `m_rc` bytes 0-3, `m_cs_sz` bytes 4-5,
`m_other` byte 6, `m_tag` byte 7.

Known limit (CallContract.PermsConfined, reviewer-2 LOW): `CallView` has no write permission, so
"the new block is EL0-writable" is not expressible; the post states read permission only. A store
to a block that is not writable faults (Terminal is narrowed to exclude own faults, so such a fault
is a failure of the CALLER's card, never silent corruption).
-/
@[expose] public section
namespace CertiFFI.Generic.Runtime
open IsaWitness.Std.UserView.Abi IsaWitness.Std.Cycle.Call
set_option autoImplicit false

/-- `MI_SMALL_SIZE_MAX` = `MI_SMALL_WSIZE_MAX * sizeof(void*)` = 128 * 8 (mimalloc.h:122-123 of the
pinned toolchain leanprover/lean4:v4.35.0). -/
def miSmallSizeMax : Nat := 128 * 8

/-- **AllocSmall M sz K** (design §4). pre: `x0 = sz`, `sz` a positive multiple of 8 and at most
`MI_SMALL_SIZE_MAX` (lean.h's stated requirement), and `Rep`. post, with `p := x0'`:
* `p` is 8-byte aligned;
* every byte of `[p, p + sz)` was in `private_` at ENTRY (free or unmapped: freshness, as live
  blocks are outside `private_` under `Sound`), is now EL0-readable, in `region` and outside
  `private_` at the return view;
* the 16-bit `m_cs_sz` at `p + 4` reads `sz` (lean.h "Initializes `m_cs_sz`");
* the ghost heap gains `(p, sz)` and `Rep` holds for it. -/
def AllocSmall (M : HeapModel) (sz K : Nat) : CallContract Heap where
  pre v h := v.gpr 0 = BitVec.ofNat 64 sz ∧ 0 < sz ∧ sz % 8 = 0 ∧ sz ≤ miSmallSizeMax ∧ M.Rep v h
  post v h v' h' :=
    (v'.gpr 0).toNat % 8 = 0 ∧
    (∀ va, InBlock (v'.gpr 0, sz) va →
      M.private_ v va ∧ v'.readable va = true ∧ M.region v' va ∧ ¬ M.private_ v' va) ∧
    readLE v'.toView (addr (v'.gpr 0) 4) 2 = some sz ∧
    h' = ⟨(v'.gpr 0, sz) :: h.live⟩ ∧ M.Rep v' h'
  writes v _ va := M.private_ v va
  stack := K

/-- **FreeSmallCtor M K** (design §4). pre: `x0 = p` is a live block, its header tag (byte 7) is 0
(a constructor: the `mi_free` path), and `Rep`. post: the ghost heap drops the block(s) at `p` and
`Rep` holds. writes: the block and `private_` at entry. -/
def FreeSmallCtor (M : HeapModel) (K : Nat) : CallContract Heap where
  pre v h := (∃ sz, (v.gpr 0, sz) ∈ h.live) ∧ readLE v.toView (addr (v.gpr 0) 7) 1 = some 0 ∧
    M.Rep v h
  post v h v' h' := h' = ⟨h.live.filter (fun b => b.1 != v.gpr 0)⟩ ∧ M.Rep v' h'
  writes v h va := (∃ sz, (v.gpr 0, sz) ∈ h.live ∧ InBlock (v.gpr 0, sz) va) ∨ M.private_ v va
  stack := K

end CertiFFI.Generic.Runtime
end
