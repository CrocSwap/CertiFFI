/- SPDX-License-Identifier: Apache-2.0 -/
module
/-!
# CertiFFI.Programs.Signer.Function.Runtime.Defs.BumpArena

D2899 (Design A from `D2887-allocator-scope.md`): pure mathematical model and
invariant of the signer's static `.bss` bump-arena allocator (`signer_alloc.c`).

- `BumpArena` tracks `(base, cap, mark, bump)`.
- `align16 sz` rounds `sz` up to a 16-byte multiple (matching
  `((size_t)sz + 15u) & ~(size_t)15u` in `lean_alloc_small_object_core`).
- `leanHeaderWord sz` is the 64-bit word stored at offset 0 of every small
  Lean object: `m_rc = 0`, `m_cs_sz = sz`, `m_other = 0`, `m_tag = 0`.
- `allocStep`, `freeStep`, `sealMark`, `scrubReset` model the four allocator
  operations; `ArenaInv` is the heap invariant preserved across all of them.
-/
@[expose] public section
set_option autoImplicit false

namespace CertiFFI.Programs.Signer.Runtime.BumpArena

/-- Default static `.bss` arena capacity (4 MiB = `4 * 1024 * 1024` B). -/
def defaultCap : Nat := 4 * 1024 * 1024

/-- Round `sz` up to a 16-byte boundary. -/
def align16 (sz : Nat) : Nat := ((sz + 15) / 16) * 16

/-- 64-bit little-endian `lean_object` header word written by
`lean_alloc_small_object_core`: `m_rc = 0` (bytes 0..3),
`m_cs_sz = sz mod 2^16` (bytes 4..5), `m_other = 0` (byte 6),
`m_tag = 0` (byte 7). -/
def leanHeaderWord (sz : BitVec 32) : BitVec 64 :=
  ((sz.setWidth 16).zeroExtend 64) <<< 32

/-- Abstract state of the static `.bss` bump arena. -/
structure State where
  base : BitVec 64
  cap  : Nat
  mark : Nat
  bump : Nat
  deriving DecidableEq, Repr

/-- Half-open offset interval `[off, off + len)` disjointness. -/
def Disjoint (a b : Nat × Nat) : Prop :=
  a.1 + a.2 ≤ b.1 ∨ b.1 + b.2 ≤ a.1

/-- Pairwise disjointness of a list of `(offset, length)` blocks. -/
def PairwiseDisjoint : List (Nat × Nat) → Prop
  | [] => True
  | x :: xs => (∀ y ∈ xs, Disjoint x y) ∧ PairwiseDisjoint xs

/-- Heap invariant of `BumpArena.State` with respect to a list of live
`(offset, length)` blocks. -/
structure ArenaInv (s : State) (live : List (Nat × Nat)) : Prop where
  baseAligned : s.base.toNat % 4096 = 0
  noWrap      : s.base.toNat + s.cap ≤ 2 ^ 55
  markLeBump  : s.mark ≤ s.bump
  bumpLeCap   : s.bump ≤ s.cap
  bumpAligned : s.bump % 16 = 0
  liveInRange : ∀ b ∈ live, b.1 % 16 = 0 ∧ b.2 % 16 = 0 ∧ b.1 + b.2 ≤ s.bump
  liveDisj    : PairwiseDisjoint live

/-- One bump allocation of `sz` bytes (`lean_alloc_small_object_core`). -/
def allocStep (s : State) (sz : Nat) : Option (BitVec 64 × State) :=
  let n := align16 sz
  if s.bump + n ≤ s.cap then
    some (s.base + BitVec.ofNat 64 s.bump, { s with bump := s.bump + n })
  else
    none

/-- Execute a sequence of allocations, returning the list of allocated VAs and
the final arena state. -/
def allocSeq (s : State) : List Nat → Option (List (BitVec 64) × State)
  | [] => some ([], s)
  | sz :: rest =>
    match allocStep s sz with
    | none => none
    | some (va, s') =>
      match allocSeq s' rest with
      | none => none
      | some (vas, s'') => some (va :: vas, s'')

/-- Total 16-byte-aligned bytes required by a sequence of allocation sizes. -/
def seqBytes : List Nat → Nat
  | [] => 0
  | sz :: rest => align16 sz + seqBytes rest

/-- `mi_free` / `mi_free_size` / `free`: 1-instruction no-op (`ret`). -/
def freeStep (s : State) : State := s

/-- `signer_arena_seal_mark`: record the post-startup watermark before `v1_seal`. -/
def sealMark (s : State) : State := { s with mark := s.bump }

/-- `signer_arena_scrub_reset`: reset `bump` to `mark` after scrubbing
`[mark, bump)` to zero via certified `memset`. -/
def scrubReset (s : State) : State := { s with bump := s.mark }

/-- Abstract byte-level scrub of `[s.base + s.mark, s.base + s.bump)`. -/
def scrubMem (s : State) (mem : BitVec 64 → BitVec 8) (addr : BitVec 64) : BitVec 8 :=
  if s.base.toNat + s.mark ≤ addr.toNat ∧ addr.toNat < s.base.toNat + s.bump then
    0#8
  else
    mem addr

end CertiFFI.Programs.Signer.Runtime.BumpArena

namespace CertiFFI.Programs.Signer.Runtime.BumpArena

/-- Exact AArch64 register-level fast-path model of `lean_alloc_small_object_core`
(matching the 24-instruction compiled body in `signer_alloc.c`):
- inputs: `w0` (`sz : BitVec 32`), `cur` (`signer_arena_bump : BitVec 64`),
  `arenaBase` (`signer_arena : BitVec 64`), `cap` (`SIGNER_ARENA_BYTES : BitVec 64`)
- returns `none` on the OOM branch (`sz = 0 ∨ cur > cap ∨ n > cap - cur`)
- returns `some (x0, nextBump, hdrWord)` on the fast path, where:
  `x0 = arenaBase + cur`, `nextBump = cur + n`, `hdrWord = leanHeaderWord sz`. -/
def allocFastRun (w0 : BitVec 32) (cur arenaBase cap : BitVec 64) :
    Option (BitVec 64 × BitVec 64 × BitVec 64) :=
  if w0 = 0#32 then none
  else if cap < cur then none
  else
    let x1 : BitVec 64 := (w0.zeroExtend 64 + 0xf#64) &&& 0xfffffffffffffff0#64
    let x2 : BitVec 64 := cap - cur
    if x2 < x1 then none
    else
      let hdr : BitVec 64 := leanHeaderWord w0
      let nextBump : BitVec 64 := cur + x1
      let x0 : BitVec 64 := arenaBase + cur
      some (x0, nextBump, hdr)

end CertiFFI.Programs.Signer.Runtime.BumpArena
