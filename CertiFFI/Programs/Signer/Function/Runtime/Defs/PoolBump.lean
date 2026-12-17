/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Interface.Facts
/-!
# CertiFFI.Programs.Signer.Function.Runtime.Defs.PoolBump

AllocSmallIn part P1a (boss 07:10Z): the register-level run of `v2_pool_mmap`, the v2 signer's
bump allocator (`v2_pool.c`, image `0x12e9b0`, D2139), as read from its 60 words. Definitions
only. The tie of each word to the ArmFull step (P1b, the `LessThanBit.Steps` pattern) is a
separate row.

Inputs: X1 = `size`, W2 = `prot`, W3 = `flags`, W4 = `fd`, the word at `v2_pool_next` = `next`,
and the GOT address of `v2_pool` = `base`. `run` is `none` on every path that returns
`MAP_FAILED` (X0 = -1), and `some (X0, next')` on the path that stores `next'` to `v2_pool_next`
and returns `X0`.
-/
@[expose] public section
set_option autoImplicit false

namespace CertiFFI.Programs.Signer.Runtime.PoolBump

/-- The pool's size, `V2_POOL_BYTES` (word `0x12ea34`, `mov x1, #0x14000000`): the size of the
`v2_pool` symbol, `Facts.v2PoolSize`. -/
def poolBytes : BitVec 64 := BitVec.ofNat 64 Facts.v2PoolSize

/-- The alignment loop (`0x12e9d4..0x12ea04`): from X3 = `0x1000` with the W0 counter at 5, double
X3 while `size ≥ X3 << 1` and the counter allows. -/
def alignLoop (size : BitVec 64) : Nat → BitVec 64 → BitVec 64
  | 0, x3 => x3
  | k + 1, x3 => if size < x3 <<< 1 then x3 else alignLoop size k (x3 <<< 1)

/-- The alignment `v2_align_for` computes. -/
def alignOf (size : BitVec 64) : BitVec 64 := alignLoop size 4 0x1000#64

/-- The page-rounded length (`0x12ea10..0x12ea14`). -/
def lenOf (size : BitVec 64) : BitVec 64 := (size + 0xfff#64) &&& 0xfffffffffffff000#64

/-- The aligned start (`0x12ea2c..0x12ea40`). -/
def startOf (size next base : BitVec 64) : BitVec 64 :=
  (alignOf size - 1#64 + (next + base)) &&& (-alignOf size)

/-- The run of `v2_pool_mmap`: `none` is `MAP_FAILED`; `some (x0, next')` the success return. -/
def run (size prot flags fd next base : BitVec 64) : Option (BitVec 64 × BitVec 64) :=
  if size = 0#64 ∨ fd.setWidth 32 ≠ 0xffffffff#32 then none
  else if flags.setWidth 32 &&& 0x31#32 ≠ 0x20#32 then none
  else if 3#32 < prot.setWidth 32 then none
  else if lenOf size < size then none
  else if poolBytes < startOf size next base - base then none
  else if base + poolBytes - startOf size next base < lenOf size then none
  else some (startOf size next base, lenOf size - base + startOf size next base)

end CertiFFI.Programs.Signer.Runtime.PoolBump
