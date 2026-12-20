/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.Alloc.V2Offsets
/-!
# `Alloc.Code`: the warm path of `lean_alloc_small_object_core` (D2712)

Words of the v2 signer image `d69f2a75` at `0x14e1bc + 4k`, `k < 27`, through the `ret` at
`0x14e224`. The path is sequential: the `cbz x0` at word 16 falls through when the page's free
list head is nonzero. The comments are `objdump -d` text.
-/
@[expose] public section
namespace CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.Alloc
set_option autoImplicit false

/-- Word `k` of the warm path (27 words). -/
def warmWord : Nat → BitVec 32
  | 0 => 0xa9be7bfd#32   -- stp x29, x30, [sp, #-32]!
  | 1 => 0xf9000bf3#32   -- str x19, [sp, #16]
  | 2 => 0x910003fd#32   -- mov x29, sp
  | 3 => 0xd53bd048#32   -- mrs x8, tpidr_el0
  | 4 => 0x2a0003e1#32   -- mov w1, w0
  | 5 => 0x2a0003f3#32   -- mov w19, w0
  | 6 => 0x91400108#32   -- add x8, x8, #0x0, lsl #12
  | 7 => 0x91001c29#32   -- add x9, x1, #0x7
  | 8 => 0x9100810a#32   -- add x10, x8, #0x20
  | 9 => 0x927d7529#32   -- and x9, x9, #0x1fffffff8
  | 10 => 0xa940214b#32  -- ldp x11, x8, [x10]
  | 11 => 0x8b090109#32  -- add x9, x8, x9
  | 12 => 0x9100056b#32  -- add x11, x11, #0x1
  | 13 => 0xf9408d29#32  -- ldr x9, [x9, #280]
  | 14 => 0xf900014b#32  -- str x11, [x10]
  | 15 => 0xf9400520#32  -- ldr x0, [x9, #8]
  | 16 => 0xb4000160#32  -- cbz x0, +0x2c (not taken)
  | 17 => 0xf9400008#32  -- ldr x8, [x0]
  | 18 => 0xb940112a#32  -- ldr w10, [x9, #16]
  | 19 => 0xf900001f#32  -- str xzr, [x0]
  | 20 => 0xf9000528#32  -- str x8, [x9, #8]
  | 21 => 0x11000548#32  -- add w8, w10, #0x1
  | 22 => 0xb9001128#32  -- str w8, [x9, #16]
  | 23 => 0x79000813#32  -- strh w19, [x0, #4]
  | 24 => 0xf9400bf3#32  -- ldr x19, [sp, #16]
  | 25 => 0xa8c27bfd#32  -- ldp x29, x30, [sp], #32
  | 26 => 0xd65f03c0#32  -- ret
  | _ => 0#32

/-- The warm path's code image: byte `i` (27 words, 108 bytes). -/
def warmImg (i : Nat) : BitVec 8 := (warmWord (i / 4)).extractLsb' (8 * (i % 4)) 8

/-- The warm path's length in cycles and in bytes. -/
abbrev warmLen : Nat := 27
abbrev warmBytes : Nat := 108

end CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.Alloc
