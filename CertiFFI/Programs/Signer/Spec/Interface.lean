/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Spec.Source
public import CertiFFI.Programs.Signer.Interface.Facts
/-!
# The `lessThanBit` spec interface (Phase C lane 2, D1715)

`Words.toNat`: the value of four little-endian 64-bit words, `w0 + 2^64 w1 + 2^128 w2 + 2^192 w3`
(the source's `Words` docstring: "Four little-endian 64-bit words"). The theorems are in
`Spec.Proofs`: `lessThanBit a b = if a.toNat < b.toNat then 1 else 0`.

`lessThanBitFlow`: the compiled code's data flow, one `let` per instruction, for the M1b card.
-/
@[expose] public section
namespace CertiFFI.Programs.Signer.Spec
namespace Secp256k1.Words

/-- The 256-bit value of `a`: limb `w0` is least significant. -/
def toNat (a : Words) : Nat :=
  a.w0.toNat + 2 ^ 64 * a.w1.toNat + 2 ^ 128 * a.w2.toNat + 2 ^ 192 * a.w3.toNat

/-- The compiled data flow of `lp_secp256k1_Secp256k1_Words_lessThanBit` (at
`Facts.lessThanBitOff` of the pinned image, 35 instructions), in program order: one `let` per
destination register written (each `ldp` writes two), each commented with its instruction; `lsr x0, x8, #63; ret` is the result.
`orn x, y = x ||| ~~~y`, `bic x, y = x &&& ~~~y`, `asr #63` is `sshiftRight 63`.
The M1b card matches each instruction against this; `Proofs.lessThanBitFlow_eq` concludes the spec.

M1b OBLIGATION (reviewer-2 MED-1; not proved here): binding the parameters to the call. `a0..a3`
and `b0..b3` are what the four `ldp` load: the `UInt64` scalar fields `w0..w3` at `+8, +16, +24, +32`
of the objects whose addresses are in `x0` (`a`) and `x1` (`b`). That is Lean 4's layout of an
all-scalar constructor (8-byte header, no object fields, scalars in declaration order) and
AAPCS64's argument registers for this `@[noinline]` call with borrowed objects. The M1b card
discharges it from the load facts at the `ldp` sites and surge's `Abi.ObjAt`. -/
def lessThanBitFlow (a0 a1 a2 a3 b0 b1 b2 b3 : BitVec 64) : BitVec 64 :=
  -- ldp x8, x11, [x1, #8]; ldp x9, x10, [x0, #8]
  let x8 := b0; let x11 := b1; let x9 := a0; let x10 := a1
  let x12 := x8 ||| ~~~x9            -- orn x12, x8, x9
  let x13 := x9 - x8                 -- sub x13, x9, x8
  let x8 := x8 &&& ~~~x9             -- bic x8, x8, x9
  let x9 := x13 &&& x12              -- and x9, x13, x12
  let x13 := x11 ||| ~~~x10          -- orn x13, x11, x10
  let x8 := x9 ||| x8                -- orr x8, x9, x8
  let x9 := x10 - x11                -- sub x9, x10, x11
  let x10 := x11 &&& ~~~x10          -- bic x10, x11, x10
  let x8 := x9 + x8.sshiftRight 63   -- add x8, x9, x8, asr #63
  let x11 := x9 &&& x13              -- and x11, x9, x13
  let x13 := a2; let x14 := a3       -- ldp x13, x14, [x0, #24]
  let x10 := x11 ||| x10             -- orr x10, x11, x10
  let x8 := x8 &&& ~~~x9             -- bic x8, x8, x9
  let x12 := b2; let x9 := b3        -- ldp x12, x9, [x1, #24]
  let x8 := x10 ||| x8               -- orr x8, x10, x8
  let x10 := x13 - x12               -- sub x10, x13, x12
  let x11 := x12 ||| ~~~x13          -- orn x11, x12, x13
  let x12 := x12 &&& ~~~x13          -- bic x12, x12, x13
  let x8 := x10 + x8.sshiftRight 63  -- add x8, x10, x8, asr #63
  let x11 := x10 &&& x11             -- and x11, x10, x11
  let x11 := x11 ||| x12             -- orr x11, x11, x12
  let x8 := x8 &&& ~~~x10            -- bic x8, x8, x10
  let x10 := x14 - x9                -- sub x10, x14, x9
  let x8 := x11 ||| x8               -- orr x8, x11, x8
  let x11 := x9 ||| ~~~x14           -- orn x11, x9, x14
  let x9 := x9 &&& ~~~x14            -- bic x9, x9, x14
  let x8 := x10 + x8.sshiftRight 63  -- add x8, x10, x8, asr #63
  let x11 := x10 &&& x11             -- and x11, x10, x11
  let x9 := x11 ||| x9               -- orr x9, x11, x9
  let x8 := x8 &&& ~~~x10            -- bic x8, x8, x10
  let x8 := x9 ||| x8                -- orr x8, x9, x8
  x8 >>> 63                          -- lsr x0, x8, #63; ret

end Secp256k1.Words
namespace Secp256k1.Scalar

/-- The value of a scalar's eight 32-bit limbs, `l0` least significant (`isCanonical` packs them in
this order into `Words`). This is the representation value; `Scalar` is in Montgomery form. -/
def toNat (a : Scalar) : Nat :=
  a.l0.toNat + 2 ^ 32 * a.l1.toNat + 2 ^ 64 * a.l2.toNat + 2 ^ 96 * a.l3.toNat +
    2 ^ 128 * a.l4.toNat + 2 ^ 160 * a.l5.toNat + 2 ^ 192 * a.l6.toNat + 2 ^ 224 * a.l7.toNat

/-- The eight limbs are below `2^32`. -/
abbrev LimbsBelow (a : Scalar) : Prop :=
  a.l0.toNat < 2 ^ 32 ∧ a.l1.toNat < 2 ^ 32 ∧ a.l2.toNat < 2 ^ 32 ∧ a.l3.toNat < 2 ^ 32 ∧
    a.l4.toNat < 2 ^ 32 ∧ a.l5.toNat < 2 ^ 32 ∧ a.l6.toNat < 2 ^ 32 ∧ a.l7.toNat < 2 ^ 32

end Secp256k1.Scalar

namespace Secp256k1.Scalar

/-- The OR of the eight limbs in the compiled code's order (`x16` at the `tst`, `isCanonical+0x2c`). -/
def limbOr (l0 l1 l2 l3 l4 l5 l6 l7 : BitVec 64) : BitVec 64 :=
  ((l0 ||| l1) ||| (l2 ||| l3)) ||| ((l4 ||| l5) ||| l6) ||| l7

/-- Spec-level flow of `lp_secp256k1_Secp256k1_Scalar_isCanonical` (at `Facts.isCanonicalOff`
of the pinned image, 57 instructions): the fast-path test of the high halves, then `lessThanBit`
of the packed words (`orr x, lo, hi, lsl #32`) against `scalarModulus`, result `cset w0, eq` on `r = 1`. The calls
(allocation, `lessThanBit`, release) are abstracted to their results; the per-instruction segments
are `isCanonicalSeg0..4`. -/
def isCanonicalFlow (l0 l1 l2 l3 l4 l5 l6 l7 : BitVec 64) : BitVec 64 :=
  if limbOr l0 l1 l2 l3 l4 l5 l6 l7 &&& 0xffffffff00000000#64 ≠ 0#64 then 0#64
  else if Words.lessThanBitFlow (l0 ||| l1 <<< 32) (l2 ||| l3 <<< 32) (l4 ||| l5 <<< 32)
      (l6 ||| l7 <<< 32) Words.scalarModulus.w0.toBitVec Words.scalarModulus.w1.toBitVec
      Words.scalarModulus.w2.toBitVec Words.scalarModulus.w3.toBitVec = 1#64 then 1#64
  else 0#64

/-- Segment 0 (`isCanonical+0x0`-`+0x38`, 15 instructions): load the limbs (`ldp x8..x15` at
`x0 + 8 .. 64`), OR them, `tst x16, #0xffffffff00000000`, `b.eq` to the slow path. Returns `x16`;
the branch is taken iff `x16 &&& 0xffffffff00000000 = 0`. Not taken: `mov w0, wzr; ret` (result 0). -/
def isCanonicalSeg0 (l0 l1 l2 l3 l4 l5 l6 l7 : BitVec 64) : BitVec 64 :=
  let x8 := l0; let x9 := l1          -- ldp x8, x9, [x0, #8]
  let x10 := l2; let x11 := l3        -- ldp x10, x11, [x0, #24]
  let x12 := l4; let x13 := l5        -- ldp x12, x13, [x0, #40]
  let x15 := x8 ||| x9                -- orr x15, x8, x9
  let x16 := x10 ||| x11              -- orr x16, x10, x11
  let x16 := x15 ||| x16              -- orr x16, x15, x16
  let x14 := l6; let x15 := l7        -- ldp x14, x15, [x0, #56]
  let x17 := x12 ||| x13              -- orr x17, x12, x13
  let x17 := x17 ||| x14              -- orr x17, x17, x14
  let x16 := x16 ||| x17              -- orr x16, x16, x17
  let x16 := x16 ||| x15              -- orr x16, x16, x15
  x16                                 -- tst x16, #0xffffffff00000000; b.eq 1de4ac
                                      -- (not taken) mov w0, wzr; ret

/-- Segment 1 (`isCanonical+0x3c`-`+0x64`, 11 instructions): frame set-up and packing, up to
`bl lean_alloc_small_object_core` with `w0 = 40`. Inputs: the limbs, `sp`, and the callee-saved
`x19..x23, x29, x30`. Returns `(x0, x20, x21, x22, x23, sp', x29', stores)`; `stores` lists the
64-bit stack stores as `(address, value)` in program order. -/
def isCanonicalSeg1 (l0 l1 l2 l3 l4 l5 l6 l7 sp x19 x20 x21 x22 x23 x29 x30 : BitVec 64) :
    BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 ×
      List (BitVec 64 × BitVec 64) :=
  let sp := sp - 64                                         -- stp x29, x30, [sp, #-64]!
  let st := [(sp, x29), (sp + 8, x30)]
  let st := st ++ [(sp + 16, x23)]                          -- str x23, [sp, #16]
  let st := st ++ [(sp + 32, x22), (sp + 40, x21)]          -- stp x22, x21, [sp, #32]
  let st := st ++ [(sp + 48, x20), (sp + 56, x19)]          -- stp x20, x19, [sp, #48]
  let x29 := sp                                             -- mov x29, sp
  let x0 := 40#64                                           -- mov w0, #0x28
  let x20 := l0 ||| l1 <<< 32                               -- orr x20, x8, x9, lsl #32
  let x21 := l2 ||| l3 <<< 32                               -- orr x21, x10, x11, lsl #32
  let x22 := l4 ||| l5 <<< 32                               -- orr x22, x12, x13, lsl #32
  let x23 := l6 ||| l7 <<< 32                               -- orr x23, x14, x15, lsl #32
  (x0, x20, x21, x22, x23, sp, x29, st)                     -- bl lean_alloc_small_object_core

end Secp256k1.Scalar

namespace Secp256k1.Scalar

/-- Segment 2 (`isCanonical+0x68`-`+0x8c`, 10 instructions): after `lean_alloc_small_object_core`
returns the new object `p` in `x0`, store its header and the packed words, load the
`scalarModulus` object pointer, `bl lessThanBit` with `x0 = p`, `x1 = m`.
Memory READS are parameters: `h` is the 16-bit `ldrh` at `p + 4`; `g` the 64-bit `ldr` at
`base + Facts.gotDataSlotWordOff` (a GOT slot: `adrp` gives the page
`base + Facts.gotScalarModulusWordPageFloor` for a page-aligned load base `base`, the `ldr` adds the
slot's low 12 bits); `m` the 64-bit `ldr` at `g`. Returns `(x0, x1, x19, stores)`, `stores` as
`(address, width in bits, value)` in program order.

M2 CARD OBLIGATIONS (as lane 2's MED-1; not discharged here):
(a) the stores at `p + 8, 16, 24, 32` are `x20..x23`, the packed words, which `lessThanBit`'s card
    reads as `w0..w3` (`Abi.ObjAt`; `isCanonicalSeg2_fields`);
(b) `adrp` gives `base + Facts.gotScalarModulusWordPageFloor` for the (page-aligned, PIE) load
    base `base`;
(c) `g` (GOT slot `Facts.got.dataSlot`) points to `m`, the `Words` object `scalarModulus` with
    fields `Words.scalarModulus`. Checked statically (`readelf -rW` of the pinned d69f2a75, ct-m3
    2026-12-18; first by reviewer-2): `R_AARCH64_RELATIVE` `Facts.got.dataSlot` → `Facts.dataSlot`
    (`lp_secp256k1_Secp256k1_Words_scalarModulus`, `.data`) → `Facts.dataSlot.value` (`.rodata`,
    rc 0, w0..w3 = `Words.scalarModulus`). `Facts.dataSlot` is writable `.data`, so the card must
    also show nothing writes it after relocation except the module initializer storing the same pointer;
(d) callee-saved preservation (AAPCS64): `x19..x23, x29, sp` across `lean_alloc_small_object_core`;
    `x19` (`p`) and `x20..x23` across `lessThanBit`; `x20` (`r`) across `lean_free_object` /
    `lean_dec_ref_cold` (segment 4 reads it);
(e) allocation freshness: `[p, p + 40)` is disjoint from the frame `[sp', sp' + 64)` and from the
    `scalarModulus` object and its global, so segment 2's stores clobber neither. -/
def isCanonicalSeg2 (p x20 x21 x22 x23 base : BitVec 64) (h : BitVec 16) (g m : BitVec 64) :
    BitVec 64 × BitVec 64 × BitVec 64 × List (BitVec 64 × Nat × BitVec 64) :=
  let st := [(p + 8, 64, x20), (p + 16, 64, x21)]           -- stp x20, x21, [x0, #8]
  let x10 := base + BitVec.ofNat 64 Facts.gotScalarModulusWordPageFloor  -- adrp x10, 45a000
  let x9 := h.zeroExtend 64                                 -- ldrh w9, [x0, #4]
  let _x10 := x10 +                                         -- ldr x10, [x10, #3728]
    BitVec.ofNat 64 (Facts.gotDataSlotWordOff - Facts.gotScalarModulusWordPageFloor)
  let x10 := g
  let x8 := 1#64                                            -- mov w8, #0x1
  let x19 := p                                              -- mov x19, x0
  let st := st ++ [(p, 32, x8), (p + 4, 32, x9)]            -- stp w8, w9, [x0]
  let x1 := m                                               -- ldr x1, [x10]
  let _ := x10
  let st := st ++ [(p + 24, 64, x22), (p + 32, 64, x23)]    -- stp x22, x23, [x0, #24]
  (p, x1, x19, st)                                          -- bl lp_secp256k1_Secp256k1_Words_lessThanBit

/-- Segment 3's cold part (`isCanonical+0xd4`-`+0xe4`, 4 instructions), reached when `rc < 2` and
`rc ≠ 1`: a zero count is left alone (a persistent object), a negative one goes to
`lean_dec_ref_cold` (a multi-threaded object). -/
def isCanonicalSeg3Cold (x20 p : BitVec 64) (w8 : BitVec 32) :
    BitVec 64 × Option String × Option (BitVec 64 × BitVec 32) :=
  if w8 = 0#32 then (x20, none, none)                       -- cbz w8, 1de528
  else
    let _x0 := p                                            -- mov x0, x19
    (x20, some "lean_dec_ref_cold", none)                   -- bl lean_dec_ref_cold
                                                            -- b 1de528

/-- Segment 3 (`isCanonical+0x90`-`+0xb8`, 10 instructions, and its cold part `isCanonicalSeg3Cold`):
after `lessThanBit` returns `r` in `x0`, release the object `p` (`x19`). `rc` is the 32-bit
`ldr w8, [x19]`. Returns `(x20, call, store)`: `x20 = r`; `call` the release routine called with
`x0 = p`, if any; `store` the 32-bit store `(p, rc - 1)`, if any. -/
def isCanonicalSeg3 (r p : BitVec 64) (rc : BitVec 32) :
    BitVec 64 × Option String × Option (BitVec 64 × BitVec 32) :=
  let w8 := rc                                              -- ldr w8, [x19]
  let x20 := r                                              -- mov x20, x0
  let w9 := w8 - 1#32                                       -- subs w9, w8, #0x1
  if w8 = 1#32 then                                         -- b.ne 1de51c
    let _x0 := p                                            -- mov x0, x19
    (x20, some "lean_free_object", none)                    -- bl lean_free_object
                                                            -- b 1de528
  else if w8.slt 2#32 then                                  -- cmp w8, #0x2; b.lt 1de544
    isCanonicalSeg3Cold x20 p w8
  else
    (x20, none, some (p, w9))                               -- str w9, [x19]

/-- Segment 4 (`isCanonical+0xb8`-`+0xd4`, 7 instructions): `x0 = [x20 = 1]`, restore the frame.
The restored registers are the 64-bit loads `v20, v19` at `sp + 48, 56`, `v23` at `sp + 16`,
`v22, v21` at `sp + 32, 40`, `v29, v30` at `sp, sp + 8` (parameters). Returns
`(x0, x19, x20, x21, x22, x23, x29, x30, sp')`. -/
def isCanonicalSeg4 (x20 sp v19 v20 v21 v22 v23 v29 v30 : BitVec 64) :
    BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 ×
      BitVec 64 × BitVec 64 :=
  let x0 := if x20 = 1#64 then 1#64 else 0#64               -- cmp x20, #0x1; cset w0, eq
  let x20 := v20; let x19 := v19                            -- ldp x20, x19, [sp, #48]
  let x23 := v23                                            -- ldr x23, [sp, #16]
  let x22 := v22; let x21 := v21                            -- ldp x22, x21, [sp, #32]
  let x29 := v29; let x30 := v30                            -- ldp x29, x30, [sp], #64
  let sp := sp + 64
  let _ := x20
  (x0, x19, x20, x21, x22, x23, x29, x30, sp)               -- ret

end Secp256k1.Scalar

end CertiFFI.Programs.Signer.Spec
end
