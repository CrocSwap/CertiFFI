/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Spec.Source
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

/-- The compiled data flow of `lp_secp256k1_Secp256k1_Words_lessThanBit` (signer-1657-p2 at
`0x1a5240`, 35 instructions), in program order: one `let` per destination register written (each
`ldp` writes two), each commented with its instruction; `lsr x0, x8, #63; ret` is the result.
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

end CertiFFI.Programs.Signer.Spec
end
