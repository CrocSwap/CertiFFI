/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Interface.Facts
/-!
# CertiFFI.Programs.Signer.Function.Runtime.Defs.IscPlant (row V witness planting; DEFS ONLY)

The bytes that runC's initial state `stP` (surge W1, `W1State.byteP`) carries so that the run can
make one post-seal isCanonical entry (the D2049 witness of `iscBehaviour`; l6-contract W4, surge
06:16Z: by construction). surge extends `byteP` with these and re-runs W1State / W1Start /
W1Cycle. Deferred by boss (06:17Z) until runC's card part lands; the layout is fixed now.

ONE page (surge 06:30Z): isaw's `ChainLayout` is single-leaf, so everything sits on W1's code
page (VA `0` → PA `0x20000`), which W1 makes EL0 read-write and executable (`pageDesc`: AP[2:1]
= `01`, UXN = 0). The load base is WRAPPED, as A2's (historical: v1 07fea54d layout, where isCanonical was at 0x1b8e38):
`iscLb = 0x200 − 0x1b8e38 (mod 2^64)`, so isCanonical (`iscLb + 0x1b8e38`) is at VA `0x200`. STATED LIMITATION: the base is degenerate
(kernel half), not the image's own addresses; a realistic base needs a multi-leaf `ChainLayout`
in IsaWitness (surge's estimate 3-4 h).
Page offsets (= VAs):
* `0x000..0x010`: W1's seal prefix (surge's; untouched);
* `0x200..0x2e4`: isCanonical's 57 words;
* `0x400..0x448`: the argument object: header `m_rc = 1`, tag 0, then 8 zero limbs (scalar 0);
* `0xec0..0xf00`: isCanonical's own frame (zero; on the present page, so warm);
* `0xf00..0xf10`: the caller's frame record (= entry `x29` = entry SP): saved FP 0 (chain end),
  saved LR `iscLb + Facts.sealOff (mod 2^64)` (so `Sealed iscLb Facts.sealOff` at the entry).
Entry registers: PC `0x200`, `x0 = 0x400`, `x29 = SP = 0xf00` (16-aligned), `x30 = iscRet`
(outside the 228 code bytes; l6 places the post-call code), BTYPE 0.
-/
@[expose] public section
set_option autoImplicit false

namespace CertiFFI.Programs.Signer.Runtime.IscPlant

/-- The witness load base, wrapped: `0x200 − Facts.isCanonicalOff (mod 2^64)`. -/
def iscLb : Nat := (2 ^ 64 + 0x200 - Facts.isCanonicalOff) % 2 ^ 64

/-- isCanonical's entry VA: `iscLb + Facts.isCanonicalOff (mod 2^64)` = `0x200`. -/
def iscVA : Nat := (iscLb + Facts.isCanonicalOff) % 2 ^ 64

/-- The seal marker: `iscLb + Facts.sealOff (mod 2^64)` (generated `Facts` names, Doug D2177). -/
def sealLR : Nat := (iscLb + Facts.sealOff) % 2 ^ 64

/-- The return address of the planted call (post-call code; l6 may move it, outside the code). -/
def iscRet : Nat := 0x10

/-- historical: the 57 code words of `Scalar.isCanonical` in v1 07fea54d (this deferred plant is imported by no
module; the live words are `PremiseM2.isCanonicalCode`, generated from the pinned image d69f2a75). -/
def iscCode : List Nat :=
  [0xa940a408, 0xa941ac0a, 0xa942b40c, 0xaa09010f, 0xaa0b0150, 0xaa1001f0, 0xa943bc0e, 0xaa0d0191,
   0xaa0e0231, 0xaa110210, 0xaa0f0210, 0xf2607e1f, 0x54000060, 0x2a1f03e0, 0xd65f03c0, 0xa9bc7bfd,
   0xf9000bf7, 0xa90257f6, 0xa9034ff4, 0x910003fd, 0x52800500, 0xaa098114, 0xaa0b8155, 0xaa0d8196,
   0xaa0f81d7, 0x94055f8b, 0xa900d414, 0xd000150a, 0x79400809, 0xf946cd4a, 0x52800028, 0xaa0003f3,
   0x29002408, 0xf9400141, 0xa901dc16, 0x97ffb0df, 0xb9400268, 0xaa0003f4, 0x71000509, 0x54000081,
   0xaa1303e0, 0x94041b96, 0x14000004, 0x7100091f, 0x5400012b, 0xb9000269, 0xf100069f, 0x1a9f17e0,
   0xa9434ff4, 0xf9400bf7, 0xa94257f6, 0xa8c47bfd, 0xd65f03c0, 0x34ffff28, 0xaa1303e0, 0x94041be4,
   0x17fffff6]

/-- W1's page: PA base; its L3 descriptor made EL0 read-write and executable (AP[2:1] = `01`,
UXN = PXN = 0; W11's attributes otherwise). -/
def pagePA : Nat := 0x20000
def pageDesc : Nat := pagePA + 0x743

/-- Offsets on the page: isCanonical's code, the object, the frame record. -/
def codeOff : Nat := 0x200
def objOff : Nat := 0x400
def recOff : Nat := 0xf00

/-- Byte `i` (little-endian) of the natural number `n`. -/
def byteOf (n i : Nat) : BitVec 8 := BitVec.ofNat 8 (n / 256 ^ i)

/-- **The planted byte at page offset `o`** (`none`: not planted; W1's `pageByte` falls
through, e.g. the seal prefix at `0..15`): the code, the object header (`m_rc = 1`, rest 0), zero
limbs, the zero frame, and the frame record (saved FP 0, saved LR `sealLR`). -/
def plantByte (o : Nat) : Option (BitVec 8) :=
  if codeOff ≤ o ∧ o < codeOff + 228 then
    some (byteOf (iscCode.getD ((o - codeOff) / 4) 0) ((o - codeOff) % 4))
  else if objOff ≤ o ∧ o < objOff + 8 then some (byteOf 1 (o - objOff))
  else if objOff + 8 ≤ o ∧ o < objOff + 72 then some 0
  else if recOff - 64 ≤ o ∧ o < recOff + 8 then some 0
  else if recOff + 8 ≤ o ∧ o < recOff + 16 then some (byteOf sealLR (o - recOff - 8))
  else none

/-- The entry register values (PC, `x0`, `x29`, SP, `x30`). -/
def entryPC : Nat := iscVA
def entryX0 : Nat := objOff
def entrySP : Nat := recOff
def entryX29 : Nat := entrySP
def entryX30 : Nat := iscRet

end CertiFFI.Programs.Signer.Runtime.IscPlant
