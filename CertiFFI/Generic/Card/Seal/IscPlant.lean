/- SPDX-License-Identifier: Apache-2.0 -/
module
/-!
# CertiFFI.Generic.Card.Seal.IscPlant (row V witness: the isCanonical planting; DEFINITIONS ONLY)

The pages that runC's initial state `stP` (surge W1, `W1State.byteP`) carries so that the run can
make one post-seal isCanonical entry (the D2049 witness of `iscBehaviour`; l6-contract W4, surge
06:16Z: by construction, not by a frame lemma). surge extends `byteP` and the RAM list with these
and re-runs W1State / W1Start / W1Cycle.

Layout at l6-contract's witness load base `iscLb = 0x10000` (CONTRACT-BUILD-PLAN-l6 §2), so every
address is the signer image's own: isCanonical at `iscLb + 0x1b8e38`, the seal marker
`iscLb + 0x12e91c`. Both new VA pages are in W11's one L3 table (PA `0x3000`, VA `[0, 2 MiB)`):
* code page: VA `0x1c8000` → PA `0x22000`, EL0 read-only and executable (W11's code-page
  descriptor attributes `0x7c3`); isCanonical's 57 words at page offset `0xe38`
  (VA `0x1c8e38`, 228 bytes, to `0x1c8f1c`). L3 entry `0x1c8` at PA `0x3e40`.
* data page: VA `0x1f0000` → PA `0x23000`, EL0 read-write, never executable (AP[2:1] = `01`,
  UXN and PXN: `0x0060000000000743`). L3 entry `0x1f0` at PA `0x3f80`. It holds:
  - the argument object at `0x1f0000`, 72 bytes: header `m_rc = 1`, tag 0, then 8 zero limbs
    (the scalar 0, canonical);
  - the caller's frame record at `0x1f0f00` (= entry `x29` = entry SP): saved FP 0 (chain end),
    saved LR `iscLb + 0x12e91c` (so `Sealed iscLb 0x12e91c` at the entry);
  - isCanonical's own frame `[0x1f0ec0, 0x1f0f00)` (zero, warm: on a mapped, present page).
* entry registers: PC `0x1c8e38`, `x0 = 0x1f0000`, `x29 = SP = 0x1f0f00` (16-aligned),
  `x30 = iscRet` (outside the 228 code bytes; l6 places the post-call code), BTYPE 0.
PAs `0x22000..0x24000` are new RAM (outside W11's `[0, 0x4000) ∪ [0x20000, 0x21000)`); the two
descriptor slots lie in W11's table page (bytes now zero, as W11 sets only each page's first 8).
-/
@[expose] public section
set_option autoImplicit false

namespace CertiFFI.Generic.Card.Seal.IscPlant

/-- The witness load base (l6-contract's plan). -/
def iscLb : Nat := 0x10000

/-- isCanonical's entry VA: `iscLb + 0x1b8e38`. -/
def iscVA : Nat := iscLb + 0x1b8e38

/-- The seal marker: `iscLb + 0x12e91c`. -/
def sealLR : Nat := iscLb + 0x12e91c

/-- The return address of the planted call (post-call code; l6 may move it, outside the code). -/
def iscRet : Nat := 0x10

/-- The 57 code words of `Scalar.isCanonical` in 07fea54d (`PremiseM2.isCanonicalCode`). -/
def iscCode : List Nat :=
  [0xa940a408, 0xa941ac0a, 0xa942b40c, 0xaa09010f, 0xaa0b0150, 0xaa1001f0, 0xa943bc0e, 0xaa0d0191,
   0xaa0e0231, 0xaa110210, 0xaa0f0210, 0xf2607e1f, 0x54000060, 0x2a1f03e0, 0xd65f03c0, 0xa9bc7bfd,
   0xf9000bf7, 0xa90257f6, 0xa9034ff4, 0x910003fd, 0x52800500, 0xaa098114, 0xaa0b8155, 0xaa0d8196,
   0xaa0f81d7, 0x94055f8b, 0xa900d414, 0xd000150a, 0x79400809, 0xf946cd4a, 0x52800028, 0xaa0003f3,
   0x29002408, 0xf9400141, 0xa901dc16, 0x97ffb0df, 0xb9400268, 0xaa0003f4, 0x71000509, 0x54000081,
   0xaa1303e0, 0x94041b96, 0x14000004, 0x7100091f, 0x5400012b, 0xb9000269, 0xf100069f, 0x1a9f17e0,
   0xa9434ff4, 0xf9400bf7, 0xa94257f6, 0xa8c47bfd, 0xd65f03c0, 0x34ffff28, 0xaa1303e0, 0x94041be4,
   0x17fffff6]

/-- Code page: VA and PA bases, and isCanonical's offset in it. -/
def codeVA : Nat := 0x1c8000
def codePA : Nat := 0x22000
def codeOff : Nat := 0xe38

/-- Data page: VA and PA bases; the object, the frame record (entry `x29` = SP). -/
def dataVA : Nat := 0x1f0000
def dataPA : Nat := 0x23000
def objOff : Nat := 0
def recOff : Nat := 0xf00

/-- The L3 descriptors (W11's table page is PA `0x3000`) and their slots. -/
def codeDesc : Nat := codePA + 0x7c3
def dataDesc : Nat := 0x0060000000000743 + dataPA
def codeSlot : Nat := 0x3000 + 8 * (codeVA / 4096)
def dataSlot : Nat := 0x3000 + 8 * (dataVA / 4096)

/-- Byte `i` (little-endian) of the natural number `n`. -/
def byteOf (n i : Nat) : BitVec 8 := BitVec.ofNat 8 (n / 256 ^ i)

/-- The code page's byte at offset `o`. -/
def codeByte (o : Nat) : BitVec 8 :=
  if codeOff ≤ o ∧ o < codeOff + 228 then
    byteOf (iscCode.getD ((o - codeOff) / 4) 0) ((o - codeOff) % 4)
  else 0

/-- The data page's byte at offset `o`: the object header (`m_rc = 1`, rest 0), zero limbs, the
frame record (saved FP 0, saved LR `sealLR`), zero elsewhere (the frame included). -/
def dataByte (o : Nat) : BitVec 8 :=
  if objOff ≤ o ∧ o < objOff + 8 then byteOf 1 (o - objOff)
  else if recOff + 8 ≤ o ∧ o < recOff + 16 then byteOf sealLR (o - recOff - 8)
  else 0

/-- **The planted bytes by PA** (`none`: not planted; surge's `byteP` falls through). -/
def plantByte (x : Nat) : Option (BitVec 8) :=
  if x / 4096 = codePA / 4096 then some (codeByte (x % 4096))
  else if x / 4096 = dataPA / 4096 then some (dataByte (x % 4096))
  else if codeSlot ≤ x ∧ x < codeSlot + 8 then some (byteOf codeDesc (x - codeSlot))
  else if dataSlot ≤ x ∧ x < dataSlot + 8 then some (byteOf dataDesc (x - dataSlot))
  else none

/-- The new RAM: the two planted pages. -/
def plantRam : List Nat := (List.range 8192).map (codePA + ·)

/-- The entry register values (PC, `x0`, `x29`, SP, `x30`). -/
def entryPC : Nat := iscVA
def entryX0 : Nat := dataVA + objOff
def entrySP : Nat := dataVA + recOff
def entryX29 : Nat := entrySP
def entryX30 : Nat := iscRet

end CertiFFI.Generic.Card.Seal.IscPlant
