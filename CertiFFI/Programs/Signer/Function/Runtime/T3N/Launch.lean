/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Step.Export.L6MappedPage
public import CertiFFI.Programs.Signer.Function.Runtime.Defs.SignerFacts
public import OSWitness.Standard.V1Abi
/-!
# `T3N.Launch`: the xN launch state at the signer's real entry (D2469 T3, piece N1)

A synthesized launch state for the never-sealing arm. It hosts the pinned signer image's ENTRY
page at a realistic load base: recording c's base `0xffffe3a00000`, so the entry is
`0xffffe3b2e0c0`.
- Registers: IsaWitness's GB10 VHE host witness `vheWitness (-1)`. Its TCR_EL2 already has
  HA = HD = 1, T0SZ = 16, 4 KiB granule; TCR2_EL2 = 0 (HAFT, bit 11, clear).
- W11's MDSCR_EL1, plus the four PAuth enables in SCTLR_EL2 (EnIA, EnIB, EnDA, EnDB; D-IDVIEW).
- PC at the ELF entry; SP_EL0 at recording c's initial SP.
- Memory: a 4-level TTBR0 chain at PA 0x0-0x3fff mapping the entry page
  (L0 0x1ff, L1 0x1ff, L2 0x11d, L3 0x12e) to PA 0x20000, with W11's leaf attributes.
  The code page holds the image bytes `ProgramFacts.stored` at that page (the generated
  `chunkByteAt` data), and zero outside the image.
Other image pages, the stack page, vvar/vdso and the kernel record are later pieces (N2, N5).
-/
@[expose] public noncomputable section
open Sail ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.ModelIface.Step.Leak.L3A.Mapped
namespace CertiFFI.Programs.Signer.Runtime.T3N
set_option autoImplicit false

/-- The load base (recording c, `splice-m6/c/early.txt`). -/
abbrev base : BitVec 64 := 0xffffe3a00000#64
/-- The ELF entry at `base` (`Facts.entryOff = 0x12e0c0`). -/
abbrev entry : BitVec 64 := base + BitVec.ofNat 64 SignerFacts.lessThanBit.entryOff
/-- The entry page's VA. -/
abbrev entryPage : Nat := 0xffffe3b2e000
/-- The initial SP (recording c, snapshot start0). -/
abbrev sp0 : BitVec 64 := 0xfffffffffdf0#64

/-- The image byte at VA `va` (zero outside the image). -/
def imgByte (va : Nat) : BitVec 8 :=
  (SignerFacts.lessThanBit.stored base (BitVec.ofNat 64 va)).getD 0

/-- Table slots: (PA, descriptor). -/
def tableSlots : List (Nat × BitVec 64) :=
  [(0x0000 + 8 * 0x1ff, 0x1003#64), (0x1000 + 8 * 0x1ff, 0x2003#64),
   (0x2000 + 8 * 0x11d, 0x3003#64), (0x3000 + 8 * 0x12e, 0x207c3#64)]

/-- The byte at PA `x`: a table descriptor byte, a code-page byte, or zero. -/
def byte (x : Nat) : BitVec 8 :=
  match tableSlots.find? (fun (a, _) => a ≤ x ∧ x < a + 8) with
  | some (a, d) => d.extractLsb' ((x - a) * 8) 8
  | none => if 0x20000 ≤ x ∧ x < 0x21000 then imgByte (entryPage + (x - 0x20000)) else 0

/-- The backed PAs: the four table pages and the code page. -/
def ram : List Nat := List.range 0x4000 ++ (List.range 4096).map (0x20000 + ·)

/-- SCTLR_EL2 with the PAuth enables (EnIA 31, EnIB 30, EnDA 27, EnDB 13) set. -/
def sctlrPac (v : BitVec 64) : BitVec 64 :=
  v ||| (1#64 <<< 31) ||| (1#64 <<< 30) ||| (1#64 <<< 27) ||| (1#64 <<< 13)

/-- **The xN launch state.** -/
def launch : State :=
  let s := vheWitness (-1)
  let bank := (s.regs.bank_BitVec_64.set .MDSCR_EL1 0x1000#64).set .SCTLR_EL2
    (sctlrPac (s.regs.bank_BitVec_64 .SCTLR_EL2))
  { s with
    regs := { s.regs with bank_BitVec_64 := bank, SP_EL0 := sp0, _PC := entry }
    mem := ram.foldl (fun m x => m.insert x (byte x)) ∅ }

/-- The entry words in the code page (PA `0x200c0`): NOP, MOV X29 #0, MOV X30 #0, MOV X5 X0. These
are recording c's words, read from the generated image data. -/
theorem code_entry :
    [byte 0x200c0, byte 0x200c1, byte 0x200c2, byte 0x200c3,
     byte 0x200c4, byte 0x200c5, byte 0x200c6, byte 0x200c7,
     byte 0x200c8, byte 0x200c9, byte 0x200ca, byte 0x200cb,
     byte 0x200cc, byte 0x200cd, byte 0x200ce, byte 0x200cf] =
    [0x1f#8, 0x20#8, 0x03#8, 0xd5#8, 0x1d#8, 0x00#8, 0x80#8, 0xd2#8,
     0x1e#8, 0x00#8, 0x80#8, 0xd2#8, 0xe5#8, 0x03#8, 0x00#8, 0xaa#8] := by
  decide +kernel

theorem entry_eq : entry = 0xffffe3b2e0c0#64 := by decide +kernel

theorem pc_launch : launch.regs._PC = 0xffffe3b2e0c0#64 := by
  simp only [launch]; exact entry_eq

/-- TCR_EL2: HA (39) = HD (40) = 1, T0SZ = 16. (HAFT is TCR2_EL2 bit 11: `tcr2_launch`.) -/
theorem tcr_launch : let t := launch.regs.bank_BitVec_64 .TCR_EL2
    t.getLsbD 39 = true ∧ t.getLsbD 40 = true ∧ t.extractLsb' 0 6 = 16#6 := by
  decide +kernel

/-- SCTLR_EL2: the four PAuth enables are set. -/
theorem pac_launch : let v := launch.regs.bank_BitVec_64 .SCTLR_EL2
    v.getLsbD 31 = true ∧ v.getLsbD 30 = true ∧ v.getLsbD 27 = true ∧ v.getLsbD 13 = true := by
  decide +kernel

theorem el0_launch : launch.regs.PSTATE.EL = 0#2 := by decide +kernel

/-- TCR2_EL2 bit 11 (HAFT in TCR2) is clear. -/
theorem tcr2_launch : (launch.regs.bank_BitVec_64 .TCR2_EL2).getLsbD 11 = false := by
  decide +kernel

theorem x29_launch :
    (OSWitness.Standard.abiView (OSWitness.Contract.userSide launch)).gpr 29 = 0#64 := by
  decide +kernel

/-- The code page leaf (`0x207c3`): AP[2] = 1 (read-only), AF = 1, DBM (bit 51) clear, so no
hardware dirty-state update makes it writable. -/
theorem leaf_rdonly : (0x207c3#64).getLsbD 51 = false ∧ (0x207c3#64).getLsbD 7 = true ∧
    (0x207c3#64).getLsbD 10 = true := by decide
end CertiFFI.Programs.Signer.Runtime.T3N
