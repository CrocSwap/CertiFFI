/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Card.CTKernel.SharedPlacement
public import CertiFFI.Programs.Signer.Function.Card.CTKernel.KernelTransport
public import CertiFFI.Programs.Signer.Function.Card.CTKernel.KernelPageAddress
public import CertiFFI.Programs.Signer.Function.Runtime.EntryCard.Defs

/-! The code of the comparison and of the signing function has no cache instruction, no access to the floating-point
control registers, and no instruction with a floating-point or vector register. The words are those that the entry
conditions of the claims (`XL` and `CtSignX`) put into memory.

The bit patterns are written here by hand from Arm's encoding tables. Not shown here: which instructions ask the processor
model for a property in which a real processor differs from it. -/
@[expose] public section
namespace CertiFFI.Programs.Signer.Function.Card.InstructionKinds
open CertiFFI.Programs.Signer.Runtime CertiFFI.Programs.Signer.Runtime.EntryCard
open CertiFFI.Programs.Signer.Function.Card.CTKernel CertiFFI.Programs.Signer.Function.Card.EcdsaSign
open OSWitness.Standard OSWitness.Linux OSWitness.Contract OSWitness.Machine
open CertiFFI.Card.Interrupt.Entry
open CertiFFI.Card.OS.Standard (abiView)
open IsaWitness.Std (State)
open IsaWitness.Release.Export.CodeFetchView (codeWord)
set_option autoImplicit false
set_option maxRecDepth 40000

/-- The `n` bits of an instruction word from bit `lo` on, as a number. -/
def bits (w : BitVec 32) (lo n : Nat) : Nat := w.toNat / 2 ^ lo % 2 ^ n

/-- The system instructions that the code may have: reading and writing DIT, setting DIT or SSBS to a number, and SB.
Bits 0 to 4 of the first two name a general register, bits 8 to 11 of the next two are the number. -/
def allowedSystem (w : BitVec 32) : Bool :=
  bits w 5 27 == 0xd53b42a0 / 32 || bits w 5 27 == 0xd51b42a0 / 32 ||
  (bits w 12 20 == 0xd5034 && (bits w 0 8 == 0x5f || bits w 0 8 == 0x3f)) || w == 0xd50330ff#32

/-- Highest byte 0xd5: all system instructions, among them IC, DC, and MRS and MSR of every register. -/
def system (w : BitVec 32) : Bool := bits w 24 8 == 0xd5 && !allowedSystem w

/-- Bits 26 and 27 set: arithmetic, moves, loads and stores with floating-point and vector registers. -/
def floatOrVector (w : BitVec 32) : Bool := bits w 26 2 == 3

/-- Bits 27 and 28 clear: SVE, SME, and words that are no instruction. -/
def scalableOrNone (w : BitVec 32) : Bool := bits w 27 2 == 0

/-- The word is refused: a system instruction outside `allowedSystem`, or of one of the other two kinds. -/
def refused (w : BitVec 32) : Bool := system w || floatOrVector w || scalableOrNone w

/-- None of the first `n` words is refused. -/
def clean (n : Nat) (words : Nat → BitVec 32) : Bool := (List.range n).all fun i => !refused (words i)

theorem clean_iff {n : Nat} {words : Nat → BitVec 32} :
    clean n words = true ↔ ∀ i < n, refused (words i) = false := by
  simp [clean, List.all_eq_true]

/-- The four bytes of an instruction word, lowest first, are the bytes that it was put together from. -/
theorem byte_of_word (f : Nat → BitVec 8) (i : Nat) {j : Nat} (hj : j < 4) :
    (codeWord (f i) (f (i + 1)) (f (i + 2)) (f (i + 3))).extractLsb' (8 * j) 8 = f (i + j) := by
  apply BitVec.eq_of_getLsbD_eq
  intro b hb
  obtain rfl | rfl | rfl | rfl : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
  all_goals
    simp only [codeWord, BitVec.append_eq, BitVec.getLsbD_extractLsb', BitVec.getLsbD_cast, BitVec.getLsbD_append, hb,
      decide_true, Bool.true_and, Nat.add_zero]
    repeat' split
    all_goals first | omega | (congr 1; omega) | rfl

/-! ### The comparison -/

def comparisonByte (i : Nat) : BitVec 8 := ltbImg.code.getD i 0

def comparisonWord (i : Nat) : BitVec 32 :=
  codeWord (comparisonByte (4 * i)) (comparisonByte (4 * i + 1)) (comparisonByte (4 * i + 2)) (comparisonByte (4 * i + 3))

theorem comparison_length : ltbImg.code.length = 4 * 35 := by decide +kernel

theorem comparison_clean : clean 35 comparisonWord = true := by decide +kernel

/-- In every state in which the claims on the comparison start, the memory holds 35 instruction words from the first
instruction on, and none of them is refused. -/
theorem comparison {r : LaunchRecord} {e : LArgs} {k : LinuxK} {s : State} (start : XL r e k s) {i : Nat} (hi : i < 35) :
    ∃ w, refused w = false ∧ ∀ j < 4,
      (abiView (userSide s)).mem (r.base + ltbOff + BitVec.ofNat 64 (4 * i + j)) = some (w.extractLsb' (8 * j) 8) := by
  refine ⟨comparisonWord i, clean_iff.mp comparison_clean i hi, fun j hj => ?_⟩
  have lt : 4 * i + j < ltbImg.code.length := by rw [comparison_length]; omega
  have byte := (start.entry.code.2 (4 * i + j) lt).1
  have value : ltbImg.code[4 * i + j] = comparisonByte (4 * i + j) := by simp [comparisonByte, List.getD, lt]
  rw [value] at byte
  unfold comparisonWord
  rw [byte_of_word comparisonByte (4 * i) hj]
  exact byte

/-! ### Signing -/

theorem listings_clean : Shared.symbols.all (fun row => clean row.text.count row.text.words) = true := by decide +kernel

/-- Every word of the code lies in one of the functions. There is no gap between them. -/
theorem covered : (List.range (KernelImage.layout.textLen / 4)).all (fun j =>
    Shared.symbols.any fun row => decide (row.off ≤ 4 * j ∧ 4 * j < row.off + 4 * row.text.count)) = true := by decide +kernel

theorem length_aligned : KernelImage.layout.textLen % 4 = 0 := by decide +kernel

theorem signingWord {i : Nat} (align : i % 4 = 0) (hi : i < KernelImage.layout.textLen) :
    refused (imageWord KernelImage.image i) = false := by
  have := length_aligned
  have same : imageWord KernelImage.image i = imageWord witnessImage i := by
    letI := Load.signed
    unfold imageWord
    rw [KernelImage.textBytes i hi, KernelImage.textBytes (i + 1) (by omega), KernelImage.textBytes (i + 2) (by omega),
      KernelImage.textBytes (i + 3) (by omega)]
  obtain ⟨row, mem, range⟩ := List.any_eq_true.mp (List.all_eq_true.mp covered (i / 4) (List.mem_range.mpr (by omega)))
  have range := of_decide_eq_true range
  have aligned := row.proof.aligned
  have word := row.proof.wordsAt ((i - row.off) / 4) (by omega)
  rw [show row.off + 4 * ((i - row.off) / 4) = i by omega] at word
  rw [same, show imageWord witnessImage i = row.text.words ((i - row.off) / 4) from word]
  exact clean_iff.mp (List.all_eq_true.mp listings_clean row mem) _ (by omega)

/-- In every state in which the signing claims start, at every load address, no instruction word of the code in memory is
refused. `i` is the distance from the start of the code in bytes. -/
theorem signing {page : Nat} {a : CtSignArgs} {F : ArmFull.Feature → Bool} {sk msg : Bytes 32} {nd : Option (Bytes 32)}
    {r : LaunchRecord} {k : LinuxK} {s : State}
    (start : CtSignX (KernelImage.layoutAt (KernelImage.pageBase page) (KernelImage.pageBase_aligned page)) a
      KernelImage.image F sk msg nd r k s)
    {i : Nat} (align : i % 4 = 0)
    (hi : i < (KernelImage.layoutAt (KernelImage.pageBase page) (KernelImage.pageBase_aligned page)).textLen) :
    ∃ w, refused w = false ∧ ∀ j < 4, IsaWitness.Std.Translate.el0ReadByte? s
      ((KernelImage.layoutAt (KernelImage.pageBase page) (KernelImage.pageBase_aligned page)).textBase +
        BitVec.ofNat 64 (i + j)) = some (w.extractLsb' (8 * j) 8) := by
  have hi' : i < KernelImage.layout.textLen := hi
  have := length_aligned
  refine ⟨_, signingWord align hi', fun j hj => ?_⟩
  rw [start.user.codeBytes (i + j) (show i + j < KernelImage.layout.textLen by omega)]
  unfold imageWord
  rw [byte_of_word KernelImage.image.codeByte i hj]

end CertiFFI.Programs.Signer.Function.Card.InstructionKinds
end
