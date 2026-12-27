/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Card.InstructionKinds
public import CertiFFI.Programs.Signer.Function.Runtime.Defs.SealLauncher
public import CertiFFI.Programs.Signer.Function.Runtime.Proofs.SignerProcessFrame
public import OSWitness.Standard.Covered

/-! For 51 system calls our Linux rules don't say everything that Linux does (`uncoveredCalls`). The record of a run may
end at such a call as "not covered".

* The code of the comparison and of the signing function has no instruction that calls the kernel (`comparison`,
  `signing`). So neither function makes a system call itself.
* While the program is sealed, its filter kills the process at each of the 51 calls. So no event there ends as "not
  covered" (`sealed_event`).

Not shown here: that the program makes none of the 51 calls between its start and the seal. -/
@[expose] public section
namespace CertiFFI.Programs.Signer.Function.Card.SystemCalls
open CertiFFI.Programs.Signer.Runtime CertiFFI.Programs.Signer.Runtime.EntryCard
open CertiFFI.Programs.Signer.Function.Card.CTKernel CertiFFI.Programs.Signer.Function.Card.EcdsaSign
open CertiFFI.Programs.Signer.Function.Card.InstructionKinds
open CertiFFI.Programs.Signer.Function.Deploy
open OSWitness.Standard OSWitness.Linux OSWitness.Contract OSWitness.Machine
open CertiFFI.Card.Interrupt.Entry
open CertiFFI.Card.OS.Standard (abiView)
open IsaWitness.Std (State)
set_option autoImplicit false
set_option maxRecDepth 40000

/-- Highest byte 0xd4: SVC, which makes a system call, and also HVC, SMC, BRK, HLT and DCPS. -/
def callsOut (w : BitVec 32) : Bool := bits w 24 8 == 0xd4

/-- The check can fail: it finds `svc #0`, `hvc #0`, `smc #0` and `brk #0`, and it passes `ret`. -/
theorem callsOut_finds : callsOut 0xd4000001#32 ∧ callsOut 0xd4000002#32 ∧ callsOut 0xd4000003#32 ∧
    callsOut 0xd4200000#32 ∧ callsOut 0xd65f03c0#32 = false := by decide

/-! ### The code -/

theorem comparison_words : (List.range 35).all (fun i => !callsOut (comparisonWord i)) = true := by decide +kernel

/-- In every state in which the claims on the comparison start, the memory holds 35 instruction words from the first
instruction on, and none of them calls the kernel. -/
theorem comparison {r : LaunchRecord} {e : LArgs} {k : LinuxK} {s : State} (start : XL r e k s) {i : Nat} (hi : i < 35) :
    ∃ w, callsOut w = false ∧ ∀ j < 4,
      (abiView (userSide s)).mem (r.base + ltbOff + BitVec.ofNat 64 (4 * i + j)) = some (w.extractLsb' (8 * j) 8) := by
  refine ⟨comparisonWord i, by simpa using List.all_eq_true.mp comparison_words i (List.mem_range.mpr hi), fun j hj => ?_⟩
  have lt : 4 * i + j < ltbImg.code.length := by rw [comparison_length]; omega
  have byte := (start.entry.code.2 (4 * i + j) lt).1
  have value : ltbImg.code[4 * i + j] = comparisonByte (4 * i + j) := by simp [comparisonByte, List.getD, lt]
  rw [value] at byte
  unfold comparisonWord
  rw [byte_of_word comparisonByte (4 * i) hj]
  exact byte

theorem listings : Shared.symbols.all (fun row => (List.range row.text.count).all fun i => !callsOut (row.text.words i)) =
    true := by decide +kernel

theorem signingWord {i : Nat} (align : i % 4 = 0) (hi : i < KernelImage.layout.textLen) :
    callsOut (imageWord KernelImage.image i) = false := by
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
  simpa using List.all_eq_true.mp (List.all_eq_true.mp listings row mem) _ (List.mem_range.mpr (by omega))

/-- In every state in which the signing claims start, at every load address, no instruction word of the code in memory
calls the kernel. `i` is the distance from the start of the code in bytes. -/
theorem signing {page : Nat} {a : CtSignArgs} {F : ArmFull.Feature → Bool} {sk msg : Bytes 32} {nd : Option (Bytes 32)}
    {r : LaunchRecord} {k : LinuxK} {s : State}
    (start : CtSignX (KernelImage.layoutAt (KernelImage.pageBase page) (KernelImage.pageBase_aligned page)) a
      KernelImage.image F sk msg nd r k s)
    {i : Nat} (align : i % 4 = 0)
    (hi : i < (KernelImage.layoutAt (KernelImage.pageBase page) (KernelImage.pageBase_aligned page)).textLen) :
    ∃ w, callsOut w = false ∧ ∀ j < 4, IsaWitness.Std.Translate.el0ReadByte? s
      ((KernelImage.layoutAt (KernelImage.pageBase page) (KernelImage.pageBase_aligned page)).textBase +
        BitVec.ofNat 64 (i + j)) = some (w.extractLsb' (8 * j) 8) := by
  have hi' : i < KernelImage.layout.textLen := hi
  have := length_aligned
  refine ⟨_, signingWord align hi', fun j hj => ?_⟩
  rw [start.user.codeBytes (i + j) (show i + j < KernelImage.layout.textLen by omega)]
  unfold imageWord
  rw [byte_of_word KernelImage.image.codeByte i hj]

/-! ### The sealed program -/

theorem allowed_covered : ∀ c ∈ uncoveredCalls, c.nr < 2 ^ 32 ∧ c.nr ∉ ([94, 64, 98, 22] : List Nat) ∧
    c.nr ∉ seccompStrictAllowed := by decide +kernel

/-- While the program is sealed, no event ends as "not covered". -/
theorem sealed_event {vvar vdso : VA} {tid : Nat} {k : LinuxK} (sealed : SealedK T3.sealLauncher tid k) {s t : State}
    {thread : Nat} : ¬ (linuxOS vvar vdso CertiFFI.Deploy.Seccomp.seccompFa).Event s t k thread
      (.terminal .notCovered) := by
  intro event
  obtain ⟨-, -, ⟨c, mem, number⟩, passes⟩ := Covered.event_notCovered event
  obtain ⟨bound, other, strict⟩ := allowed_covered c mem
  have filters : k.seccompFilters = [SignerV1Filter.v2Prog] := sealed.filter
  rw [← number] at passes
  unfold linuxSeccomp at passes
  rw [ite_eq_right strict, filters] at passes
  have killed : CertiFFI.Deploy.Seccomp.seccompFa [SignerV1Filter.v2Prog] c.nr (callArgs (userSide t)) = .killProcess :=
    Classical.byContradiction fun live => other (SignerProcessFrame.policy c.nr bound _ live)
  rw [killed] at passes
  split at passes
  · rcases passes with h | h <;> cases h
  · rcases passes with h | h <;> simp at h

end CertiFFI.Programs.Signer.Function.Card.SystemCalls
end
