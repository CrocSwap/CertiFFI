/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Runtime.SealWitness.Arch.Inverse

@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Runtime.Seal.HighWitness
open ArchWitness ProgramWitness OSWitness.Machine OSWitness.Standard OSWitness.Deploy
open CertiFFI.Programs.Signer.Function.Card.LessThanBit
set_option autoImplicit false

/-- Start of the 2 GiB window that holds the program, its data and the thread area. -/
scoped notation "W" => (0xe19a13200000 : Nat)

/-- Start of the stack window: here the stack range of signer-v3 began in the start that is named at
`loadAddress`. -/
scoped notation "S" => (0xffffcb600000 : Nat)

/-- The two windows. -/
scoped notation "Inside(" u ")" => ((W ≤ u ∧ u < W + 2^31) ∨ (S ≤ u ∧ u < S + 2^21))

/-- Place of an address in the example's memory: the program window first, the stack window behind it.
Written as sums modulo 2^64, so that the kernel never counts down from a window address. -/
def place (u : Nat) : Nat :=
  if S ≤ u ∧ u < S + 2^21 then 0x80000000 + (0xffff000034a00000 + u) % 2^64
  else (0xffff1e65ece00000 + u) % 2^64

scoped notation "Δ(" u ")" => place u

theorem placeOf {u : Nat} (h : Inside(u)) :
    (W ≤ u ∧ u < W + 2^31 ∧ W + Δ(u) = u) ∨ (S ≤ u ∧ u < S + 2^21 ∧ S + Δ(u) = u + 0x80000000) := by
  unfold place; split <;> omega

/-- Rights by place: 33 stack pages behind the program window, and there no stack inside it. -/
def pageClass (p : Nat) : Option (Bool × Bool) :=
  if 0x80000000 ≤ p then if p < 0x80021000 then some (true,false) else none
  else if 0x70000000 ≤ p then none
  else ProgramWitness.pageClass p

theorem pageClass_program {p : Nat} (h : p < 0x70000000) :
    pageClass p = ProgramWitness.pageClass p := by
  unfold pageClass; rw [ite_eq_right (by omega),ite_eq_right (by omega)]

theorem pageClass_stack {p : Nat} (l : 0x80000000 ≤ p) (h : p < 0x80021000) :
    pageClass p = some (true,false) := by
  unfold pageClass; rw [ite_eq_left l,ite_eq_left h]

theorem notBoth {p : Nat} {w x : Bool} (pc : pageClass p = some (w,x)) : ¬ (w = true ∧ x = true) := by
  rintro ⟨rfl,rfl⟩
  unfold pageClass ProgramWitness.pageClass at pc
  (repeat' split at pc) <;> contradiction

/-- An address of the stack window, by distance from its start. -/
def stk (n : Nat) : VA := BitVec.ofNat 64 (S + n)

/-- An address of the program window, given by its distance from the window start. -/
def up (n : Nat) : VA := BitVec.ofNat 64 (W + n)

def upperRelro (i : Nat) : BitVec 8 :=
  let off := Facts.load2Vaddr + i
  match relative.find? (fun p => decide (p.1 ≤ off ∧ off < p.1+8)) with
  | some p => octet (up (bias + p.2)) (off - p.1)
  | none => if i < Facts.load2Filesz then fileByte SignerImage.seg2 i else 0

def upperContext (i : Nat) : BitVec 8 :=
  if 200 ≤ i ∧ i < 232 then upperRelro (callback1 - Facts.load2Vaddr + (i - 200))
  else contextByte i

def upperFrame (i : Nat) : BitVec 8 :=
  if 144 ≤ i ∧ i < 152 then octet (stk 0x1f190) (i - 144)
  else if 152 ≤ i ∧ i < 160 then octet (up (bias + wrapperReturn)) (i - 152)
  else if 160 ≤ i ∧ i < 168 then octet (up 0x20010000) (i - 160)
  else frameByte i

def upperTls (i : Nat) : BitVec 8 :=
  if 0x810 ≤ i ∧ i < 0x818 then octet (up 0x20060000) (i - 0x810)
  else if 0x828 ≤ i ∧ i < 0x830 then octet (up 0x20060000) (i - 0x828)
  else tlsByte i

/-- Heap words: 0, 1 and 8 are numbers, every other word is a pointer and moves with the window. -/
def upperHeap (n : Nat) : VA :=
  let w := heapWord n
  if w.toNat < 4096 then w else up w.toNat

def upperGlobal (off : Nat) : BitVec 8 :=
  if Facts.dataSlot ≤ off ∧ off < Facts.dataSlot + 8 then
    octet (up (bias + Facts.dataSlot.value)) (off - Facts.dataSlot)
  else globalByte off

/-- The two inputs in the caller's frame: the secret key 1 and, as message, the bytes 0 to 31. -/
def inputByte (i : Nat) : BitVec 8 := if i < 31 then 0 else if i = 31 then 1 else BitVec.ofNat 8 (i - 32)

/-- Memory of the process by place: the bytes of the landed example with every stored pointer moved
along, and the inputs on the stack. -/
def highByte (r : VA) : BitVec 8 :=
  let n := r.toNat
  let off := n - bias
  if n < bias then 0
  else if off < Facts.load0Filesz then fileByte SignerImage.seg0 off
  else if Facts.load1Vaddr ≤ off ∧ off < Facts.load1Vaddr + Facts.load1Filesz then
    fileByte SignerImage.seg1 (off - Facts.load1Vaddr)
  else if Facts.load2Vaddr ≤ off ∧ off < Facts.load2Vaddr + Facts.load2Memsz then
    upperRelro (off - Facts.load2Vaddr)
  else if n < 0x20000000 then upperGlobal off
  else if 0x20010000 ≤ n ∧ n < 0x20010000 + 240 then upperContext (n - 0x20010000)
  else if n < 0x40000000 then octet (upperHeap (n / 8 * 8)) (n % 8)
  else if 0x50000000 ≤ n ∧ n < 0x50000840 then upperTls (n - 0x50000000)
  else if 0x8001f000 ≤ n ∧ n < 0x8001f000 + 432 then upperFrame (n - 0x8001f000)
  else if 0x8001f200 ≤ n ∧ n < 0x8001f240 then inputByte (n - 0x8001f200)
  else 0

/-- The load address of the signer: the one Linux gave signer-v3 when we started it on a GB10 on
24 December 2026, with random addresses on, and stopped it before its first instruction. -/
theorem loadAddress : up bias = 0xe19a13600000#64 := by decide +kernel

end CertiFFI.Programs.Signer.Runtime.Seal.HighWitness
end
