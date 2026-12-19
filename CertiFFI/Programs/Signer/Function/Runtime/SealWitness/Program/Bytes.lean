/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Runtime.Defs.SealX
public import CertiFFI.Programs.Signer.Function.Runtime.SealWitness.Program.Map
public import CertiFFI.Programs.Signer.Function.Runtime.SealWitness.Program.Relative

@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Runtime.Seal.ProgramWitness
open OSWitness.Standard OSWitness.Linux OSWitness.Contract OSWitness.Machine
open OSWitness.Standard.SealHardware OSWitness.Standard.V1ProcessFrame OSWitness.Deploy
open CertiFFI.Programs.Signer.Function.Card.LessThanBit CertiFFI.Card.Runtime
open IsaWitness.Std (State)
open IsaWitness.Chip IsaWitness.Chip.GB10
open CertiFFI.Card.OS.Standard.Call
set_option autoImplicit false

def fileByte (h : String) (i : Nat) : BitVec 8 := (hexByteAt h i).getD 0

def pointer (off : Nat) : VA := BitVec.ofNat 64 (bias + off)
def octet (w : VA) (i : Nat) : BitVec 8 := w.extractLsb' (8 * i) 8

def relro (i : Nat) : BitVec 8 :=
  let off := Facts.load2Vaddr + i
  match relative.find? (fun p => decide (p.1 ≤ off ∧ off < p.1+8)) with
  | some p => octet (pointer p.2) (off - p.1)
  | none => if i < Facts.load2Filesz then fileByte SignerImage.seg2 i else 0

def contextByte (i : Nat) : BitVec 8 :=
  if i < 192 then fileByte SignerImage.seg0 (contextInit + i)
  else if i < 200 then 0
  else if i < 232 then relro (callback1 - Facts.load2Vaddr + (i - 200))
  else if i = 232 then 1 else 0

/-- Synthetic incoming main frame terminates with a null ancestor. -/
def frameByte (i : Nat) : BitVec 8 :=
  if 144 ≤ i ∧ i < 152 then octet 0x7000f190 (i - 144)
  else if 152 ≤ i ∧ i < 160 then octet (pointer wrapperReturn) (i - 152)
  else if 160 ≤ i ∧ i < 168 then octet 0x20010000 (i - 160)
  else if 336 ≤ i ∧ i < 352 then fileByte SignerImage.seg0 (dataLo + (i - 336))
  else if 352 ≤ i ∧ i < 368 then fileByte SignerImage.seg0 (dataHi + (i - 352))
  else if 368 ≤ i ∧ i < 384 then fileByte SignerImage.seg0 (messageLo + (i - 368))
  else if 384 ≤ i ∧ i < 400 then fileByte SignerImage.seg0 (messageHi + (i - 384))
  else 0

def tlsByte (i : Nat) : BitVec 8 :=
  if 0x810 ≤ i ∧ i < 0x818 then octet 0x20060000 (i - 0x810)
  else if 0x828 ≤ i ∧ i < 0x830 then octet 0x20060000 (i - 0x828)
  else if i = 0x820 ∨ i = 0x1e8 ∨ i = 0x1e0 then 1 else 0

def l2Entry (i : Nat) : VA :=
  if i = 1 then 0x20000000 else if i = 3 then 0x20020000
  else if i = 5 then 0x20040000 else 0

def heapWord (n : Nat) : VA :=
  if n = 0x20000000 ∨ n = 0x20020000 ∨ n = 0x20040000 then 0x50000800
  else if n = 0x20020008 then 0x20030000
  else if n = 0x20020010 then 8
  else if n = 0x20020018 then 0x20030070
  else if n = 0x20030000 then 0x20030038
  else if n = 0x20040008 then 0x20050000
  else if n = 0x20040010 then 1
  else if n = 0x20050000 then 0x20050050
  else if n = 0x20060150 then 0x20020000
  else if n = 0x20060140 then 0x20040000
  else if n = 0x30000008 then 0x30020000
  else if 0x30020000 ≤ n ∧ n < 0x30030000 then l2Entry ((n - 0x30020000) / 8)
  else 0

def globalByte (off : Nat) : BitVec 8 :=
  if Facts.dataSlot ≤ off ∧ off < Facts.dataSlot + 8 then
    octet (pointer Facts.dataSlot.value) (off - Facts.dataSlot)
  else if Facts.miPageMapOff ≤ off ∧ off < Facts.miPageMapOff + 8 then
    octet 0x30000000 (off - Facts.miPageMapOff)
  else if SealFacts.maxAddressOff ≤ off ∧ off < SealFacts.maxAddressOff + 8 then
    octet (BitVec.ofNat 64 (2^43)) (off - SealFacts.maxAddressOff)
  else if off = runtimeOnce then 2
  else if off = runtimeThread ∨ off = pthreadKeys + 16 then 1
  else 0

def virtualByte (v : VA) : BitVec 8 :=
  let n := v.toNat
  let off := n - bias
  if n < bias then 0
  else if off < Facts.load0Filesz then fileByte SignerImage.seg0 off
  else if Facts.load1Vaddr ≤ off ∧ off < Facts.load1Vaddr + Facts.load1Filesz then
    fileByte SignerImage.seg1 (off - Facts.load1Vaddr)
  else if Facts.load2Vaddr ≤ off ∧ off < Facts.load2Vaddr + Facts.load2Memsz then
    relro (off - Facts.load2Vaddr)
  else if n < 0x20000000 then globalByte off
  else if 0x20010000 ≤ n ∧ n < 0x20010000 + 240 then contextByte (n - 0x20010000)
  else if n < 0x40000000 then octet (heapWord (n / 8 * 8)) (n % 8)
  else if 0x50000000 ≤ n ∧ n < 0x50000840 then tlsByte (n - 0x50000000)
  else if 0x7000f000 ≤ n ∧ n < 0x7000f000 + 432 then frameByte (n - 0x7000f000)
  else 0

def Readback (s : State) : Prop := ReadbackOf virtualByte s

end CertiFFI.Programs.Signer.Runtime.Seal.ProgramWitness
end
