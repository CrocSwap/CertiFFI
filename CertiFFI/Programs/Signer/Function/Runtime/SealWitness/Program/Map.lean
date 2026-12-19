/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Runtime.Defs.SealX
public import CertiFFI.Programs.Signer.Function.Runtime.SealWitness.Program.Pins

@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Runtime.Seal.ProgramWitness
open OSWitness.Standard OSWitness.Linux OSWitness.Contract OSWitness.Machine
open OSWitness.Standard.SealHardware OSWitness.Standard.V1ProcessFrame OSWitness.Deploy
open CertiFFI.Programs.Signer.Function.Card.LessThanBit CertiFFI.Card.Runtime
open IsaWitness.Std (State)
open IsaWitness.Chip IsaWitness.Chip.GB10
open CertiFFI.Card.OS.Standard.Call
set_option autoImplicit false

/-- Round the two endpoints outwards, keeping page bases in byte units. -/
def covers (start size p : Nat) : Prop :=
  start / 4096 * 4096 ≤ p ∧ p < (start + size + 4095) / 4096 * 4096

instance (start size p : Nat) : Decidable (covers start size p) := by
  unfold covers
  infer_instance

/-- Synthetic program pages. The environment mappings belong to the OS side. -/
def pageClass (p : Nat) : Option (Bool × Bool) :=
  if 0x80000000 ≤ p then none
  else if covers (bias + Facts.load0Vaddr) Facts.load0Memsz p ∨
     covers (bias + Facts.load2Vaddr) Facts.load2Memsz p then some (false, false)
  else if covers (bias + Facts.load1Vaddr) Facts.load1Memsz p then some (false, true)
  else if covers (bias + Facts.dataSlot) 8 p ∨
          covers (bias + Facts.miPageMapOff) 8 p ∨
          covers (bias + SealFacts.maxAddressOff) 8 p ∨
          covers (bias + Facts.mi.processHeapMain + SealFacts.counterOff)
            (SealFacts.stride * SealFacts.lastBin + 8) p ∨
          covers (bias + runtimeOnce) 4 p ∨ covers (bias + runtimeThread) 4 p ∨
          covers (bias + pthreadKeys + 16) 8 p ∨
          covers 0x20000000 4096 p ∨ covers 0x20010000 4096 p ∨
          covers 0x20020000 4096 p ∨ covers 0x20030000 4096 p ∨
          covers 0x20040000 4096 p ∨ covers 0x20050000 4096 p ∨
          covers 0x20060000 4096 p ∨ covers 0x30000000 0x30000 p ∨
          covers 0x50000000 4096 p ∨ covers 0x70000000 0x10000 p
       then some (true, false)
  else none

def page (v : VA) : Nat := v.toNat / 4096 * 4096
def mapped (v : VA) : Prop := (pageClass (page v)).isSome = true
def wr (v : VA) : Bool := ((pageClass (page v)).getD (false, false)).1
def ex (v : VA) : Bool := ((pageClass (page v)).getD (false, false)).2

theorem mapped_low {v : VA} (h : mapped v) : v.toNat < 0x80000000 := by
  unfold mapped pageClass page at h
  split at h
  · contradiction
  · omega

def phys (p : Nat) : Option VA :=
  if 0x400000000 ≤ p ∧ p < 0x500000000 then some (BitVec.ofNat 64 (p - 0x400000000))
  else none

def ReadbackOf (data : VA → BitVec 8) (s : State) : Prop :=
  ∀ v : VA, mapped v → userMem s v = some (data v) ∧
    ∃ m, userMap s v = some m ∧ m.pa = 0x400000000 + v.toNat ∧
      m.perms.read = true ∧ m.perms.write = wr v ∧ m.perms.exec = ex v ∧
      s.mem.get? m.pa = some (data v) ∧
      (ex v = true → IsaWitness.Std.Translate.el0FetchPA? s v = some m.pa)

end CertiFFI.Programs.Signer.Runtime.Seal.ProgramWitness
end
