/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Step.Export.MappedWitness
public import CertiFFI.Programs.Signer.Function.Runtime.SealWitness.Arch.Slots
public import CertiFFI.Programs.Signer.Function.Runtime.EntryCard.Callees.FreeObjState

/-! The kernel's page with one return instruction and the table words that map it. -/

@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Runtime.EntryCard.Interrupted.ReturnPage
open CertiFFI.Card.Interrupt.Entry CertiFFI.Card.Interrupt.Entry.Interrupted
open Sail ArmFull ArmFull.Functions
open CertiFFI.Programs.Signer.Runtime.Seal CertiFFI.Programs.Signer.Runtime.Seal.ArchWitness
abbrev Mm := Std.ExtHashMap Nat (BitVec 8)
abbrev St := IsaWitness.Std.State
abbrev Er := Sail.Error exception
abbrev R (α : Type) := EStateM.Result Er St α

abbrev Hyp (M : Mm) (ram : Nat → Bool) (b : Nat → BitVec 8) := ∀ a, ram a = true → M.get? a = some (b a)
abbrev Gpr := Vector (BitVec 64) 31
/-- the 8-byte table words the fetch reads, by address -/
def wordR (a : Nat) : BitVec 64 :=
  if a = 0x500000000 then 0x500001003 else if a = 0x500001000 then 0x500002003
  else if a = 0x500002010 then 0x500006003 else if a = 0x500006880 then 0x400004005107c3 else 0
def isTab (a : Nat) : Bool := a == 0x500000000 || a == 0x500001000 || a == 0x500002010 || a == 0x500006880
def ramR (x : Nat) : Bool := (decide (0x400510800 ≤ x) && decide (x < 0x400510804)) || isTab (x / 8 * 8)
def byteR (x : Nat) : BitVec 8 :=
  if x < 0x500000000 then (0xd69f03e0#32).extractLsb' ((x - 0x400510800) * 8) 8
  else (wordR (x / 8 * 8)).extractLsb' (x % 8 * 8) 8
/-- `g`, `sp`: the user's registers, never read; `pc`: the return address -/
def u2R (g : Gpr) (sp pc : BitVec 64) : Regs :=
  let r := (initial .seal ∅).regs
  { r with
    _PC := 0x510800#64
    gpr := g
    SP_EL0 := sp
    PSTATE := { r.PSTATE with EL := 2#2, SP := 1#1, D := 1#1, A := 1#1, I := 1#1, F := 1#1 }
    bank_BitVec_64 := (r.bank_BitVec_64.set .ELR_EL2 pc).set .SPSR_EL2 0x1000#64 }
def u2 (g : Gpr) (sp pc : BitVec 64) (M : Mm) : St := { initial .seal M with regs := u2R g sp pc }
end CertiFFI.Programs.Signer.Runtime.EntryCard.Interrupted.ReturnPage
end
