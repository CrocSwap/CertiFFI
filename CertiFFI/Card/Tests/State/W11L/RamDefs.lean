/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Step.Export.MappedWitness

@[expose] public noncomputable section
open Sail ArmFull IsaWitness.Std
open IsaWitness.ModelIface.Step.Export.MappedWitness
namespace CertiFFI.Card.Tests.State.W11L
set_option autoImplicit false

/-- Four table pages and one read-only code page with ADD X0, X0, #0 at offset zero. As W11, but
the level-3 page descriptor sits in slot `0x1b5` of the level-3 table (address `0x3da8`), so the
one mapped page is VA `0x1b5000` (L0-L2 index 0, L3 index `0x1b5`), still backed by PA `0x20000`. -/
def word (p : Nat) : BitVec 64 :=
  if p = 0 then 0x1003 else if p = 1 then 0x2003 else if p = 2 then 0x3003
  else if p = 32 then 0x91000000 else 0

/-- The level-3 descriptor's address: slot `0x1b5` of the table at `0x3000`. -/
def leafSlot : Nat := 0x3da8

def byte (x : Nat) : BitVec 8 :=
  if leafSlot ≤ x ∧ x < leafSlot + 8 then (0x207c3#64).extractLsb' ((x - leafSlot) * 8) 8
  else if x % 4096 < 8 then (word (x / 4096)).extractLsb' (x % 4096 * 8) 8 else 0

def ram : List Nat := List.range 0x4000 ++ (List.range 4096).map (0x20000 + ·)

def st : State :=
  let s := vheWitness (-1)
  { s with
    regs := { s.regs with bank_BitVec_64 := s.regs.bank_BitVec_64.set .MDSCR_EL1 0x1000#64 }
    mem := ram.foldl (fun m x => m.insert x (byte x)) ∅ }

end CertiFFI.Card.Tests.State.W11L
