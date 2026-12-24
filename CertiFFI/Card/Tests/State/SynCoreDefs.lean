/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Tests.State.W11.RamDefs
public import OSWitness.Chip.El0Profile

@[expose] public noncomputable section
namespace CertiFFI.Card.Rules.Release.Export.SynCore
open CertiFFI.Card.Tests.State
open IsaWitness.Std Sail ArmFull ArmFull.Functions
set_option autoImplicit false

class Input where
  pageByte : Nat → BitVec 8
  gpr : Vector (BitVec 64) 31
  sp : BitVec 64
  writable : Bool
  /-- `PSTATE.BTYPE` at entry: 2 after a call through a register, 0 after a direct call. -/
  btype : BitVec 2 := 0#2

variable [d : Input]
open Input (pageByte)

/-- Physical memory: W11's table pages; the code page holds the card. -/
def byteC (x : Nat) : BitVec 8 :=
  if x / 4096 = 32 then pageByte (x % 4096) else
    if d.writable then (if x = 0x3000 then 0x43#8 else W11.byte x) else W11.byte x

/-- The entry state: W11 with the sealed card page, PC at the card and `SSBS = 1`. -/
def stS : State :=
  { W11.st with
    regs := { W11.st.regs with
      _PC := 0x48#64
      SP_EL0 := d.sp
      gpr := d.gpr
      bank_BitVec_64 := (W11.st.regs.bank_BitVec_64.set .CTR_EL0 OSWitness.Generated.el0.ctr).set .CNTFRQ_EL0
        OSWitness.Generated.el0.cntfrq
      PSTATE := { W11.st.regs.PSTATE with SSBS := 1#1, BTYPE := d.btype } }
    mem := W11.ram.foldl (fun m x => m.insert x (byteC x)) ∅ }

end CertiFFI.Card.Rules.Release.Export.SynCore
