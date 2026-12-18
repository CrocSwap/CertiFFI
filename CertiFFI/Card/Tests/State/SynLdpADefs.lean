/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Tests.State.W11.RamDefs
public import IsaWitness.Arch.Interface.Translate.View
public import OSWitness.Chip.El0Profile

@[expose] public noncomputable section

open CertiFFI.Card.Tests.State.W11
set_option autoImplicit false
namespace CertiFFI.Card.Rules.Release.Export.SynLdpA
open CertiFFI.Card.Tests.State
open IsaWitness.Std IsaWitness.Std.Translate

open Sail ArmFull

/-- The 2 code words at `0x48`, in order. -/
def iscWord : Nat → BitVec 32
  | 0 => 0xa940a809#32
  | 1 => 0xd65f03c0#32
  | _ => 0#32

/-- The low loaded value (`x8`). -/
def loV : BitVec 64 := 0x1122334455667788#64

/-- The high loaded value (`x9`). -/
def hiV : BitVec 64 := 0x99aabbccddeeff00#64

/-- The code page's bytes: `loV`, `hiV` at `0x150..0x15f`, the words little-endian at
`0x48..0x4f`, else zero. -/
def pageByte (o : Nat) : BitVec 8 :=
  if 0x150 ≤ o ∧ o < 0x158 then loV.extractLsb' ((o - 0x150) * 8) 8
  else if 0x158 ≤ o ∧ o < 0x160 then hiV.extractLsb' ((o - 0x158) * 8) 8
  else if 0x48 ≤ o ∧ o < 0x50 then
    (iscWord ((o - 0x48) / 4)).extractLsb' ((o - 0x48) % 4 * 8) 8
  else 0

/-- Physical memory: W11's table pages; the code page holds the card. -/
def byteC (x : Nat) : BitVec 8 := if x / 4096 = 32 then pageByte (x % 4096) else W11.byte x

/-- The entry state: W11 with the sealed card page, PC at the card and `SSBS = 1`. -/
def stS : State :=
  { W11.st with
    regs := { W11.st.regs with
      _PC := 0x48#64
      gpr := #v[0x100000#64, 0#64, 0#64, 0#64, 0#64, 0#64,
        0#64, 0#64, 0x5a#64, 0x5b#64, 0#64, 0#64,
        0#64, 0#64, 0#64, 0#64, 0#64, 0#64,
        0#64, 0#64, 0#64, 0#64, 0#64, 0#64,
        0#64, 0#64, 0#64, 0#64, 0#64, 0#64,
        0#64]
      bank_BitVec_64 := (W11.st.regs.bank_BitVec_64.set .CTR_EL0 OSWitness.Generated.el0.ctr).set .CNTFRQ_EL0
        OSWitness.Generated.el0.cntfrq
      PSTATE := { W11.st.regs.PSTATE with SSBS := 1#1 } }
    mem := W11.ram.foldl (fun m x => m.insert x (byteC x)) ∅ }

/-- The per-byte check (W11's `chk` over `byteC`): the EL0 read of VA `i` hits PA `0x20000 + i`
with no update, the fetch is mapped, and the output size is below 56 bits. -/
def chkC (i : Nat) : Option Cfg → Bool
  | some cc => (match okResult (translate cc byteC ⟨false, true, false, true⟩ (BitVec.ofNat 64 i))
      with | some (pa, u) => pa == 0x20000 + i && u.isNone | none => false) &&
    (okResult (translate cc byteC ⟨true, false, false, true⟩ (BitVec.ofNat 64 i))).isSome &&
    decide (cc.oaBits < 56)
  | none => false

section ClosedForms
end ClosedForms
end CertiFFI.Card.Rules.Release.Export.SynLdpA
