/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Evidence.Release.Export.IscVarWcPage
public import CertiFFI.Card.Tests.State.W11.RamDefs
public import OSWitness.Chip.El0Profile

@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Function.Evidence.Release.Export.IscVarWc
open Sail ArmFull ArmFull.Functions IsaWitness.ModelIface.Model IsaWitness.Std
set_option autoImplicit false

/-- Physical memory: W11's table pages; the code page holds the card. -/
def byteC (x : Nat) : BitVec 8 :=
  if x / 4096 = 32 then pageByte (x % 4096) else if x = 0x3000 then 0x43#8 else CertiFFI.Card.Tests.State.W11.byte x

/-- The entry state: W11 with the sealed card page, PC at the card and `SSBS = 1`. -/
def stS : State :=
  { CertiFFI.Card.Tests.State.W11.st with
    regs := { CertiFFI.Card.Tests.State.W11.st.regs with
      _PC := 0x48#64
      bank_BitVec_64 := (CertiFFI.Card.Tests.State.W11.st.regs.bank_BitVec_64.set .CTR_EL0 OSWitness.Generated.el0.ctr).set .CNTFRQ_EL0
        OSWitness.Generated.el0.cntfrq
      PSTATE := { CertiFFI.Card.Tests.State.W11.st.regs.PSTATE with SSBS := 1#1 } }
    mem := CertiFFI.Card.Tests.State.W11.ram.foldl (fun m x => m.insert x (byteC x)) ∅ }

end CertiFFI.Programs.Signer.Function.Evidence.Release.Export.IscVarWc
