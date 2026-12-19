/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Evidence.Release.Export.IscVarWState
public import OSWitness.Chip.El0Profile

@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Function.Evidence.Release.Export.IscVarWAF
open Sail ArmFull ArmFull.Functions IsaWitness.Std IsaWitness.ModelIface.Model
set_option autoImplicit false

/-- Physical memory of `IscVarW.stS` with AF (bit 10) cleared on the L3 leaf at `0x3000`. -/
def byteAF (x : Nat) : BitVec 8 :=
  if x = 0x3001 then 0x03#8 else IscVarW.byteC x

def mkSt (m : Std.ExtHashMap Nat (BitVec 8)) : State :=
  { CertiFFI.Card.Tests.State.W11.st with
    regs := { CertiFFI.Card.Tests.State.W11.st.regs with
      _PC := 0x48#64
      bank_BitVec_64 := (CertiFFI.Card.Tests.State.W11.st.regs.bank_BitVec_64.set .CTR_EL0 OSWitness.Generated.el0.ctr).set .CNTFRQ_EL0
        OSWitness.Generated.el0.cntfrq
      PSTATE := { CertiFFI.Card.Tests.State.W11.st.regs.PSTATE with SSBS := 1#1 } }
    mem := m }

def stRegsOnly : State := mkSt ∅

/-- Concrete entry state: `IscVarW.stS` with an `AF = 0` code/data leaf (`0x20343` at `0x3000`). -/
def stAF : State := mkSt (CertiFFI.Card.Tests.State.W11.ram.foldl (fun m x => m.insert x (byteAF x)) ∅)

end CertiFFI.Programs.Signer.Function.Evidence.Release.Export.IscVarWAF
