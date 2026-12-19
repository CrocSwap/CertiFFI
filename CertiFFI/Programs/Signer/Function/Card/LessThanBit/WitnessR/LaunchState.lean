/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Bridge.Release.TwoRun.RetOffDefs

@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Function.Card.LessThanBit.WitnessR
open IsaWitness.Std IsaWitness.ModelIface.Model
set_option autoImplicit false

/-- The launch registers: every GPR, vector and FP control/status register 0, `SP_EL0 = 0`, PC
`pc`, EL0, AArch64, `SSBS = 1`. -/
def regsL (pc : BitVec 64) : ArmFull.Regs :=
  { (default : ArmFull.Regs) with
    gpr := Vector.replicate 31 0#64
    _Z := Vector.replicate 32 0#2048
    FPCR := 0#64
    FPSR := 0#64
    SP_EL0 := 0#64
    _PC := pc
    bank_BitVec_64 := fun _ => 0#64
    PSTATE := { (default : ArmFull.Regs).PSTATE with
      EL := 0#2, nRW := 0#1, SS := 0#1, BTYPE := 0#2, DIT := 0#1, SSBS := 1#1,
      N := 0#1, Z := 0#1, C := 0#1, V := 0#1 } }

/-- A launch state with no memory and stage-1 translation off at EL0, PC `pc`. -/
def sAt (pc : BitVec 64) : State := { (default : State) with regs := regsL pc }

end CertiFFI.Programs.Signer.Function.Card.LessThanBit.WitnessR
