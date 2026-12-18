/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Core.Interface.Model
public import IsaWitness.ModelIface.Core.Interface.Vocab

@[expose] public noncomputable section
open IsaWitness.ModelIface.Model

open Sail Sail.ConcurrencyInterfaceV1 ArmFull
open IsaWitness.Std

namespace CertiFFI.Card.Rules.Release.Export.CT0CycleEnd
set_option autoImplicit false

/-- The witness registers: `FEAT_PMUv3` implemented, PMU cycle counting enabled at EL0,
`PMCCNTR_EL0 = 5`. -/
def sRegs : Regs :=
  { (default : Regs) with
    FeatureImpl := (default : Regs).FeatureImpl.set (num_of_Feature .FEAT_PMUv3).toNat true
      (by decide)
    bank_BitVec_64 := (((((default : Regs).bank_BitVec_64.set .PMCR_EL0 1#64).set .PMCCNTR_EL0
      5#64).set .PMCNTENSET_EL0 (1#64 <<< 31)).set .PMCCFILTR_EL0 0#64) }

/-- The source of the changed `X0` and `NZCV`. -/
def src : Regs :=
  { (default : Regs) with
    gpr := (default : Regs).gpr.set 0 7#64
    PSTATE := { (default : Regs).PSTATE with N := 1#1, Z := 1#1 } }

/-- The first run's state. -/
def s0 : State := { (default : State) with regs := sRegs }

/-- The second run's state: `s0` with `X0` and `NZCV` copied from `src`. -/
def t0 : State := { s0 with regs := (Loc.gpr 0).copy src (Loc.nzcv.copy src sRegs) }

/-- The registers `kernelMaintainedCfgAtoms` names (some only in part). -/
def kmcRegs : List Loc :=
  [.bBitVec_32 ._EDSCR, .bBitVec_32 .EDESR, .bBitVec_32 ._EDECCR, .bBitVec_64 .OSECCR_EL1,
    .bBitVec_32 .EDECR, .bBitVec_64 .MDSCR_EL1, .bBitVec_64 .PMBLIMITR_EL1,
    .bBitVec_64 .PMSCR_EL1, .bBitVec_64 .PMSCR_EL2, .bBool .SPESampleInFlight,
    .bBitVec_64 .BRBCR_EL1, .bBitVec_64 .BRBCR_EL2]

end CertiFFI.Card.Rules.Release.Export.CT0CycleEnd
