/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Step.Export.CycleEndAgree
public import CertiFFI.Card.Rules.Release.Export.SveV1Closed
public import IsaWitness.Release.TwoRun.RetOffDefs

/-!
# D2278(3): `__CycleEnd` agrees under `EDECR.PME = 0` (Release form, D2049 witness)

`cycleEnd_obsPub`: under `PmeOff`, two runs of `__CycleEnd ()` from states that agree on
`cycReads ++ obsPub` with equal non-register state end with the same outcome, agreement on
`obsPub` (the observables other than `__GIC_Pending` and `EventRegister`), and equal
non-register state. It is a per-cycle-end lemma. Using it across two CT0 runs needs the ambient
PMU/SPE/BRBE state in `cycReads` and `obsPub` to agree between the runs, kept by every step and
every cycle end. That invariant is pending Doug (reviewer-2 C1/C2, 2026-12-17). `Debug.Off`
gives `PmeOff` (`pmeOff_of_off`).

`cycleEnd_obsPub_witness` (D2049 joint): concrete `s`, `t` meet all three hypotheses at once:
* `t` differs from `s` in `X0` and in `NZCV`;
* `s` has PMU counting enabled: `PMCR_EL0.E = 1`, `PMCNTENSET_EL0.C = 1`, `PMCCFILTR_EL0 = 0`
  (EL0 not filtered) and `PMCCNTR_EL0 = 5`.

Config boundary (reviewer-2 C1 (c)): of the 64 `configReads`, only `EDECR`, `BRBCR_EL1` and
`BRBCR_EL2` name a register in `kernelMaintainedCfgAtoms`, and those only in part (bits). 8 are in
`cyclePubP`; the other 53 are in neither (`configReads_outside_count`).
-/

@[expose] public noncomputable section

open CertiFFI.Card.Rules.Release.Export.SveV1Closed
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.UserView.LocAlg
open IsaWitness.ModelIface.Step.CycleEndAgree

namespace CertiFFI.Card.Rules.Release.Export.CT0CycleEnd
set_option autoImplicit false

attribute [local instance] CertiFFI.Card.Rules.Release.Export.SveV1Closed.step_StepFacts
attribute [local instance] CertiFFI.Card.Rules.Release.Export.SveV1Closed.modelFacts_Model_LocFrame_Restore

/-- **D2278(3)**: under `PmeOff`, `__CycleEnd ()` agrees on `obsPub` from states that agree on
`cycReads ++ obsPub`. A per-cycle-end lemma; see the module doc for its use across two runs. -/
theorem cycleEnd_obsPub {s t : State} (pme : PmeOff s)
    (agree : Agree (cycReads ++ obsPub) s.regs t.regs) (rel : SameNonRegs s t) :
    ResRel obsPub SameNonRegs (__CycleEnd () s) (__CycleEnd () t) :=
  obsPubStatement s t pme agree rel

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

/-- **D2049 joint witness of `cycleEnd_obsPub`**: `s0`, `t0` meet `PmeOff`, agreement on
`cycReads ++ obsPub` and equal non-register state at once (`s0_t0_differ` for what they are). -/
theorem cycleEnd_obsPub_witness :
    ∃ (s t : State), PmeOff s ∧ Agree (cycReads ++ obsPub) s.regs t.regs ∧ SameNonRegs s t :=
  ⟨s0, t0, rfl, agree_gpr_nzcv src sRegs 0, rfl⟩

/-- The witness states differ in `X0` and in `NZCV`, and `s0` has PMU cycle counting enabled
at EL0 with `PMCCNTR_EL0 = 5`. -/
theorem s0_t0_differ :
    t0.regs.gpr[0] ≠ s0.regs.gpr[0] ∧ t0.regs.PSTATE.N ≠ s0.regs.PSTATE.N ∧
      Register.PMCR_EL0.get s0.regs = 1#64 ∧ Register.PMCCNTR_EL0.get s0.regs = 5#64 ∧
      Register.PMCNTENSET_EL0.get s0.regs = 1#64 <<< 31 ∧
      Register.PMCCFILTR_EL0.get s0.regs = 0#64 :=
  ⟨by decide, by decide, rfl, rfl, rfl, rfl⟩

/-- At `s0`, `AArch64_PMUCycle` takes its counting branch: its first test (`PMCR_EL0.E = 0`)
answers `false`, and `HavePMUv3 ()` answers `true`, so it goes on to `PMUEvent
PMU_EVENT_CPU_CYCLES` and the counter updates (reviewer-2 LOW item). -/
theorem s0_counting_branch :
    ((do
        let w ← (readReg Register.PMCR_EL0 : SailM (BitVec 64))
        pure (_get_PMCR_EL0_Type_E w == 0#1)) : SailM Bool) s0 = .ok false s0 ∧
      HavePMUv3 () s0 = .ok true s0 :=
  ⟨rfl, rfl⟩

/-- The registers `kernelMaintainedCfgAtoms` names (some only in part). -/
def kmcRegs : List Loc :=
  [.bBitVec_32 ._EDSCR, .bBitVec_32 .EDESR, .bBitVec_32 ._EDECCR, .bBitVec_64 .OSECCR_EL1,
    .bBitVec_32 .EDECR, .bBitVec_64 .MDSCR_EL1, .bBitVec_64 .PMBLIMITR_EL1,
    .bBitVec_64 .PMSCR_EL1, .bBitVec_64 .PMSCR_EL2, .bBool .SPESampleInFlight,
    .bBitVec_64 .BRBCR_EL1, .bBitVec_64 .BRBCR_EL2]

set_option maxRecDepth 100000 in
/-- Of `configReads`, only `EDECR`, `BRBCR_EL1`, `BRBCR_EL2` are named by
`kernelMaintainedCfgAtoms`. -/
theorem configReads_in_kmc :
    configReads.filter (kmcRegs.contains ·) =
      [.bBitVec_32 .EDECR, .bBitVec_64 .BRBCR_EL1, .bBitVec_64 .BRBCR_EL2] := by
  decide

set_option maxRecDepth 100000 in
/-- 53 of the 64 `configReads` are in neither `kernelMaintainedCfgAtoms` nor `cyclePubP`. -/
theorem configReads_outside_count :
    (configReads.filter fun l =>
      !kmcRegs.contains l && !IsaWitness.Release.TwoRun.cyclePubP.contains l).length = 53 := by
  decide

end CertiFFI.Card.Rules.Release.Export.CT0CycleEnd
