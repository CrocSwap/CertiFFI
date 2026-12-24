/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Card.LessThanBit.EntryPlatformAlignment
public import CertiFFI.Programs.Signer.Function.Card.LessThanBit.EntryPlatformReadyExample
public import CertiFFI.Programs.Signer.Function.Card.LessThanBit.EntryPlatformMemoryExample

public section
namespace CertiFFI.Programs.Signer.Function.Card.LessThanBit.EntryPlatform
open CertiFFI.Card.Interrupt.Entry (HostCfg)
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Regime IsaWitness.ModelIface.Model
open IsaWitness.Chip IsaWitness.Chip.GB10 ArmFull.Functions
open CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbSealWitnessM
open CertiFFI.Programs.Signer.Function.Deploy
set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 2000000

theorem alignedExample :
    HostCfg (seeReset stS) ∧
    _get_SCTLR_EL2_Type_A (Register.SCTLR_EL2.get stS.regs) = 0#1 ∧ SysCfgM stS := by
  have host := readyExample.2.1
  have clear : _get_SCTLR_EL2_Type_A (Register.SCTLR_EL2.get stS.regs) = 0#1 := by decide +kernel
  exact ⟨host, clear, sysMemoryHost matched host (by decide +kernel) clear
    (by rw [seeReset_stS]; exact readDescDisjoint)
    (by rw [seeReset_stS]; exact WalkExample.dataExample)⟩

/-- A model control, without a reachability claim. Keep the matched CPU and
host regime while enabling alignment checks only at EL2. -/
theorem el1Insufficient :
    ∃ s : State, MatchesChipFull gb10 s.regs ∧ HostCfg (seeReset s) ∧
      s.regs.PSTATE.EL = EL0 ∧
      _get_SCTLR_EL1_Type_A (Register.SCTLR_EL1.get s.regs) = 0#1 ∧
      _get_SCTLR_EL2_Type_A (Register.SCTLR_EL2.get s.regs) = 1#1 ∧
      Translate.runVal (AlignmentEnforced ()) (seeReset s) = some true ∧ ¬ SysCfgM s := by
  let ctrl := Register.SCTLR_EL2.get stS.regs ||| 2#64
  let s := { stS with regs := Register.SCTLR_EL2.set ctrl stS.regs }
  obtain ⟨pe, cpu, sve, fw, _, _⟩ := chipExample
  have m := selectedMatch (s := s) pe cpu sve
  have el : s.regs.PSTATE.EL = EL0 := by decide +kernel
  have host := hostAt (s := s) m el fw.ns (by decide +kernel) tge irq
  have onA : _get_SCTLR_EL2_Type_A (Register.SCTLR_EL2.get s.regs) = 1#1 := by decide +kernel
  have active : Translate.runVal (AlignmentEnforced ()) (seeReset s) = some true := by
    rw [alignmentAt host el (entryCore s m).intCfg.1.2.2.1]
    exact congrArg some (show (_get_SCTLR_EL2_Type_A (Register.SCTLR_EL2.get s.regs) == 1#1)
      = true by rw [onA]; rfl)
  refine ⟨s, m, host, el, by decide +kernel, onA, active, fun sys => ?_⟩
  have bad := active.symm.trans sys.memCfg.noAlignCheck
  cases bad

end CertiFFI.Programs.Signer.Function.Card.LessThanBit.EntryPlatform
