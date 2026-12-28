/- SPDX-License-Identifier: Apache-2.0 -/
module
import CertiFFI.Programs.Signer.Function.Card.LessThanBit.EntryPlatformAlignment
public import IsaWitness.Release.Export.Assumptions.Routes
public import CertiFFI.Programs.Signer.Function.Runtime.SealWitness.High.Controls
public import CertiFFI.Card.OS.Standard.V1W11M.Debug
import CertiFFI.Card.Bridge.Release.Export.SveV1.Step

@[expose] public noncomputable section
open IsaWitness.Release.Export.Assumptions
open Sail ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Translate
open IsaWitness.Std.Leak IsaWitness.Std.UserView IsaWitness.Std.Release
open IsaWitness.ModelIface.Step.Leak.L3A.Mapped
namespace CertiFFI.Programs.Signer.Runtime.Seal.HighWitness
open ArchWitness
set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
open IsaWitness.Std.Cycle.Proof IsaWitness.ModelIface.Step.S3DcVa IsaWitness.Std.Regime

theorem software : KernelMaintainedCfg (start ∅).regs := by
  have atoms : ∀ a ∈ kernelMaintainedCfgAtoms, a.holds (start ∅).regs = true := by decide +kernel
  refine ⟨atoms, .inr ?_, mair, ?_⟩
  · decide +kernel
  · unfold EL0E0pd1 EL0E0pd1Of; decide +kernel

private theorem fixed (m : Memory) : (start m).regs = (start ∅).regs := rfl

theorem off (m : Memory) : Debug.Off (start m) := by
  have hw := (chip m).chip
  rw [reset] at hw
  haveI := SveV1.stepSupplier
  have user : Debug.UserCtx (start m) :=
    ⟨rfl, rfl, hw.noAArch32Above, hw.securityEncoding, hw.aa64el0, census.pmuCounters⟩
  refine ⟨?_, ⟨⟨2#32, ?_, rfl, rfl, .inr rfl⟩, ?_, ?_⟩,
    IsaWitness.ModelIface.Step.Export.UserDebugRegisters.speOff_of_regs user hw.nonSecure software, rfl,
    IsaWitness.ModelIface.Step.Export.UserDebugRegisters.brbeOff_of_regs user hw.nonSecure software⟩
  · rw [fixed m]; decide +kernel
  · intro t h
    refine ⟨t, ?_, rfl, rfl, rfl, rfl⟩
    change EStateM.Result.ok (Sail.BitVec.updateSubrange (Register._EDSCR.get t.regs) 30 29
      (BitVec.slice (Register.MDCCSR_EL0.get t.regs) 29 2)) t = _
    rw [h.1]
    congr 1 <;> rw [fixed m] <;> decide +kernel
  · intro t h
    refine ⟨t, ?_, rfl, rfl, rfl, rfl⟩
    change EStateM.Result.ok (Sail.BitVec.updateSubrange (Register._EDECCR.get t.regs) 31 0
      (BitVec.slice (Register.OSECCR_EL1.get t.regs) 0 32)) t = _
    rw [h.1]
    congr 1 <;> rw [fixed m] <;> decide +kernel
  · rw [fixed m]; decide +kernel


theorem maintained (m : Memory) (backed : DataMemoryBacked (start m)) :
    OsMaintainedPremises (start m) := by
  have hw := (chip m).chip
  rw [reset] at hw
  have regime := host m
  rw [reset] at regime
  have clear : _get_SCTLR_EL2_Type_A (Register.SCTLR_EL2.get (start ∅).regs) = 0#1 := by decide +kernel
  have aligned : runVal (AlignmentEnforced ()) (start m) = some false := by
    rw [CertiFFI.Programs.Signer.Function.Card.LessThanBit.EntryPlatform.alignmentAt regime rfl hw.noAArch32Above, fixed m, clear]
    rfl
  have perf : PerfUserAccessOff (start ∅) := by unfold PerfUserAccessOff; decide +kernel
  refine ⟨software, off m, ?_, ⟨?_, ?_⟩, ⟨hw.intCfg.1, hw.intCfg.2.2.1, ?_⟩,
    ⟨rfl, rfl, aligned⟩, perf, rfl, backed⟩
  all_goals first | rfl | (rw [fixed m]; decide +kernel)

end CertiFFI.Programs.Signer.Runtime.Seal.HighWitness
end
