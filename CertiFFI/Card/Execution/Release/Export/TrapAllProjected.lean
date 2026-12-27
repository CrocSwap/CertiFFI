/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Cycle.Export.InstructionFacts.Proof.User.RegisterProjection
public import CertiFFI.Card.Execution.Release.Export.SysErrorCalls
public import IsaWitness.ModelIface.Step.Interface.S3SysRegDispatch
import CertiFFI.Card.Execution.Release.Export.DirectExit
import IsaWitness.ModelIface.Step.Export.UserTrapAll
import IsaWitness.Release.Export.SveV1.Step
import IsaWitness.Release.Export.InstructionFacts.S3V2Wiring
import IsaWitness.ModelIface.Step.Export.UserSys
import IsaWitness.ModelIface.Step.Export.S3Undef
import IsaWitness.ModelIface.Arch.Export.UserEntryFlags
import IsaWitness.ModelIface.Arch.Export.UserEntryVlow

public noncomputable section
open IsaWitness.Release.Export.Faults (availableEL2)
open IsaWitness.Release.Export.Proof.Effects (TakenRegs)
open IsaWitness.Cycle.Proof.User.Faults
open Sail ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.UserView
open IsaWitness.Std.Exception IsaWitness.Std.Regime IsaWitness.Cycle.Proof.User CertiFFI.Card.Execution.Proof
open IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal
namespace CertiFFI.Card.Execution.Release.Export.SysErrorCalls
set_option autoImplicit false
set_option maxHeartbeats 800000
local instance : IsaWitness.ModelIface.Step.StepFacts := SveV1.stepSupplier
open IsaWitness.ModelIface.Model
open IsaWitness.Cycle.Proof.User.Effects CertiFFI.Card.Execution.Proof.Effects CertiFFI.Card.Execution.Proof.Faults
open IsaWitness.ModelIface.Step.S3DcVa IsaWitness.ModelIface.Step.S3SysCallsSub
open CertiFFI.Card.Execution.Release.Export.Faults

open IsaWitness.ModelIface.Step.S3SysRegDispatch

theorem trapAllProjected {W : Footprint} {r u : State} (hi : ExecInvP W r u) :
    TrapAllOK [] u (TakenRegs r) := by
  intro target ec route supported v hv
  have regs : v.regs = u.regs := hv.2
  have ready := hv.1.1.1
  have levels : target = EL1 ∨ target = EL2 ∨ target = EL3 :=
    route.imp_right (Or.imp_left And.left)
  have enabled : target = EL2 → SimdAccess.el2At v.regs = true := by
    rw [regs]
    rcases route with rfl | ⟨rfl, en⟩ | rfl
    · intro h; cases h
    · exact fun _ => en
    · intro h; cases h
  have avail : haveEL v.regs target = true := by
    rcases levels with rfl | rfl | rfl
    · rfl
    · exact availableEL2 (enabled rfl)
    · exact ready.2.2.1
  have nz : target ≠ EL0 := by rcases levels with rfl | rfl | rfl <;> decide
  obtain ⟨mid, rec, same, pa, kind, run⟩ :=
    IsaWitness.ModelIface.Step.Export.UserTrapAll.trapEntry target ec v supported ready nz avail
  have phase : CycleExecReady mid :=
    IsaWitness.ModelIface.Step.S3Undef.Facts.see_same_ready
      same.1 same.2.1 same.2.2.1 same.2.2.2 ready
  have ext : EntryLivenessKindExt rec.exceptype :=
    kind.imp_right (Or.imp_right Or.inl)
  obtain ⟨t, take, ep, eq⟩ := entryAt mid target rec phase (same.1 ▸ hv.1.1.2.1)
    ⟨levels, by rw [same.1]; exact avail, by rw [same.1]; exact enabled, ext, pa⟩
  rw [same.1] at take
  exact ⟨t, run.trans take, fun _ => ⟨ep,
    eq.trans ((projRegs_congr (same.1.trans regs)).trans (projRegs_of_execInvP hi))⟩⟩

end CertiFFI.Card.Execution.Release.Export.SysErrorCalls
