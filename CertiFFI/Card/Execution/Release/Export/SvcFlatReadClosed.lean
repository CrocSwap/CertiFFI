/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Cycle.Export.UserReadCongruence
public import CertiFFI.Card.Execution.Release.Export.HostReceipt
import IsaWitness.Release.Export.SveV1.Step
import IsaWitness.Release.Export.InstructionFacts.S3V2Wiring
import IsaWitness.ModelIface.Arch.Export.UserEntryFlags
import IsaWitness.ModelIface.Arch.Export.UserEntryVlow
import IsaWitness.ModelIface.Step.Export.UserBti
import IsaWitness.ModelIface.Step.Export.S3Undef

/-! # User Lane L5C (`#148` `SvcFlatRead`): unchanged flat EL0 byte view across `CallSupervisor` -/

@[expose] public noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.UserView
open IsaWitness.Std.Exception IsaWitness.Std.Regime IsaWitness.Std.Translate
open IsaWitness.Release.Export.UserEntry CertiFFI.Card.Execution.Release.Export.Entry CertiFFI.Card.Execution.Release.Export.Host
open IsaWitness.Release.Export.FormInventory CertiFFI.Card.Execution.Release.Export.Retry

namespace CertiFFI.Card.Execution.Release.Export.SvcFlatReadClosed
set_option autoImplicit false
set_option maxHeartbeats 800000

local instance : IsaWitness.ModelIface.Step.StepFacts := SveV1.stepSupplier

/-- Equal registers and physical memory yield identical EL0 flat byte reads everywhere. -/
theorem el0ReadByte_of_regs_mem {u s : State} (hr : u.regs = s.regs) (hm : u.mem = s.mem)
    (x : BitVec 64) : el0ReadByte? u x = el0ReadByte? s x := by
  exact IsaWitness.Cycle.Proof.User.ReadCongruence.el0ReadByte_of_regs_mem hr hm x

/-- **D1210 `SvcFlatRead` (Row 148)**: `AArch64_CallSupervisor` from EL0 terminates in
`Error_ExceptionTaken`, keeps memory and tags, rewinds projected PC by 4, and preserves the
EL0 flat byte view evaluated at the captured entry configuration `{t with regs := s.regs}`. -/
theorem callSupervisor_flatRead_closed (imm : BitVec 16) (s : State)
    (ready : CycleExecReady s) (frame : ExecFrame s.regs) :
    ∃ t, AArch64_CallSupervisor imm s = .error (.User (.Error_ExceptionTaken ())) t ∧
      CycleEpilogueReady t ∧ QuietDelta s t ∧ t.mem = s.mem ∧ t.tags = s.tags ∧
      { projRegs t with pc := (projRegs t).pc - 4 } = projRegs s ∧
      ∀ x, el0ReadByte? { t with regs := s.regs } x = el0ReadByte? s x := by
  obtain ⟨t, run, _, ep, _⟩ := hostCall imm s ready frame
  obtain ⟨qd, hm, ht, hp⟩ := svcQuietRegs ready frame run
  exact ⟨t, run, ep, qd, hm, ht, hp, el0ReadByte_of_regs_mem rfl hm⟩

end CertiFFI.Card.Execution.Release.Export.SvcFlatReadClosed
end
