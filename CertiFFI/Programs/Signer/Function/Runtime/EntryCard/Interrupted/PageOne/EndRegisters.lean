/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Runtime.EntryCard.Interrupted.PageOne.CycleEnd

/-! The registers at the end of the return cycle. -/

@[expose] public noncomputable section
open CertiFFI.Card.Interrupt.Entry CertiFFI.Card.Interrupt.Entry.Interrupted
namespace CertiFFI.Programs.Signer.Runtime.EntryCard.Interrupted.PageOne.Kernel
open CertiFFI.Programs.Signer.Runtime.Seal CertiFFI.Programs.Signer.Runtime.Seal.ArchWitness
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView
open IsaWitness.Std (State)
open IsaWitness.Release.Export.KernelReturn
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 200000

variable (g : Vector (BitVec 64) 31) (sp : BitVec 64) (s : State)
theorem e_mdccsr : (after (end_ g sp s)).regs.bank_BitVec_64 .MDCCSR_EL0 =
    (back g sp).bank_BitVec_64 .MDCCSR_EL0 :=
  (show _ = copied g sp ra by krfl).trans ((copied_same g sp ra).trans
    (copied_zero.trans (show 0#64 = _ by krfl)))
/-- A closed start for PSTATE, whose fields the kernel also reads bit by bit. -/
def zeroRegs : Vector (BitVec 64) 31 := Vector.replicate 31 0#64
theorem pstate_same : (after (end_ g sp s)).regs.PSTATE =
    (after (end_ zeroRegs 0#64 (initial .seal ∅))).regs.PSTATE := by krfl
theorem pstate_zero :
    (after (end_ zeroRegs 0#64 (initial .seal ∅))).regs.PSTATE = (back zeroRegs 0#64).PSTATE := by
      krfl
theorem e_pstate : (after (end_ g sp s)).regs.PSTATE = (back g sp).PSTATE :=
  (pstate_same g sp s).trans (pstate_zero.trans (show _ = _ by krfl))
theorem e_regs : (after (end_ g sp s)).regs = back g sp := by
  regs_rfl Bank_BitVec_64.MDCCSR_EL0 (e_mdccsr g sp s) PSTATE (e_pstate g sp s)
/-- The checks of the shared theorem, on the registers of this example. -/
theorem checked : Checked (start g sp ra s) (back g sp) :=
  ⟨h_ok g sp s, h_counters g sp s, e_ok g sp s, e_regs g sp s, e_mem g sp s⟩
end CertiFFI.Programs.Signer.Runtime.EntryCard.Interrupted.PageOne.Kernel
