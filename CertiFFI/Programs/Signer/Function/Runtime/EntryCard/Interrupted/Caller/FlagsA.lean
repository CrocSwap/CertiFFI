/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Runtime.EntryCard.Interrupted.Caller.Handler

/-! The return to the instruction inside the callee, for each value of the flags. What the
inner function leaves in the flags is not known, so all sixteen are computed. -/

@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Runtime.EntryCard.Interrupted.Caller.HandlerRun
open CertiFFI.Programs.Signer.Runtime.Seal CertiFFI.Programs.Signer.Runtime.Seal.ArchWitness
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
theorem next0 : Runs 0#4 placePC := by
  handler_runs
  exact fun g sp fs m b p q => by regs_rfl Bank_BitVec_64.MDCCSR_EL0 p PSTATE q
theorem next1 : Runs 1#4 placePC := by
  handler_runs
  exact fun g sp fs m b p q => by regs_rfl Bank_BitVec_64.MDCCSR_EL0 p PSTATE q
theorem next2 : Runs 2#4 placePC := by
  handler_runs
  exact fun g sp fs m b p q => by regs_rfl Bank_BitVec_64.MDCCSR_EL0 p PSTATE q
theorem next3 : Runs 3#4 placePC := by
  handler_runs
  exact fun g sp fs m b p q => by regs_rfl Bank_BitVec_64.MDCCSR_EL0 p PSTATE q
theorem next4 : Runs 4#4 placePC := by
  handler_runs
  exact fun g sp fs m b p q => by regs_rfl Bank_BitVec_64.MDCCSR_EL0 p PSTATE q
theorem next5 : Runs 5#4 placePC := by
  handler_runs
  exact fun g sp fs m b p q => by regs_rfl Bank_BitVec_64.MDCCSR_EL0 p PSTATE q
theorem next6 : Runs 6#4 placePC := by
  handler_runs
  exact fun g sp fs m b p q => by regs_rfl Bank_BitVec_64.MDCCSR_EL0 p PSTATE q
theorem next7 : Runs 7#4 placePC := by
  handler_runs
  exact fun g sp fs m b p q => by regs_rfl Bank_BitVec_64.MDCCSR_EL0 p PSTATE q
end CertiFFI.Programs.Signer.Runtime.EntryCard.Interrupted.Caller.HandlerRun
