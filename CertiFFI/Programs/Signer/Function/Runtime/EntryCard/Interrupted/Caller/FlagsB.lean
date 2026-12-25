/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Runtime.EntryCard.Interrupted.Caller.Handler

/-! The return to the instruction inside the callee, for each value of the flags. What the
inner function leaves in the flags is not known, so all sixteen are computed. -/

@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Runtime.EntryCard.Interrupted.Caller.HandlerRun
open CertiFFI.Programs.Signer.Runtime.Seal CertiFFI.Programs.Signer.Runtime.Seal.ArchWitness
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
theorem next8 : Runs 8#4 placePC := by
  handler_runs
  exact fun g sp fs m b p q => by regs_rfl Bank_BitVec_64.MDCCSR_EL0 p PSTATE q
theorem next9 : Runs 9#4 placePC := by
  handler_runs
  exact fun g sp fs m b p q => by regs_rfl Bank_BitVec_64.MDCCSR_EL0 p PSTATE q
theorem next10 : Runs 10#4 placePC := by
  handler_runs
  exact fun g sp fs m b p q => by regs_rfl Bank_BitVec_64.MDCCSR_EL0 p PSTATE q
theorem next11 : Runs 11#4 placePC := by
  handler_runs
  exact fun g sp fs m b p q => by regs_rfl Bank_BitVec_64.MDCCSR_EL0 p PSTATE q
theorem next12 : Runs 12#4 placePC := by
  handler_runs
  exact fun g sp fs m b p q => by regs_rfl Bank_BitVec_64.MDCCSR_EL0 p PSTATE q
theorem next13 : Runs 13#4 placePC := by
  handler_runs
  exact fun g sp fs m b p q => by regs_rfl Bank_BitVec_64.MDCCSR_EL0 p PSTATE q
theorem next14 : Runs 14#4 placePC := by
  handler_runs
  exact fun g sp fs m b p q => by regs_rfl Bank_BitVec_64.MDCCSR_EL0 p PSTATE q
theorem next15 : Runs 15#4 placePC := by
  handler_runs
  exact fun g sp fs m b p q => by regs_rfl Bank_BitVec_64.MDCCSR_EL0 p PSTATE q

end CertiFFI.Programs.Signer.Runtime.EntryCard.Interrupted.Caller.HandlerRun
