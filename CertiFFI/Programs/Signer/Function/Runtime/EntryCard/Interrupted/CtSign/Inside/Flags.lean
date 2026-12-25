/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Runtime.EntryCard.Interrupted.CtSign.Inside.HandlerRun

/-! The return to the instruction after the inner function's call, for each value of the flags. What the
inner function leaves in the flags is not known, so all sixteen are computed. -/

@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Runtime.EntryCard.Interrupted.CtSign.Inside.HandlerRun
open CertiFFI.Programs.Signer.Runtime.Seal CertiFFI.Programs.Signer.Runtime.Seal.ArchWitness
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
theorem next0 : Runs 0#4 nextPC := by
  handler_runs
  exact fun g sp fs m b p q => by regs_rfl Bank_BitVec_64.MDCCSR_EL0 p PSTATE q
theorem next1 : Runs 1#4 nextPC := by
  handler_runs
  exact fun g sp fs m b p q => by regs_rfl Bank_BitVec_64.MDCCSR_EL0 p PSTATE q
theorem next2 : Runs 2#4 nextPC := by
  handler_runs
  exact fun g sp fs m b p q => by regs_rfl Bank_BitVec_64.MDCCSR_EL0 p PSTATE q
theorem next3 : Runs 3#4 nextPC := by
  handler_runs
  exact fun g sp fs m b p q => by regs_rfl Bank_BitVec_64.MDCCSR_EL0 p PSTATE q
theorem next4 : Runs 4#4 nextPC := by
  handler_runs
  exact fun g sp fs m b p q => by regs_rfl Bank_BitVec_64.MDCCSR_EL0 p PSTATE q
theorem next5 : Runs 5#4 nextPC := by
  handler_runs
  exact fun g sp fs m b p q => by regs_rfl Bank_BitVec_64.MDCCSR_EL0 p PSTATE q
theorem next6 : Runs 6#4 nextPC := by
  handler_runs
  exact fun g sp fs m b p q => by regs_rfl Bank_BitVec_64.MDCCSR_EL0 p PSTATE q
theorem next7 : Runs 7#4 nextPC := by
  handler_runs
  exact fun g sp fs m b p q => by regs_rfl Bank_BitVec_64.MDCCSR_EL0 p PSTATE q
theorem next8 : Runs 8#4 nextPC := by
  handler_runs
  exact fun g sp fs m b p q => by regs_rfl Bank_BitVec_64.MDCCSR_EL0 p PSTATE q
theorem next9 : Runs 9#4 nextPC := by
  handler_runs
  exact fun g sp fs m b p q => by regs_rfl Bank_BitVec_64.MDCCSR_EL0 p PSTATE q
theorem next10 : Runs 10#4 nextPC := by
  handler_runs
  exact fun g sp fs m b p q => by regs_rfl Bank_BitVec_64.MDCCSR_EL0 p PSTATE q
theorem next11 : Runs 11#4 nextPC := by
  handler_runs
  exact fun g sp fs m b p q => by regs_rfl Bank_BitVec_64.MDCCSR_EL0 p PSTATE q
theorem next12 : Runs 12#4 nextPC := by
  handler_runs
  exact fun g sp fs m b p q => by regs_rfl Bank_BitVec_64.MDCCSR_EL0 p PSTATE q
theorem next13 : Runs 13#4 nextPC := by
  handler_runs
  exact fun g sp fs m b p q => by regs_rfl Bank_BitVec_64.MDCCSR_EL0 p PSTATE q
theorem next14 : Runs 14#4 nextPC := by
  handler_runs
  exact fun g sp fs m b p q => by regs_rfl Bank_BitVec_64.MDCCSR_EL0 p PSTATE q
theorem next15 : Runs 15#4 nextPC := by
  handler_runs
  exact fun g sp fs m b p q => by regs_rfl Bank_BitVec_64.MDCCSR_EL0 p PSTATE q

theorem afterCall : ∀ f : BitVec 4, Runs f nextPC := by
  intro f
  have c : f = 0#4 ∨ f = 1#4 ∨ f = 2#4 ∨ f = 3#4 ∨ f = 4#4 ∨ f = 5#4 ∨ f = 6#4 ∨ f = 7#4 ∨
      f = 8#4 ∨ f = 9#4 ∨ f = 10#4 ∨ f = 11#4 ∨ f = 12#4 ∨ f = 13#4 ∨ f = 14#4 ∨ f = 15#4 := by
    revert f; decide +kernel
  rcases c with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact next0
  · exact next1
  · exact next2
  · exact next3
  · exact next4
  · exact next5
  · exact next6
  · exact next7
  · exact next8
  · exact next9
  · exact next10
  · exact next11
  · exact next12
  · exact next13
  · exact next14
  · exact next15
end CertiFFI.Programs.Signer.Runtime.EntryCard.Interrupted.CtSign.Inside.HandlerRun
