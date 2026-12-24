/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Runtime.EntryCard.Interrupted.Comparator.HandlerRun

/-! The return instruction's handler, as in `HandlerRun`, for the comparator's second instruction. -/

@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Runtime.EntryCard.Interrupted.Comparator.InsideHandler
open CertiFFI.Programs.Signer.Runtime.EntryCard.Interrupted.Comparator.HandlerRun
open CertiFFI.Card.Interrupt.Entry CertiFFI.Card.Interrupt.Entry.Interrupted
open IsaWitness.Release.Export.KernelReturn (handler ran after countersOff Checked)
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open CertiFFI.Programs.Signer.Runtime.Seal CertiFFI.Programs.Signer.Runtime.Seal.ArchWitness
open CertiFFI.Programs.Signer.Runtime.EntryCard
open CertiFFI.Card.Interrupt.Entry.Interrupted.AfterReturn (written)
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
/-- The comparator's second instruction. -/
def pc1 : BitVec 64 := compPC + 4#64
variable (g : Vector (BitVec 64) 31) (sp : BitVec 64) (m : St) (b : Bool)
theorem midOk : ran (mid g sp pc1 m b) = true := by krfl
theorem counters : countersOff (after (mid g sp pc1 m b)).regs = true := by krfl
theorem finOk : ran (fin g sp pc1 m b) = true := by krfl
theorem finMem : (after (fin g sp pc1 m b)).mem = m.mem := by krfl
/-- The handler copies EDSCR bits into MDCCSR_EL0. The kernel computes this only without free
variables, so it is computed for registers zero; it does not depend on them. -/
def copied (g : Vector (BitVec 64) 31) (sp : BitVec 64) : BitVec 64 :=
  let u := kernelRegs g sp pc1
  Sail.BitVec.updateSubrange (Register.MDCCSR_EL0.get u) 30 29 (BitVec.slice (piped u) 29 2)
theorem copied_zero : copied (Vector.replicate 31 0#64) 0#64 = 0#64 := by krfl
theorem copied_same : copied g sp = copied (Vector.replicate 31 0#64) 0#64 := by krfl
theorem finCopied : (after (fin g sp pc1 m b)).regs.bank_BitVec_64 .MDCCSR_EL0 = copied g sp := by krfl
theorem landedCopied : 0#64 = (landed g sp pc1).bank_BitVec_64 .MDCCSR_EL0 := by krfl
theorem mdccsr : (after (fin g sp pc1 m b)).regs.bank_BitVec_64 .MDCCSR_EL0 =
    (landed g sp pc1).bank_BitVec_64 .MDCCSR_EL0 :=
  (finCopied g sp m b).trans ((copied_same g sp).trans (copied_zero.trans (landedCopied g sp)))
theorem pstate_same : (after (fin g sp pc1 m b)).regs.PSTATE =
    (after (fin zeroRegs 0#64 pc1 zeroState false)).regs.PSTATE := by krfl
theorem pstate_zero : (after (fin zeroRegs 0#64 pc1 zeroState false)).regs.PSTATE =
    (landed zeroRegs 0#64 pc1).PSTATE := by krfl
theorem landed_pstate : (landed zeroRegs 0#64 pc1).PSTATE = (landed g sp pc1).PSTATE := by krfl
theorem pstate : (after (fin g sp pc1 m b)).regs.PSTATE = (landed g sp pc1).PSTATE :=
  (pstate_same g sp m b).trans (pstate_zero.trans (landed_pstate g sp))
theorem finRegs : (after (fin g sp pc1 m b)).regs = landed g sp pc1 := by
  regs_rfl Bank_BitVec_64.MDCCSR_EL0 (mdccsr g sp m b) PSTATE (pstate g sp m b)

/-- The checks of `KernelReturn`, from every state with these registers. -/
theorem checked (h : m.regs = handlerRegs g sp pc1 b) : Checked m (landed g sp pc1) := by
  have k : Checked { m with regs := handlerRegs g sp pc1 b } (landed g sp pc1) :=
    ⟨midOk g sp m b, counters g sp m b, finOk g sp m b, finRegs g sp m b, finMem g sp m b⟩
  rw [← h] at k
  exact k
end CertiFFI.Programs.Signer.Runtime.EntryCard.Interrupted.Comparator.InsideHandler
