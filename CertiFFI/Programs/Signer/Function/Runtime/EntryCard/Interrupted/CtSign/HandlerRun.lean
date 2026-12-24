/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Interrupt.RegisterCheck
public import CertiFFI.Card.Bridge.Release.Export.KernelReturn
public import CertiFFI.Programs.Signer.Function.Runtime.EntryCard.Interrupted.CtSign.Start

/-! The return instruction's handler and the end of the cycle on the signer's registers.
The kernel computes them; the general registers and the stack pointer stay variables. -/

@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Runtime.EntryCard.Interrupted.CtSign.HandlerRun
open IsaWitness.Release.Export.KernelReturn (handler ran after countersOff Checked)
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open CertiFFI.Programs.Signer.Runtime.Seal CertiFFI.Programs.Signer.Runtime.Seal.ArchWitness
open CertiFFI.Card.Interrupt.Entry.Interrupted.AfterReturn (written)
abbrev St := IsaWitness.Std.State

/-- The signer's entry address. -/
abbrev ctPC : BitVec 64 := CertiFFI.Programs.Signer.Function.Card.CTKernel.Shared.descriptor.pc

/-- The signer's general registers and stack pointer at its entry. -/
def g0 : Vector (BitVec 64) 31 := CertiFFI.Programs.Signer.Function.Card.CTKernel.Shared.descriptor.gpr
def sp0 : BitVec 64 := CertiFFI.Programs.Signer.Function.Card.CTKernel.Shared.descriptor.sp

/-- The user registers the return goes to: those of the witness with these general registers, stack
pointer and PC. -/
def userR (g : Vector (BitVec 64) 31) (sp pc : BitVec 64) : Regs :=
  let r := (initial .ctKernel ∅).regs
  { r with
    gpr := g
    SP_EL0 := sp
    _PC := pc
    PSTATE := { r.PSTATE with DIT := 1#1, SSBS := 1#1, BTYPE := 0#2 } }

/-- Registers of the kernel state that returns there. -/
def kernelRegs (g : Vector (BitVec 64) 31) (sp pc : BitVec 64) : Regs :=
  let r := userR g sp pc
  { r with
    _PC := 0x510800#64
    PSTATE := { r.PSTATE with EL := 2#2, SP := 1#1, I := 1#1, F := 1#1, A := 1#1, D := 1#1 }
    bank_BitVec_64 := ((r.bank_BitVec_64.set .ELR_EL2 pc).set .SPSR_EL2 0x1001000#64) }
def piped (r : Regs) : BitVec 32 := _update_EDSCR_Type_PipeAdv (IsaWitness.Std.Exception.edscrB r) 1#1

/-- Registers when the handler starts. `b` is what the fetch left in InGuardedPage. -/
def handlerRegs (g : Vector (BitVec 64) 31) (sp pc : BitVec 64) (b : Bool) : Regs :=
  let u := kernelRegs g sp pc
  let r1 := Register.MDCCSR_EL0.set (Sail.BitVec.updateSubrange (Register.MDCCSR_EL0.get u)
    30 29 (BitVec.slice (piped u) 29 2)) u
  let q := Register.ShouldAdvanceSS.set true
    (Register.ShouldAdvanceIT.set false (Register._EDSCR.set (piped u) r1))
  let f := Register.InGuardedPage.set b q
  Register.SEE.set 203 (Register.__currentCond.set 0xE#4
    (Register.__ThisInstr.set IsaWitness.Std.Cycle.eretWord
    (Register.__ThisInstrEnc.set .__A64 (Register.__ExclusiveMonitorSet.set false
      (Register.__BranchTaken.set false f)))))
def mid (g : Vector (BitVec 64) 31) (sp pc : BitVec 64) (m : St) (b : Bool) :=
  handler { m with regs := handlerRegs g sp pc b }
def fin (g : Vector (BitVec 64) 31) (sp pc : BitVec 64) (m : St) (b : Bool) :=
  IsaWitness.Std.UserView.userEnd (after (mid g sp pc m b))

/-- The registers after the return. -/
def landed (g : Vector (BitVec 64) 31) (sp pc : BitVec 64) : Regs :=
  written (userR g sp pc) pc 0x1001000#64 (userR g sp pc).SP_EL2 (Card.Interrupt.debugPipe (userR g sp pc))
variable (g : Vector (BitVec 64) 31) (sp : BitVec 64) (m : St) (b : Bool)
theorem midOk : ran (mid g sp ctPC m b) = true := by krfl
theorem counters : countersOff (after (mid g sp ctPC m b)).regs = true := by krfl
theorem finOk : ran (fin g sp ctPC m b) = true := by krfl
theorem finMem : (after (fin g sp ctPC m b)).mem = m.mem := by krfl

/-- The handler copies EDSCR bits into MDCCSR_EL0. The kernel computes this only without free
variables, so it is computed for registers zero; it does not depend on them. -/
def copied (g : Vector (BitVec 64) 31) (sp : BitVec 64) : BitVec 64 :=
  let u := kernelRegs g sp ctPC
  Sail.BitVec.updateSubrange (Register.MDCCSR_EL0.get u) 30 29 (BitVec.slice (piped u) 29 2)
theorem copied_zero : copied (Vector.replicate 31 0#64) 0#64 = 0#64 := by krfl
theorem copied_same : copied g sp = copied (Vector.replicate 31 0#64) 0#64 := by krfl
theorem finCopied : (after (fin g sp ctPC m b)).regs.bank_BitVec_64 .MDCCSR_EL0 = copied g sp := by krfl
theorem landedCopied : 0#64 = (landed g sp ctPC).bank_BitVec_64 .MDCCSR_EL0 := by krfl
theorem mdccsr : (after (fin g sp ctPC m b)).regs.bank_BitVec_64 .MDCCSR_EL0 =
    (landed g sp ctPC).bank_BitVec_64 .MDCCSR_EL0 :=
  (finCopied g sp m b).trans ((copied_same g sp).trans (copied_zero.trans (landedCopied g sp)))

/-- A closed start for the computation of PSTATE, whose fields the kernel also reads bit by bit. -/
def zeroRegs : Vector (BitVec 64) 31 := Vector.replicate 31 0#64
def zeroState : St := initial .ctKernel ∅
theorem pstate_same : (after (fin g sp ctPC m b)).regs.PSTATE =
    (after (fin zeroRegs 0#64 ctPC zeroState false)).regs.PSTATE := by krfl
theorem pstate_zero : (after (fin zeroRegs 0#64 ctPC zeroState false)).regs.PSTATE =
    (landed zeroRegs 0#64 ctPC).PSTATE := by krfl
theorem landed_pstate : (landed zeroRegs 0#64 ctPC).PSTATE = (landed g sp ctPC).PSTATE := by krfl
theorem pstate : (after (fin g sp ctPC m b)).regs.PSTATE = (landed g sp ctPC).PSTATE :=
  (pstate_same g sp m b).trans (pstate_zero.trans (landed_pstate g sp))
theorem finRegs : (after (fin g sp ctPC m b)).regs = landed g sp ctPC := by
  regs_rfl Bank_BitVec_64.MDCCSR_EL0 (mdccsr g sp m b) PSTATE (pstate g sp m b)

/-- The checks of `KernelReturn`, from every state with these registers. -/
theorem checked (h : m.regs = handlerRegs g sp ctPC b) : Checked m (landed g sp ctPC) := by
  have k : Checked { m with regs := handlerRegs g sp ctPC b } (landed g sp ctPC) :=
    ⟨midOk g sp m b, counters g sp m b, finOk g sp m b, finRegs g sp m b, finMem g sp m b⟩
  rw [← h] at k
  exact k
end CertiFFI.Programs.Signer.Runtime.EntryCard.Interrupted.CtSign.HandlerRun
