/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Interrupt.RegisterCheck
public import CertiFFI.Card.Bridge.Release.Export.KernelReturn
public import CertiFFI.Programs.Signer.Function.Runtime.EntryCard.Interrupted.CtSign.Start

/-! The return instruction's handler and the end of the cycle on the signer's registers.
The kernel computes them; the general registers and the stack pointer stay variables. -/

@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Runtime.EntryCard.Interrupted.CtSign.Inside.HandlerRun
open IsaWitness.Release.Export.KernelReturn (handler ran after countersOff Checked)
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open CertiFFI.Programs.Signer.Runtime.Seal CertiFFI.Programs.Signer.Runtime.Seal.ArchWitness
open CertiFFI.Card.Interrupt.Entry.Interrupted.AfterReturn (written)
abbrev St := IsaWitness.Std.State

/-- The address of the call to the inner function: the eighth instruction. -/
def callPC : BitVec 64 := CertiFFI.Programs.Signer.Function.Card.CTKernel.Shared.descriptor.pc + 28#64
/-- The address after that call: the ninth instruction, the first of the clean-up. -/
def nextPC : BitVec 64 := CertiFFI.Programs.Signer.Function.Card.CTKernel.Shared.descriptor.pc + 32#64

/-- The saved program state with the flags `f`: user level, DIT set, SSBS clear. -/
def spsr (f : BitVec 4) : BitVec 64 := BitVec.setWidth 64 (f ++ 0x1000000#28)

/-- The user registers the return goes to: those of the witness with these flags, general registers,
stack pointer, floating-point status and PC. -/
def userR (f : BitVec 4) (g : Vector (BitVec 64) 31) (sp fs pc : BitVec 64) : Regs :=
  let r := (initial .ctKernel ∅).regs
  { r with
    gpr := g
    SP_EL0 := sp
    FPSR := fs
    _PC := pc
    PSTATE := { r.PSTATE with
      DIT := 1#1, SSBS := 0#1, BTYPE := 0#2
      N := Sail.BitVec.extractLsb f 3 3
      Z := Sail.BitVec.extractLsb f 2 2
      C := Sail.BitVec.extractLsb f 1 1
      V := Sail.BitVec.extractLsb f 0 0 } }

/-- Registers of the kernel state that returns there. -/
def kernelRegs (f : BitVec 4) (g : Vector (BitVec 64) 31) (sp fs pc : BitVec 64) : Regs :=
  let r := userR f g sp fs pc
  { r with
    _PC := 0x510800#64
    PSTATE := { r.PSTATE with EL := 2#2, SP := 1#1, I := 1#1, F := 1#1, A := 1#1, D := 1#1 }
    bank_BitVec_64 := ((r.bank_BitVec_64.set .ELR_EL2 pc).set .SPSR_EL2 (spsr f)) }
def piped (r : Regs) : BitVec 32 := _update_EDSCR_Type_PipeAdv (IsaWitness.Std.Exception.edscrB r) 1#1

/-- Registers when the handler starts. `b` is what the fetch left in InGuardedPage. -/
def handlerRegs (f : BitVec 4) (g : Vector (BitVec 64) 31) (sp fs pc : BitVec 64) (b : Bool) : Regs :=
  let u := kernelRegs f g sp fs pc
  let r1 := Register.MDCCSR_EL0.set (Sail.BitVec.updateSubrange (Register.MDCCSR_EL0.get u)
    30 29 (BitVec.slice (piped u) 29 2)) u
  let q := Register.ShouldAdvanceSS.set true
    (Register.ShouldAdvanceIT.set false (Register._EDSCR.set (piped u) r1))
  let f := Register.InGuardedPage.set b q
  Register.SEE.set 203 (Register.__currentCond.set 0xE#4
    (Register.__ThisInstr.set IsaWitness.Std.Cycle.eretWord
    (Register.__ThisInstrEnc.set .__A64 (Register.__ExclusiveMonitorSet.set false
      (Register.__BranchTaken.set false f)))))
def mid (f : BitVec 4) (g : Vector (BitVec 64) 31) (sp fs pc : BitVec 64) (m : St) (b : Bool) :=
  handler { m with regs := handlerRegs f g sp fs pc b }
def fin (f : BitVec 4) (g : Vector (BitVec 64) 31) (sp fs pc : BitVec 64) (m : St) (b : Bool) :=
  IsaWitness.Std.UserView.userEnd (after (mid f g sp fs pc m b))

/-- The registers after the return. -/
def landed (f : BitVec 4) (g : Vector (BitVec 64) 31) (sp fs pc : BitVec 64) : Regs :=
  written (userR f g sp fs pc) pc (spsr f) (userR f g sp fs pc).SP_EL2 (Card.Interrupt.debugPipe (userR f g sp fs pc))
variable (f : BitVec 4) (g : Vector (BitVec 64) 31) (sp fs pc : BitVec 64) (m : St) (b : Bool)

/-- The handler copies EDSCR bits into MDCCSR_EL0. The kernel computes this only without free
variables, so it is computed for registers zero; it does not depend on them. -/
def copied (f : BitVec 4) (g : Vector (BitVec 64) 31) (sp fs pc : BitVec 64) : BitVec 64 :=
  let u := kernelRegs f g sp fs pc
  Sail.BitVec.updateSubrange (Register.MDCCSR_EL0.get u) 30 29 (BitVec.slice (piped u) 29 2)
/-- A closed start for the computation of PSTATE, whose fields the kernel also reads bit by bit. -/
def zeroRegs : Vector (BitVec 64) 31 := Vector.replicate 31 0#64
def zeroState : St := initial .ctKernel ∅
theorem copied_zero : copied 0#4 zeroRegs 0#64 0#64 0#64 = 0#64 := by krfl
theorem copied_same : copied f g sp fs pc = copied 0#4 zeroRegs 0#64 0#64 0#64 := by krfl
theorem landedCopied : 0#64 = (landed f g sp fs pc).bank_BitVec_64 .MDCCSR_EL0 := by krfl
theorem landed_pstate : (landed f zeroRegs 0#64 0#64 pc).PSTATE = (landed f g sp fs pc).PSTATE := by krfl

/-- The handler's run for one value of the flags and one return address, for all other registers.
The kernel computes it only when these two are closed. -/
structure Runs (f : BitVec 4) (pc : BitVec 64) : Prop where
  midOk : ∀ g sp fs m b, ran (mid f g sp fs pc m b) = true
  counters : ∀ g sp fs m b, countersOff (after (mid f g sp fs pc m b)).regs = true
  finOk : ∀ g sp fs m b, ran (fin f g sp fs pc m b) = true
  finMem : ∀ g sp fs m b, (after (fin f g sp fs pc m b)).mem = m.mem
  finCopied : ∀ g sp fs m b,
    (after (fin f g sp fs pc m b)).regs.bank_BitVec_64 .MDCCSR_EL0 = copied f g sp fs pc
  same : ∀ g sp fs m b, (after (fin f g sp fs pc m b)).regs.PSTATE =
    (after (fin f zeroRegs 0#64 0#64 pc zeroState false)).regs.PSTATE
  zero : (after (fin f zeroRegs 0#64 0#64 pc zeroState false)).regs.PSTATE =
    (landed f zeroRegs 0#64 0#64 pc).PSTATE
  regs : ∀ g sp fs m b,
    (after (fin f g sp fs pc m b)).regs.bank_BitVec_64 .MDCCSR_EL0 =
      (landed f g sp fs pc).bank_BitVec_64 .MDCCSR_EL0 →
    (after (fin f g sp fs pc m b)).regs.PSTATE = (landed f g sp fs pc).PSTATE →
    (after (fin f g sp fs pc m b)).regs = landed f g sp fs pc

/-- Computes the handler's run for closed flags and a closed return address. The comparison of all
registers is left. -/
macro "handler_runs" : tactic => `(tactic| refine
  ⟨by intro g sp fs m b; krfl, by intro g sp fs m b; krfl, by intro g sp fs m b; krfl,
   by intro g sp fs m b; krfl, by intro g sp fs m b; krfl, by intro g sp fs m b; krfl, by krfl, ?_⟩)

/-- The checks of `KernelReturn`, from every state with these registers. -/
theorem Runs.checked {f : BitVec 4} {pc : BitVec 64} (r : Runs f pc)
    (h : m.regs = handlerRegs f g sp fs pc b) : Checked m (landed f g sp fs pc) := by
  have regs := r.regs g sp fs m b
    ((r.finCopied g sp fs m b).trans ((copied_same f g sp fs pc).trans
      (copied_zero.trans (landedCopied f g sp fs pc))))
    ((r.same g sp fs m b).trans (r.zero.trans (landed_pstate f g sp fs pc)))
  have k : Checked { m with regs := handlerRegs f g sp fs pc b } (landed f g sp fs pc) :=
    ⟨r.midOk g sp fs m b, r.counters g sp fs m b, r.finOk g sp fs m b, regs, r.finMem g sp fs m b⟩
  rw [← h] at k
  exact k

end CertiFFI.Programs.Signer.Runtime.EntryCard.Interrupted.CtSign.Inside.HandlerRun
