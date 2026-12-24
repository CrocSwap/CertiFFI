/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Runtime.EntryCard.Interrupted.PageOne.Handler

/-! The return instruction's handler on these registers, and the registers it leaves. -/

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

variable (g : Vector (BitVec 64) 31) (sp pc : BitVec 64) (M : Mm)

def start (s : State) : State := { s with regs := beforeEret (F g sp pc) }

/-- The address of the second instruction, at which the interrupt arrives. -/
abbrev ra : BitVec 64 := PageOne.pcA + 4#64
def end_ (s : State) := userEnd (after (handler (start g sp ra s)))

theorem h_ok (s : State) : ran (handler (start g sp ra s)) = true := by krfl
/-- The registers after the return, in the order in which the model writes them. -/
def back : Regs :=
  let r := kernelRegs g sp ra
  { r with
    _PC := ra
    PSTATE := (initial .seal ∅).regs.PSTATE
    __BranchTaken := true
    Branchtypetaken := .BranchType_ERET
    ShouldAdvanceSS := false
    ShouldAdvanceIT := false
    BTypeNext := 0#2
    __ThisInstrEnc := .__A64
    bank_BitVec_32 := (r.bank_BitVec_32.set ._EDSCR (piped r)).set .__ThisInstr eretWord
    bank_BitVec_64 := r.bank_BitVec_64.set .MDCCSR_EL0 0#64
    bank_Bool := (((r.bank_Bool.set .InGuardedPage false).set .__ExclusiveMonitorSet false).set
      .__InstructionStep false).set .InGuardedPage false
    bank_Int := r.bank_Int.set .SEE 203
    bank_BitVec_1 := r.bank_BitVec_1.set .EventRegister 1#1
    bank_BitVec_4 := r.bank_BitVec_4.set .__currentCond 0xE#4 }
theorem h_counters (s : State) : countersOff (after (handler (start g sp ra s))).regs = true := by
  krfl
end CertiFFI.Programs.Signer.Runtime.EntryCard.Interrupted.PageOne.Kernel
