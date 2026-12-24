/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Interrupt.RegisterCheck
public import CertiFFI.Card.Bridge.Release.Export.KernelReturn
public import CertiFFI.Programs.Signer.Function.Runtime.EntryCard.Interrupted.PageOne.AfterMoveMemory

/-! The registers from the kernel's return instruction up to its decoding. -/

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

abbrev Mm := Std.ExtHashMap Nat (BitVec 8)
def kernelRegs (g : Vector (BitVec 64) 31) (sp pc : BitVec 64) : Regs :=
  let r := (initial .seal ∅).regs
  { r with
    _PC := 0x510800#64
    gpr := g
    SP_EL0 := sp
    PSTATE := { r.PSTATE with EL := 2#2, SP := 1#1, D := 1#1, A := 1#1, I := 1#1, F := 1#1 }
    bank_BitVec_64 := (r.bank_BitVec_64.set .ELR_EL2 pc).set .SPSR_EL2 0x1000#64 }
def u (g : Vector (BitVec 64) 31) (sp pc : BitVec 64) (M : Mm) : State :=
  { initial .seal M with regs := kernelRegs g sp pc }
def afterPrefix (r : Regs) : Regs :=
  Register._EDSCR.set (piped r) (Register.MDCCSR_EL0.set (Sail.BitVec.updateSubrange
    (Register.MDCCSR_EL0.get r) 30 29 (BitVec.slice (piped r) 29 2)) r)

variable (g : Vector (BitVec 64) 31) (sp pc : BitVec 64) (M : Mm)
theorem prefix_ok : ran (IsaWitness.Std.UserView.userPrefix (u g sp pc M)) = true := by krfl
theorem prefix_state : after (IsaWitness.Std.UserView.userPrefix (u g sp pc M)) =
    { u g sp pc M with regs := afterPrefix (kernelRegs g sp pc) } := by krfl
theorem fetchAddr : userFetchAddr { u g sp pc M with regs := afterPrefix (kernelRegs g sp pc) } =
    .ok 0x510800#64 (IsaWitness.Release.Export.KernelReturn.atFetch (u g sp pc M)) := by krfl
/-- Registers after the fetch. -/
def fetched : Regs :=
    Register.InGuardedPage.set false (IsaWitness.Release.Export.KernelReturn.atFetch
      (u g sp pc M)).regs
theorem f_el : (fetched g sp pc M).PSTATE.EL = 2#2 := by krfl
theorem f_nrw : (fetched g sp pc M).PSTATE.nRW = 0#1 := by krfl
theorem f_bt : (fetched g sp pc M).PSTATE.BTYPE = 0#2 := by krfl
theorem f_aa64 : featureAt (fetched g sp pc M) .FEAT_AA64EL0 = true := by krfl
theorem f_see : Register.SEE.get (fetched g sp pc M) = -1 := by krfl
theorem f_emu : Register.__emulator_termination_opcode.get (fetched g sp pc M) = none := by krfl
theorem f_counters : countersOff (fetched g sp pc M) = true := by krfl
theorem f_awake : haltedAt (beforeDecode (fetched g sp pc M)) = false := by krfl
/-- The start of the cycle copies EDSCR bits into MDCCSR_EL0. The kernel computes them only without
free variables, so they are computed for registers zero. They do not depend on the registers. -/
def copied : BitVec 64 :=
  Sail.BitVec.updateSubrange (Register.MDCCSR_EL0.get (kernelRegs g sp pc)) 30 29
    (BitVec.slice (piped (kernelRegs g sp pc)) 29 2)
theorem copied_zero : copied (Vector.replicate 31 0#64) 0#64 0#64 = 0#64 := by krfl
theorem copied_same : copied g sp pc = copied (Vector.replicate 31 0#64) 0#64 0#64 := by krfl
theorem mdc : Register.MDCCSR_EL0.get (fetched g sp pc M) = 0#64 :=
  (show _ = copied g sp pc by krfl).trans ((copied_same g sp pc).trans copied_zero)
end CertiFFI.Programs.Signer.Runtime.EntryCard.Interrupted.PageOne.Kernel
