/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Runtime.EntryCard.Interrupted.KernelFetch
public import CertiFFI.Programs.Signer.Function.Runtime.EntryCard.Interrupted.CtSign.Returned
public import CertiFFI.Programs.Signer.Function.Runtime.EntryCard.Interrupted.ReturnMemory

/-! The fetch of the return instruction, computed from the 36 bytes it reads. -/

@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Runtime.EntryCard.Interrupted.CtSign.Fetch
set_option autoImplicit false
open CertiFFI.Programs.Signer.Runtime.EntryCard.Interrupted.ReturnPage
open CertiFFI.Programs.Signer.Runtime.EntryCard.Interrupted.KernelFetch
open Sail ArmFull ArmFull.Functions
open CertiFFI.Programs.Signer.Runtime.EntryCard.Interrupted.CtSign.Returned
open CertiFFI.Programs.Signer.Runtime.EntryCard.Interrupted.CtSign.HandlerRun (g0 sp0)

/-- The memory on which the fetch is computed. -/
def mem : ReturnPage.Mm := pick (FetchOk g0 sp0)
theorem good : (out mem (q g0 sp0 mem)).good = true := by krfl
theorem same : (out mem (q g0 sp0 mem)).state.mem = mem := by krfl
theorem two : (out mem (q g0 sp0 mem)).state.regs = { (q g0 sp0 mem).regs with
    bank_Bool := ((q g0 sp0 mem).regs.bank_Bool.set .__InstructionStep false).set .InGuardedPage false } := by
  krfl
theorem step : (q g0 sp0 mem).regs.bank_Bool .__InstructionStep = false := by krfl

/-- The fetch of the return instruction succeeds on every memory with these 36 bytes. -/
theorem fetchOk {m : Std.ExtHashMap Nat (BitVec 8)} (hyp : Hyp m ramR byteR) : FetchOk g0 sp0 m :=
  every (fun h => fetched h rfl good same two step) hyp
end CertiFFI.Programs.Signer.Runtime.EntryCard.Interrupted.CtSign.Fetch
end
