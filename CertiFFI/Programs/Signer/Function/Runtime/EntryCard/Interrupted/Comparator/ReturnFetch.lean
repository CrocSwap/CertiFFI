/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Runtime.EntryCard.Interrupted.KernelFetch
public import CertiFFI.Programs.Signer.Function.Runtime.EntryCard.Interrupted.Comparator.Returned
public import CertiFFI.Programs.Signer.Function.Runtime.EntryCard.Interrupted.ReturnMemory
public import CertiFFI.Programs.Signer.Function.Runtime.EntryCard.Interrupted.Comparator.HandlerRun

/-! The fetch of the return instruction, computed from the 36 bytes it reads. -/

@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Runtime.EntryCard.Interrupted.Comparator.ReturnFetch
open CertiFFI.Card.Interrupt.Entry CertiFFI.Card.Interrupt.Entry.Interrupted
set_option autoImplicit false
open CertiFFI.Programs.Signer.Runtime.EntryCard.Interrupted.ReturnPage
open CertiFFI.Programs.Signer.Runtime.EntryCard.Interrupted.KernelFetch
open Sail ArmFull ArmFull.Functions
open CertiFFI.Programs.Signer.Runtime.EntryCard.Interrupted.Comparator.Start CertiFFI.Programs.Signer.Runtime.EntryCard.Interrupted.Comparator.Landed CertiFFI.Programs.Signer.Runtime.EntryCard.Interrupted.Comparator.Returned
set_option maxRecDepth 1000000
set_option maxHeartbeats 4000000
/-- The memory on which the fetch is computed. -/
def mem : ReturnPage.Mm := pick (FetchOk g0 sp0)
theorem good : (out mem (q g0 sp0 mem)).good = true := by krfl
theorem same : (out mem (q g0 sp0 mem)).state.mem = mem := by krfl
theorem two : (out mem (q g0 sp0 mem)).state.regs = { (q g0 sp0 mem).regs with
    bank_Bool := ((q g0 sp0 mem).regs.bank_Bool.set .__InstructionStep false).set .InGuardedPage false } := by
  krfl
theorem step : (q g0 sp0 mem).regs.bank_Bool .__InstructionStep = false := by krfl
/-- The fetch of the return instruction succeeds on every memory with these 36 bytes. -/
theorem all {m : ReturnPage.Mm} (hyp : Holds m) : FetchOk g0 sp0 m :=
  every (fun h => fetched h rfl good same two step) hyp
theorem fetchOk : FetchOk g0 sp0 memC := all (holdsBoot .comparator)
end CertiFFI.Programs.Signer.Runtime.EntryCard.Interrupted.Comparator.ReturnFetch
end
