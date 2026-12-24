/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Runtime.EntryCard.Interrupted.KernelFetch
public import CertiFFI.Programs.Signer.Function.Runtime.EntryCard.Interrupted.ReturnMemory
public import CertiFFI.Programs.Signer.Function.Runtime.EntryCard.Interrupted.Comparator.InsideReturned
public import CertiFFI.Programs.Signer.Function.Runtime.EntryCard.Interrupted.Comparator.Less.Start

/-! The fetch of the return instruction when the comparator's first instruction has loaded two nonzero
words. -/

@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Runtime.EntryCard.Interrupted.Comparator.Less.Fetch
open CertiFFI.Card.Interrupt.Entry CertiFFI.Card.Interrupt.Entry.Interrupted
set_option autoImplicit false
open CertiFFI.Programs.Signer.Runtime.EntryCard.Interrupted.ReturnPage
open CertiFFI.Programs.Signer.Runtime.EntryCard.Interrupted.KernelFetch
open Sail ArmFull ArmFull.Functions
open CertiFFI.Programs.Signer.Runtime.EntryCard.Interrupted.Comparator.Start (memC)
open CertiFFI.Programs.Signer.Runtime.EntryCard.Interrupted.Comparator.Less.Start CertiFFI.Programs.Signer.Runtime.EntryCard.Interrupted.Comparator.InsideReturned
open CertiFFI.Programs.Signer.Runtime.EntryCard.Interrupted.Comparator.Returned (g0 sp0)
set_option maxRecDepth 1000000
set_option maxHeartbeats 4000000
/-- The general registers after the first instruction: it loaded the words 7 and 3. -/
def g1 : Vector (BitVec 64) 31 := (g0.setIfInBounds 8 7#64).setIfInBounds 11 3#64
/-- The example's memory still holds the 36 bytes: the three written bytes lie elsewhere. -/
theorem holds : Holds memL := by
  intro a h
  have z : putAt a = none := by
    simp only [ramR, isTab, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
    unfold putAt
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
  refine (put_get _ a).trans ?_
  rw [z]
  exact holdsBoot .comparator a h
/-- The memory on which the fetch is computed. -/
def mem : ReturnPage.Mm := pick (FetchOk g1 sp0)
theorem good : (out mem (q g1 sp0 mem)).good = true := by krfl
theorem same : (out mem (q g1 sp0 mem)).state.mem = mem := by krfl
theorem two : (out mem (q g1 sp0 mem)).state.regs = { (q g1 sp0 mem).regs with
    bank_Bool := ((q g1 sp0 mem).regs.bank_Bool.set .__InstructionStep false).set .InGuardedPage false } := by
  krfl
theorem step : (q g1 sp0 mem).regs.bank_Bool .__InstructionStep = false := by krfl
/-- The fetch of the return instruction succeeds on every memory with these 36 bytes. -/
theorem all {m : ReturnPage.Mm} (hyp : Holds m) : FetchOk g1 sp0 m :=
  every (fun h => fetched h rfl good same two step) hyp
theorem fetchOk : FetchOk g1 sp0 memL := all holds
end CertiFFI.Programs.Signer.Runtime.EntryCard.Interrupted.Comparator.Less.Fetch
end
