/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Runtime.EntryCard.Interrupted.Comparator.ReturnFetch
public import CertiFFI.Programs.Signer.Function.Runtime.EntryCard.Interrupted.Comparator.InsideReturned

/-! The fetch of the return instruction when the comparator's first instruction has run. -/

@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Runtime.EntryCard.Interrupted.Comparator.InsideFetch
open CertiFFI.Programs.Signer.Runtime.EntryCard.Interrupted.Comparator.ReturnFetch (ks known mem mem_eq Out Out.good Out.state Out.eq selfSet)
open CertiFFI.Card.Interrupt.Entry CertiFFI.Card.Interrupt.Entry.Interrupted
set_option autoImplicit false
open CertiFFI.Programs.Signer.Runtime.EntryCard.Interrupted.ReturnPage
open Sail ArmFull ArmFull.Functions
open CertiFFI.Programs.Signer.Runtime.EntryCard.Interrupted.Comparator.Start CertiFFI.Programs.Signer.Runtime.EntryCard.Interrupted.Comparator.Landed CertiFFI.Programs.Signer.Runtime.EntryCard.Interrupted.Comparator.InsideReturned
open CertiFFI.Programs.Signer.Runtime.EntryCard.Interrupted.Comparator.Returned (g0 sp0)
set_option maxRecDepth 1000000
set_option maxHeartbeats 4000000
/-- The general registers after the first instruction: it loaded two words, both 0. -/
def g1 : Vector (BitVec 64) 31 := (g0.setIfInBounds 8 0#64).setIfInBounds 11 0#64
def out : Out := IsaWitness.Std.FetchByBytes.fetch (IsaWitness.Std.FetchByBytes.front ks fun a => mem.get? a) ∅ 0x510800#64 (CertiFFI.Programs.Signer.Runtime.EntryCard.Interrupted.Comparator.InsideReturned.q g1 sp0 mem)
theorem good : out.good = true := by krfl
theorem same : out.state.mem = mem := by krfl
theorem two : out.state.regs = { (CertiFFI.Programs.Signer.Runtime.EntryCard.Interrupted.Comparator.InsideReturned.q g1 sp0 mem).regs with
    bank_Bool := ((CertiFFI.Programs.Signer.Runtime.EntryCard.Interrupted.Comparator.InsideReturned.q g1 sp0 mem).regs.bank_Bool.set .__InstructionStep false).set .InGuardedPage false } := by
  krfl
theorem step : (CertiFFI.Programs.Signer.Runtime.EntryCard.Interrupted.Comparator.InsideReturned.q g1 sp0 mem).regs.bank_Bool .__InstructionStep = false := by krfl
theorem regs : out.state.regs = F g1 sp0 := by
  rw [two, selfSet _ _ _ step]
  rfl
theorem fetchOk : FetchOk g1 sp0 memC := by
  rw [← mem_eq]
  refine ⟨out.state, ?_, regs, same⟩
  have e : IsaWitness.Std.FetchByBytes.memOf out = mem := by
    rw [← same]
    cases out <;> rfl
  exact (IsaWitness.Std.FetchByBytes.fetch_of_known (List.cons_ne_nil _ _) known _ _ rfl e).trans (Out.eq good)
end CertiFFI.Programs.Signer.Runtime.EntryCard.Interrupted.Comparator.InsideFetch
end
