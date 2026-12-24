/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Runtime.EntryCard.Interrupted.KernelFetch
public import CertiFFI.Programs.Signer.Function.Runtime.EntryCard.Interrupted.PageOne.Landed
public import CertiFFI.Programs.Signer.Function.Runtime.EntryCard.Interrupted.ReturnMemory

/-! The fetch of the kernel's return instruction, computed from the 36 bytes it reads. -/

@[expose] public noncomputable section
open CertiFFI.Card.Interrupt.Entry CertiFFI.Card.Interrupt.Entry.Interrupted
namespace CertiFFI.Programs.Signer.Runtime.EntryCard.Interrupted.PageOne.ReturnFetch
open Sail ArmFull ArmFull.Functions
open CertiFFI.Programs.Signer.Runtime.EntryCard.Interrupted.ReturnPage (patchR holdsBoot)
open CertiFFI.Programs.Signer.Runtime.EntryCard.Interrupted.KernelFetch hiding fetched
open CertiFFI.Programs.Signer.Runtime.EntryCard.Interrupted.PageOne.Kernel (ra fetched)
abbrev uu := PageOne.Kernel.u
set_option maxRecDepth 1000000
set_option maxHeartbeats 4000000
abbrev boot := CertiFFI.Programs.Signer.Runtime.Seal.ArchWitness.memoryOf .seal
def memS : PageOne.Kernel.Mm := patchR boot
def spS : BitVec 64 :=
    (CertiFFI.Programs.Signer.Runtime.Seal.ArchWitness.initial .seal ∅).regs.SP_EL0
/-- The general registers after the mov: a fixed value. -/
def gS : Vector (BitVec 64) 31 := (Vector.ofFn PageOne.pairX).setIfInBounds 0 42#64
theorem hyp : Holds memS := holdsBoot .seal
abbrev St := IsaWitness.Std.State
/-- The state in which the fetch starts; its registers do not mention the memory. -/
def q (M : PageOne.Kernel.Mm) : St :=
    { CertiFFI.Programs.Signer.Runtime.Seal.ArchWitness.initial .seal M with
  regs := (IsaWitness.Release.Export.KernelReturn.atFetch (uu gS spS ra ∅)).regs }
theorem q_eq (M) : q M = IsaWitness.Release.Export.KernelReturn.atFetch (uu gS spS ra M) := by krfl
/-- The memory on which the fetch is computed. -/
def mem : PageOne.Kernel.Mm := pick (PageOne.FetchOk gS spS)
theorem good : (out mem (q mem)).good = true := by krfl
theorem same : (out mem (q mem)).state.mem = mem := by krfl
theorem two : (out mem (q mem)).state.regs = { (q mem).regs with
    bank_Bool := ((q mem).regs.bank_Bool.set .__InstructionStep false).set .InGuardedPage false } := by
  krfl
theorem step : (q mem).regs.bank_Bool .__InstructionStep = false := by krfl
/-- The fetch of the return instruction succeeds on every memory with these 36 bytes. -/
theorem all {m : PageOne.Kernel.Mm} (hyp : Holds m) : PageOne.FetchOk gS spS m := by
  refine every (fun h => ⟨?_⟩) hyp
  obtain ⟨f, eqn, regs, kept⟩ := KernelFetch.fetched h rfl good same two step
  exact ⟨f, (q_eq mem) ▸ eqn, regs.trans (by rw [q_eq]; rfl), kept⟩
theorem fetchOk : PageOne.FetchOk gS spS memS := all hyp
end CertiFFI.Programs.Signer.Runtime.EntryCard.Interrupted.PageOne.ReturnFetch
end
