/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Runtime.EntryCard.Interrupted.PageFault.Kernel
public import CertiFFI.Programs.Signer.Function.Runtime.EntryCard.Interrupted.PageFault.Machine

/-! The signer's comparator, with a page fault at its first instruction. -/

@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Runtime.EntryCard.Interrupted.PageFault
open CertiFFI.Card.Interrupt CertiFFI.Card.Interrupt.Entry
open OSWitness.Contract OSWitness.Machine OSWitness.Linux OSWitness.Standard OSWitness.Deploy
open OSWitness.Standard.SealStep OSWitness.Deploy.MemLink OSWitness.Standard.SealHardware
open IsaWitness.Std (State)
open IsaWitness.Std.Translate
open CertiFFI.Programs.Signer.Runtime (SignerFootprint)
open CertiFFI.Programs.Signer.Runtime.EntryCard
open CertiFFI.Programs.Signer.Runtime.EntryCard.Interrupted.Comparator.Start
open CertiFFI.Programs.Signer.Runtime.EntryCard.Interrupted.Comparator.Landed (Landed deployed)
open CertiFFI.Programs.Signer.Runtime.EntryCard.Interrupted.Comparator.Returned (features)
open CertiFFI.Programs.Signer.Runtime.EntryCard.Interrupted.Comparator.Inputs (zeroWords)
open CertiFFI.Programs.Signer.Runtime.Seal CertiFFI.Programs.Signer.Runtime.Seal.ProgramWitness
open CertiFFI.Programs.Signer.Runtime.Seal.ArchWitness
open CertiFFI.Programs.Signer.Runtime.Seal.Evidence.Join
set_option autoImplicit false
set_option maxRecDepth 40000

/-- The comparator of the signer, run with one page fault. At the start `sC` every condition of the claim
holds, so the page of the two inputs is there. Then Linux takes that page away (`sE`: the same registers,
the page's table entry set to zero). The first instruction, a load, faults at the second input: a data
abort, which the processor takes to the kernel (`e`). In the next state (`t`) the page is back and the run
is at the same instruction. The rest of the run is the comparator's own, up to its return with the right
result.

What the kernel runs is not part of the statement, neither for taking the page away nor between the fault
and the return. That the page comes back is a step the contract allows for a resolved fault; no kernel code
is shown that does it. `t` is a state that a real return instruction reaches, from a kernel state that the
statement does not link to `e`.

The start is one concrete state built for this example. Both inputs are the number 0, read from memory, so
the comparator answers 0. The deployment is the signer's on the GB10, but with an empty program path, an
empty buffer list and every run admitted, so it is not the signer's real launch. -/
theorem comparatorPageFault : ∃ (e t : State) (a : LArgs),
    a.pa = comparatorArg0 ∧ a.pb = comparatorArg1 ∧ a.ret = entry ∧
    XL record a kernel sC ∧ OnCore sC ∧ InitialAccess record kernel sC ∧
    a.a = zeroWords ∧ a.b = zeroWords ∧
    hole = comparatorArg1 + 8#64 ∧ (el0ReadByte? sC hole).isSome ∧
    sE.regs = sC.regs ∧ el0ReadByte? sE hole = none ∧
    EntryStep Rat sE e ∧ Faulted sE e hole ∧ Landed t ∧
    ∃ M : RealSys, Physical record (deployed features) M
        IsaWitness.Chip.GB10.MemModel.gb10MemConfig sC ∧
      ∃ xs ks ls u, xs ≠ [] ∧ (∀ o ∈ ls, o.2 = .user) ∧
        let zs := removal :: handledFault t :: xs
        let os := (none,.environment) :: (none,.entry e) :: ls
        RealPath M kernel sC zs (kernel :: kernelE :: ks) os kernel u ∧ Fetches zs os ∧
        CardReturned a.ret u ∧
        (∀ st ∈ zs, ¬ CardReturned a.ret st.pre) ∧ Observed zs os ∧
        resultFrame record kernel sC (SignerFootprint record) 0
          (fun v => v = (a.a.lessThanBit a.b).toBitVec) kernel u ∧
        noDelta zs (os.map Prod.snd) := by
  obtain ⟨e,t,a,landed,step,fault,miss,regs,fetch,pa,pb,ret,init,ready,out,back⟩ := steps
  obtain ⟨za,zb⟩ := Comparator.Inputs.inputs init.1 pa pb
  have here : (el0ReadByte? sC hole).isSome := by
    refine init.1.resident.1 hole (.inr ⟨0, by decide, .inr ?_⟩)
    rw [hole_eq, pb]; exact (BitVec.add_zero _).symm
  have two : Steps record (deployed features) (SignerFootprint record)
      (entryControls (MachineProfile sC)) kernel kernelE sC sE t e removal (handledFault t) :=
    { start := rfl, gone := rfl, removed := out features, pc := by rw [regs], again := rfl
      stop := rfl, fetch := fetch, resolved := back _ }
  obtain ⟨M,phys,run⟩ := comparatorFaulted IsaWitness.Chip.GB10.MemModel.gb10MemConfig init two ready
  exact ⟨e,t,a,pa,pb,ret,init.1,init.2.1,init.2.2,za,zb,hole_eq,here,regs,miss,step,fault,landed,
    M,phys,run⟩

end CertiFFI.Programs.Signer.Runtime.EntryCard.Interrupted.PageFault
end
