/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Runtime.EntryCard.Interrupted.RoundMachine

/-! The comparator with one page fault at its first instruction, given the two kernel steps: Linux takes
a page away, and the load faults and the kernel brings the page back. -/

@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Runtime.EntryCard.Interrupted.PageFault
open OSWitness.Contract OSWitness.Machine OSWitness.Linux OSWitness.Deploy
open OSWitness.Standard OSWitness.Standard.SealStep OSWitness.Deploy.MemLink
open OSWitness.Standard.V1ProcessFrame (Source)
open OSWitness.Standard.SealHardware IsaWitness.Std.MemModel
open CertiFFI.Card.Rules.Release.Export.KitMem (TagClosed)
open CertiFFI.Card.Interrupt CertiFFI.Card.Interrupt.Entry
open CertiFFI.Programs.Signer.Runtime.EntryCard
open CertiFFI.Programs.Signer.Runtime.EntryCard.Interrupted.RoundMachine
open IsaWitness.Std (State)
set_option autoImplicit false
set_option maxRecDepth 40000

/-- The two kernel steps. `s` is the start, `s'` the state without the page, `t` the state after the
return. `k` is the kernel record at the start and after the return, `k'` the one without the page. The
processor takes the fault of the load at `s'` to `e`. -/
structure Steps (r : LaunchRecord) (D : DeploymentConstraints r.os) (P : VA → Prop)
    (controls : State → Prop) (k k' : LinuxK) (s s' t e : State) (removal fault : RunStep) :
    Prop where
  start : removal.pre = s
  gone : removal.post = s'
  removed : EntryY.Atomic r.vvar r.vdso r.fa Rat D r.tidOf r.main (TagClosed P) controls
    k removal .environment k'
  pc : s'.regs._PC = s.regs._PC
  again : fault.pre = s'
  stop : fault.post = t
  /-- The faulting instruction's fetch has no open translation choice. -/
  fetch : NoResidual.AtFetch s'
  resolved : EntryY.Atomic r.vvar r.vdso r.fa Rat D r.tidOf r.main (TagClosed P) controls
    k' fault (.entry e) k

/-- Exactly these two kernel steps. -/
def edges (k k' : LinuxK) (e : State) (removal fault : RunStep) : Edge := fun a st src b =>
  (a = k ∧ st = removal ∧ src = .environment ∧ b = k') ∨
    (a = k' ∧ st = fault ∧ src = .entry e ∧ b = k)

variable {r : LaunchRecord} {D : DeploymentConstraints r.os} {k k' : LinuxK} {s s' t e : State}
  {removal fault : RunStep}

/-- The comparator with one page fault. There is a machine that meets every condition of the claim, and on
it a run from `s` that starts with the two kernel steps. The rest of the run is the comparator's own. It
returns with the right result, and what the claim says of a real run holds of this one. -/
theorem comparatorFaulted {a : LArgs} (C : ChipMemConfig) (init : ComparatorReady r a k s)
    (steps : Steps r D (SignerFootprint r) (entryControls (MachineProfile s)) k k' s s' t e
      removal fault) (ready : ComparatorReady r a k t) :
    ∃ M : RealSys, Physical r D M C s ∧
      ∃ xs ks ls u, xs ≠ [] ∧ (∀ o ∈ ls, o.2 = .user) ∧
        let zs := removal :: fault :: xs
        let os := (none,.environment) :: (none,.entry e) :: ls
        RealPath M k s zs (k :: k' :: ks) os k u ∧ Fetches zs os ∧ CardReturned a.ret u ∧
        (∀ st ∈ zs, ¬ CardReturned a.ret st.pre) ∧ Observed zs os ∧
        resultFrame r k s (SignerFootprint r) 0
          (fun v => v = (a.a.lessThanBit a.b).toBitVec) k u ∧
        noDelta zs (os.map Prod.snd) := by
  let atomic := edges k k' e removal fault
  have phys : Physical r D (recordedSys r.main atomic) C s := by
    apply recordedPhysical D C
    rintro x st src y (⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩)
    · exact steps.removed
    · exact steps.resolved
  obtain ⟨x,core,access⟩ := ready
  obtain ⟨xs,ks,ls,u,path,some_,_,users,clean,done,first,_⟩ := comparatorReturns atomic x core.facts access
  have away : s.regs._PC ≠ a.ret := fun back => init.1.entry.retOut (back.symm.trans
    ((CertiFFI.Card.Rules.Release.Export.SvebAbiView.abiView_pc s init.1.env.level).symm.trans
      init.1.entry.pc))
  have whole : RealPath (recordedSys r.main atomic) k s (removal :: fault :: xs) (k :: k' :: ks)
      ((none,.environment) :: (none,.entry e) :: ls) k u := by
    refine .cons steps.start (.inr ⟨rfl,.inl ⟨rfl,rfl,rfl,rfl⟩⟩) ?_
    rw [steps.gone]
    refine .cons steps.again (.inr ⟨rfl,.inr ⟨rfl,rfl,rfl,rfl⟩⟩) ?_
    rw [steps.stop]; exact path
  have fetch : Fetches (removal :: fault :: xs)
      ((none,.environment) :: (none,.entry e) :: ls) := by
    intro i st label pos obs
    match i with
    | 0 =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at pos obs
      subst pos obs
      rintro (h | ⟨_,h⟩) <;> cases h
    | 1 =>
      simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at pos obs
      subst pos obs
      exact fun _ => steps.again ▸ steps.fetch
    | i+2 =>
      simp only [List.getElem?_cons_succ] at pos
      exact fun _ => clean st (List.mem_of_getElem? pos)
  have early : ∀ st ∈ removal :: fault :: xs, ¬ CardReturned a.ret st.pre := by
    intro st mem back
    rcases List.mem_cons.mp mem with rfl | mem
    · exact away (steps.start ▸ back.2)
    rcases List.mem_cons.mp mem with rfl | mem
    · exact away (steps.pc ▸ steps.again ▸ back.2)
    · exact first st mem back
  obtain ⟨_,_,_,_,_,_,_,_,_,_,all⟩ :=
    ((comparatorResult r k s a ⟨init.1,init.2.1⟩ init.2.2).actual _ D C phys).1
  obtain ⟨seen,_,_,result,still⟩ := all _ _ _ _ _ whole fetch done early
  exact ⟨_,phys,xs,ks,ls,u,some_,users,whole,fetch,done,early,seen,result,still⟩

end CertiFFI.Programs.Signer.Runtime.EntryCard.Interrupted.PageFault
end
