/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Runtime.EntryCard.Actual

@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Runtime.EntryCard
open CertiFFI.Card.Interrupt.Entry
open OSWitness.Contract OSWitness.Machine OSWitness.Linux OSWitness.Deploy
open OSWitness.Standard.SealStep OSWitness.Standard.SealHardware OSWitness.Deploy.MemLink
open OSWitness.Standard.V1ProcessFrame (Source)
open IsaWitness.Std (State)
set_option autoImplicit false

private theorem boundaryAt {xs : List RunStep} {i n : Nat} {a : RunStep}
    (atIndex : xs[i]? = some a) (own : (a.n == n && !a.env) = true) :
    (threadStates xs n)[(threadStates (xs.take i) n).length]? = some a.post := by
  induction xs generalizing i with
  | nil => simp at atIndex
  | cons b xs ih =>
    cases i with
    | zero =>
      simp at atIndex
      subst b
      simp [threadStates,own]
    | succ i =>
      have step := ih (i := i) (by simpa using atIndex)
      unfold threadStates at step ⊢
      by_cases taken : (b.n == n && !b.env) = true <;>
        simp only [List.take_succ_cons,List.filter_cons,taken,↓reduceIte,List.map_cons,List.length_cons,
          List.getElem?_cons_succ] <;> exact step

/-- Selection covers this particular index. The initial and boundary
indices are fixed by the path. A preceding environment action has no
boundary of its own, so its intermediate observation is supplied. -/
def SelectedBefore (hist : RunHistory) (input : NoResidual.Inputs) (n : Nat)
    (xs : List RunStep) (s : State) : Nat → Prop
  | 0 => input.selected n .start s.regs._PC
  | i + 1 => ∃ prev, xs[i]? = some prev ∧
    let count := (threadStates (xs.take i) n).length
    if prev.n == n && !prev.env then input.selected n (.boundary count) s.regs._PC
    else ∃ j, hist.atPoint n (.intermediate count j) = some s ∧
      input.selected n (.intermediate count j) s.regs._PC

theorem fetchesOfRun {r : LaunchRecord} {M : RealSys} {k l : LinuxK} {s t : State}
    {xs : List RunStep} {ks : List LinuxK} {ls : List (Option CycleObs × Source)}
    {hist : RunHistory} {input : NoResidual.Inputs}
    (path : RealPath M k s xs ks ls l t)
    (run : hist.run = runOf r.vvar r.vdso r.fa r.main s xs l)
    (holds : NoResidual.Holds hist input)
    (selected : ∀ (i : Nat) st label, xs[i]? = some st → ls[i]? = some label →
      (label.2 = .user ∨ ∃ u, label.2 = .entry u) →
      SelectedBefore hist input r.main xs st.pre i) : Fetches xs ls := by
  apply fetchesOfHistory holds
  intro i st label pos obs attempt
  have hit := selected i st label pos obs attempt
  cases i with
  | zero =>
    refine ⟨r.main,.start,?_,hit⟩
    simp [RunHistory.atPoint,run,runOf,path.first_pre st pos]
  | succ i =>
    obtain ⟨prev,hp,whereAt⟩ := hit
    dsimp only at whereAt
    split at whereAt
    · rename_i own
      refine ⟨r.main,.boundary (threadStates (xs.take i) r.main).length,?_,whereAt⟩
      simp [RunHistory.atPoint,run,runOf,path.chain i prev st hp pos,boundaryAt hp own]
    · obtain ⟨j,eq,sel⟩ := whereAt
      exact ⟨r.main,.intermediate _ j,eq,sel⟩

end CertiFFI.Programs.Signer.Runtime.EntryCard
end
