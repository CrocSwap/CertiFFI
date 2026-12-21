/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Card.CTKernel.SharedPlacement

/-! Specialize the translated grades to the two entry states. A one-run
first return and its event coverage are still required for each input.
The paired schedule supplies equality of the two traces. -/
@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Function.Card.CTKernel.Shared
open CertiFFI.Grades IsaWitness.Std IsaWitness.Std.Leak
open Sail Sail.ConcurrencyInterfaceV1
open EntryCT2
set_option autoImplicit false
set_option maxRecDepth 40000

def Covered (slot : Grades.CycleObs) : Prop :=
  (∃ w, lookupWord deployment.image slot.1 = some w) ∧
    ∃ sz va tag, Event.memRead (pa slot.1) sz va (.AK_ifetch ()) tag ∈ slot.2

theorem Covered.fetched {slot : Grades.CycleObs} (h : Covered slot) (i : Fin 2) :
    Fetched deployment (state i) slot := by
  obtain ⟨⟨w, lookup⟩, event⟩ := h
  obtain ⟨_, trans, bytes⟩ := wordAt i lookup
  exact ⟨w, _, lookup, trans, bytes, event⟩

variable {s t u : State} {n m : Nat} {o z : TraceObs}

private theorem firstHalt (i : Fin 2)
    (run : RunToReturn cycle deployment.image (state i) n s t o)
    (hits : ∀ slot ∈ o, Covered slot) :
    RunToHalt cycle (ReturnTo args.ret) n s t o := by
  induction run with
  | ret _ _ _ step back =>
    obtain ⟨w,lookup⟩ := (hits _ List.mem_cons_self).1
    exact .step (wordAt i lookup).1 step (.done (back.1.trans (entry i).link))
  | step _ step _ _ ih =>
    obtain ⟨w,lookup⟩ := (hits _ List.mem_cons_self).1
    exact .step (wordAt i lookup).1 step (ih fun a ha => hits a (List.mem_cons_of_mem _ ha))

private theorem uniqueHalt (a : RunToHalt cycle (ReturnTo args.ret) n s t o)
    (b : RunToHalt cycle (ReturnTo args.ret) m s u z) :
    n = m ∧ t = u ∧ o = z := by
  induction a generalizing m z with
  | done h =>
    cases b with
    | done => exact ⟨rfl,rfl,rfl⟩
    | step pre _ _ => exact (pre h).elim
  | step pre f _ ih =>
    cases b with
    | done h => exact (pre h).elim
    | step _ g tail =>
      cases CT0KernelEnv.userCycle_det f g
      obtain ⟨len, fin, obs⟩ := ih tail
      exact ⟨congrArg Nat.succ len,fin,congrArg (List.cons _) obs⟩

/-- Residual one-run and relational inputs, indexed only by the two actual
keys. No equal-trace or shared step-count premise. -/
structure Exercise : Prop where
  run : ∀ i, ∃ n t o, RunToReturn cycle deployment.image (state i) n (state i) t o ∧
    ∀ slot ∈ o, Covered slot
  boundary : ∀ i j n t o, RunToReturn cycle deployment.image (state i) n (state i) t o →
    Nonempty (Boundary deployment (state i) (state j) n)
  post : ∀ i n t o, RunToReturn cycle deployment.image (state i) n (state i) t o →
    ReturnFacts deployment (state i) t
  writes : ∀ i n t o, RunToReturn cycle deployment.image (state i) n (state i) t o →
    ∀ q, writtenPA o q → ∃ v, ctWriteScope args v ∧ pa v = q

theorem Exercise.coverage (e : Exercise) (h : pairInv s)
    (a : RunToHalt cycle (ReturnTo args.ret) n s t o) :
    RunToReturn cycle deployment.image s n s t o ∧ ∀ slot ∈ o, Fetched deployment s slot := by
  obtain ⟨i,rfl⟩ := h
  obtain ⟨m,u,z,run,hits⟩ := e.run i
  obtain ⟨rfl,rfl,rfl⟩ := uniqueHalt a (firstHalt i run hits)
  exact ⟨run,fun slot mem => (hits slot mem).fetched i⟩

theorem Exercise.runs (e : Exercise) : Runs deployment publicRegs publicByte pairInv := by
  refine ⟨?_, fun _ _ _ _ h a => (e.coverage h a).1, ?_⟩
  · rintro _ ⟨i,rfl⟩
    obtain ⟨n,t,o,run,hits⟩ := e.run i
    exact ⟨n,t,o,firstHalt i run hits⟩
  · rintro _ _ n t o ⟨i,rfl⟩ ⟨j,rfl⟩ _ a
    exact e.boundary i j n t o a

theorem Exercise.translated (e : Exercise) : Translated deployment publicRegs publicByte pairInv := by
  refine e.runs.translated ?_ ?_ ?_ distinct (fun _ _ _ _ h a => (e.coverage h a).2)
  · rintro _ ⟨i,rfl⟩
    exact entry i
  · rintro n _ t o ⟨i,rfl⟩ a
    exact e.post i n t o a
  · rintro n _ t o ⟨i,rfl⟩ a q hw
    obtain ⟨v,h,rfl⟩ := e.writes i n t o a q hw
    exact ⟨v,h,writePA i h⟩

theorem Exercise.grades (e : Exercise) :
    CT0Return cycle publicRegs publicByte pairInv args.ret ∧
    CT2_R4_Spec deployment.image cycle publicRegs publicByte pairInv args.ret deployment.policy ∧
    ResiduePolicy.WellFormedV2 deployment.policy deployment.regions ∧
    (∀ s, pairInv s → ∃ n t o, RunToReturn cycle deployment.image s n s t o ∧
      runNoSveSmeV2 deployment.image o ∧ ∀ slot ∈ o, Fetched deployment s slot) :=
  ⟨e.runs.ct0,kernelCT2Translated e.translated⟩

end CertiFFI.Programs.Signer.Function.Card.CTKernel.Shared
end
