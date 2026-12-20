/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Runtime.EntryCard.Simulation
public import CertiFFI.Programs.Signer.Function.Runtime.EntryCard.Writes

public section
namespace CertiFFI.Programs.Signer.Runtime.EntryCard
open OSWitness.Contract OSWitness.Machine OSWitness.Linux OSWitness.Deploy
open OSWitness.Standard.V1ProcessFrame (Source)
open OSWitness.Standard.SealStep (PathOf)
open CertiFFI.Programs.Signer.Function.Card.LessThanBit (CardReturned)
open CertiFFI.Card.Rules.Release.Export.KitMem (TagClosed)
open IsaWitness.Std (State)
set_option autoImplicit false

variable {P : VA → Prop} {Config : LinuxK → State → Prop}
  {k l q : LinuxK} {s t : State} {ps xs : List RunStep} {ks : List LinuxK} {os : List Source}

/-- A code-coverage obligation. Supply is local to a single reference
instruction. No premise ranges over returning interrupted paths. -/
def Coverage (main : Nat) (P : VA → Prop) (Config : LinuxK → State → Prop)
    (k : LinuxK) (s : State) (ret : VA) : Prop :=
  ∀ ps ks os z, PathOf (user main) k s ps ks os k z →
    (∀ a ∈ ps, ¬ CardReturned ret a.pre) → Supported P Config k ps

/-- Generic transfer. The one uninterrupted run with its write bound
witnesses the claim for every returning execution, including retries.
The observer may depend on the final kernel (e.g. backed content). -/
theorem transfer {r : LaunchRecord} {D : DeploymentConstraints r.os} {ret : VA}
    {N : Nat} {W : List RunStep → VA → Prop} {post : LinuxK → State → Prop}
    (pureRun : progress r.main N ret W (post k) k s)
    (valid : Config k s) (cover : Coverage r.main P Config k s ret)
    (stable : StableWrites W)
    (observe : ∀ z l t, CardReturned ret z → CardReturned ret t →
      Same P k z l t → post k z → post l t) :
    ∃ ps refK refO z, PathOf (user r.main) k s ps refK refO k z ∧
      ps.length ≤ N ∧ CardReturned ret z ∧ (∀ p ∈ ps, ¬ CardReturned ret p.pre) ∧
      post k z ∧ boundedWrites W ps ∧
      ∀ xs ks os l t, PathOf (atConfig r D P Config) k s xs ks os l t →
        CardReturned ret t → (∀ a ∈ xs, ¬ CardReturned ret a.pre) →
        Configured Config xs ks ∧ FetchesOK xs os ∧ Matches P k ps xs ks os ∧ Same P k z l t ∧ post l t ∧
          attempts W xs os := by
  obtain ⟨ps,refK,refO,z,ref,len,last,early,result,writes⟩ := pureRun
  refine ⟨ps,refK,refO,z,ref,len,last,early,result,writes,?_⟩
  intro xs ks os l t actual finish first
  have initial : Same P k s k s := ⟨rfl,fun _ _ => rfl⟩
  obtain ⟨sync,final,configured,fetched⟩ := simulate actual finish first ref last early
    (cover _ _ _ _ ref early) valid valid initial.near
  exact ⟨configured,fetched,sync,final,observe z l t last finish final result,sync.writes stable writes⟩

open CertiFFI.Card (CardFrame PreservedV1)
open CertiFFI.Card.OS.Standard (abiView)

private theorem kept {a b u : UserSide} (same : a.regs = b.regs)
    (frame : PreservedV1 u a) : PreservedV1 u b := by
  unfold PreservedV1 abiView at *
  rw [← same]
  exact frame

/-- Lift the logical caller frame through migration. No current read or
fetch permission is inferred from equality of logical content. -/
theorem Same.frame {r : LaunchRecord} {F W : VA → Prop} {n : Nat} {v : UserSide}
    (eq : Same P k s l t) (sub : ∀ x, F x → P x)
    (frame : CardFrame r.os.space F W n q v k (userSide s)) :
    CardFrame r.os.space F W n q v l (userSide t) := by
  refine ⟨kept eq.regs frame.1,?_⟩
  intro x hx hw hn
  exact (eq.bytes x ⟨x,sub x hx,rfl⟩).symm.trans (frame.2 x hx hw hn)

section


variable {main : Nat} {ret : VA} {P : VA → Prop} {Config : LinuxK → State → Prop}
  {k l m : LinuxK} {s z t : State} {ps xs : List RunStep}
  {ks qs : List LinuxK} {os ls : List Source}

private theorem uniqueStep {p q : RunStep} {o a : Source}
    (hp : user main k p o l) (hq : user main k q a m) (pre : p.pre = q.pre) :
    p = q ∧ l = m := by
  obtain ⟨_,pn,pk,pe,kl,pc,_⟩ := hp
  obtain ⟨_,qn,qk,qe,km,qc,_⟩ := hq
  unfold SailCycleV42 at pc qc
  rw [pre,qc] at pc
  have post : p.post = q.post := by injection pc with _ h; exact h.symm
  refine ⟨?_,kl.symm.trans km⟩
  cases p
  cases q
  simp only [RunStep.mk.injEq]
  exact ⟨pn.trans qn.symm,pe.trans qe.symm,pk.trans qk.symm,pre,post⟩

/-- A pure execution that has not yet returned is a prefix of any
returning pure execution from the same state. This uses determinism of
the full cycle, including its initial SEE reset, only on the pure side. -/
theorem userPrefix (ref : PathOf (user main) k s ps ks os l z)
    (last : CardReturned ret z) (run : PathOf (user main) k s xs qs ls m t)
    (before : ∀ st ∈ xs, ¬ CardReturned ret st.pre) : xs <+: ps := by
  induction ref generalizing xs qs ls with
  | nil =>
    cases run with
    | nil => exact ⟨[],rfl⟩
    | @cons _ _ _ _ _ q _ _ _ _ eq _ _ =>
      exact (before q (by simp) (eq.symm ▸ last)).elim
  | @cons _ _ _ _ _ p _ rest _ _ eq step _ ih =>
    cases run with
    | nil => exact ⟨_,rfl⟩
    | @cons _ _ _ _ _ q _ tail _ _ eq' step' next =>
      obtain ⟨rfl,rfl⟩ := uniqueStep step step' (eq.trans eq'.symm)
      obtain ⟨ys,rfl⟩ := ih last next (fun a ha => before a (List.mem_cons_of_mem _ ha))
      exact ⟨ys,rfl⟩

/-- The instruction supplier need only cover one reference path to
first return. This does not bound the length of interrupted executions. -/
theorem coverage_iff_supported (ref : PathOf (user main) k s ps ks os k z)
    (last : CardReturned ret z) (first : ∀ p ∈ ps, ¬ CardReturned ret p.pre) :
    Coverage main P Config k s ret ↔ Supported P Config k ps := by
  refine ⟨fun cover => cover _ _ _ _ ref first,?_⟩
  intro supported xs qs ls t run before p hp
  exact supported p ((userPrefix ref last run before).subset hp)

end
end CertiFFI.Programs.Signer.Runtime.EntryCard
end
