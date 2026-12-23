/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Card.EntryResult
public import CertiFFI.Programs.Signer.Function.Runtime.EntryCard.RecordedRun

/-! The comparator, interrupted at its entry. A round is one arriving
interrupt, its entry into the kernel and the return. After any number of
rounds the comparator runs and returns on one machine that meets the physical
interface, and its signed result applies to that run. -/
@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Runtime.EntryCard
open OSWitness.Contract OSWitness.Machine OSWitness.Linux OSWitness.Deploy
open OSWitness.Standard OSWitness.Standard.SealStep OSWitness.Deploy.MemLink
open OSWitness.Standard.V1ProcessFrame (Source)
open OSWitness.Standard.SealHardware IsaWitness.Std.MemModel
open CertiFFI.Card.Rules.Release.Export.KitMem (TagClosed)
open CertiFFI.Card.Interrupt
open CertiFFI.Programs.Signer.Function.Card.LessThanBit (CardReturned)
open IsaWitness.Std (State)
set_option autoImplicit false
set_option maxRecDepth 40000

/-- An interrupt becomes pending and nothing else changes. -/
def Pends (s t : State) : Prop :=
  ∃ i : ArmFull.InterruptID,
    t = {s with regs := ArmFull.Register.__GIC_Pending.set (some i) s.regs}

/-- What every kernel edge of the run satisfies. -/
abbrev KernelEdge (r : LaunchRecord) (D : DeploymentConstraints r.os) (P : VA → Prop)
    (controls : State → Prop) (k : LinuxK) (st : RunStep) (src : Source) : Prop :=
  EntryY.Atomic r.vvar r.vdso r.fa Rat D r.tidOf r.main (TagClosed P) controls k st src k

/-- One interruption between instructions, from `s` to `t`: an interrupt
arrives, the processor takes it to `e`, and the kernel returns. `Ready` is
what the interrupted function needs to start. -/
structure Round (r : LaunchRecord) (D : DeploymentConstraints r.os) (P : VA → Prop)
    (controls Ready : State → Prop) (k : LinuxK) (s t : State)
    (arrive taken : RunStep) (e : State) : Prop where
  start : arrive.pre = s
  pends : Pends s arrive.post
  arrived : KernelEdge r D P controls k arrive .environment
  next : taken.pre = arrive.post
  /-- The interrupted instruction's fetch has no open translation choice. -/
  fetch : NoResidual.AtFetch taken.pre
  handled : KernelEdge r D P controls k taken (.entry e)
  stop : taken.post = t
  again : Ready t

/-- `n` rounds, with their kernel edges in order. -/
inductive Rounds (r : LaunchRecord) (D : DeploymentConstraints r.os) (P : VA → Prop)
    (controls Ready : State → Prop) (k : LinuxK) :
    Nat → State → List (RunStep × Source) → State → Prop
  | done (s : State) : Rounds r D P controls Ready k 0 s [] s
  | round {n : Nat} {s t u : State} {arrive taken : RunStep} {e : State}
      {rest : List (RunStep × Source)} :
      Round r D P controls Ready k s t arrive taken e →
      Rounds r D P controls Ready k n t rest u →
      Rounds r D P controls Ready k (n+1) s
        ((arrive,.environment) :: (taken,.entry e) :: rest) u

/-- What the comparator needs at its entry. -/
def ComparatorReady (r : LaunchRecord) (e : LArgs) (k : LinuxK) (s : State) : Prop :=
  XL r e k s ∧ OnCore s ∧ InitialAccess r k s

/-- The kernel edges of the machine are exactly those of the rounds. -/
def edgesOf (k : LinuxK) (steps : List (RunStep × Source)) : Edge := fun a st src b =>
  a = k ∧ b = k ∧ (st,src) ∈ steps

variable {r : LaunchRecord} {D : DeploymentConstraints r.os} {P : VA → Prop}
  {controls Ready : State → Prop} {k : LinuxK} {n : Nat} {s t : State}
  {steps : List (RunStep × Source)}

theorem Rounds.quiet (h : Rounds r D P controls Ready k n s steps t) :
    ∀ a ∈ steps, KernelEdge r D P controls k a.1 a.2 := by
  induction h with
  | done => simp
  | round one _ ih =>
    intro a mem
    rcases List.mem_cons.mp mem with rfl | mem
    · exact one.arrived
    rcases List.mem_cons.mp mem with rfl | mem
    · exact one.handled
    · exact ih a mem

theorem Rounds.ready (h : Rounds r D P controls Ready k n s steps t) (init : Ready s) :
    Ready t := by
  induction h with
  | done => exact init
  | round one _ ih => exact ih one.again

theorem Rounds.fetches (h : Rounds r D P controls Ready k n s steps t) :
    ∀ a ∈ steps, FetchAttempt a.1 a.2 := by
  induction h with
  | done => simp
  | round one _ ih =>
    intro a mem
    rcases List.mem_cons.mp mem with rfl | mem
    · rintro (h | ⟨_,h⟩) <;> cases h
    rcases List.mem_cons.mp mem with rfl | mem
    · exact fun _ => one.fetch
    · exact ih a mem

theorem Rounds.waiting (h : Rounds r D P controls Ready k n s steps t) {ret : VA}
    (out : ∀ u, Ready u → u.regs._PC ≠ ret) (init : Ready s) :
    ∀ a ∈ steps, ¬ CardReturned ret a.1.pre := by
  induction h with
  | done => simp
  | round one _ ih =>
    intro a mem
    rcases List.mem_cons.mp mem with rfl | mem
    · intro back
      exact out _ init (one.start ▸ back.2)
    rcases List.mem_cons.mp mem with rfl | mem
    · intro back
      obtain ⟨_,eq⟩ := one.pends
      have pc := back.2
      rw [one.next, eq] at pc
      exact out _ init pc
    · exact ih one.again a mem

/-- `n` interrupts arrived in these steps. -/
def arrivals (xs : List RunStep) (os : List Source) : Nat :=
  (List.zip xs os).countP fun a => match a.2 with | .environment => true | _ => false

theorem Rounds.count (h : Rounds r D P controls Ready k n s steps t) (ys : List RunStep)
    (os : List Source) (plain : ∀ o ∈ os, o = .user) :
    arrivals (steps.map (·.1) ++ ys) (steps.map (·.2) ++ os) = n := by
  induction h with
  | done =>
    unfold arrivals
    rw [List.countP_eq_zero]
    intro a mem
    rw [plain _ (List.of_mem_zip mem).2]
    simp
  | round _ _ ih =>
    unfold arrivals at ih ⊢
    simp [ih]

/-- The rounds prefix any path of a machine that has their edges. -/
theorem Rounds.before {M : RealSys} (h : Rounds r D P controls Ready k n s steps t)
    (edges : ∀ a ∈ steps, M.step k a.1 (none,a.2) k)
    {ys : List RunStep} {qs : List LinuxK} {ls : List (Option CycleObs × Source)} {u : State}
    (rest : RealPath M k t ys qs ls k u) :
    ∃ ks, RealPath M k s (steps.map (·.1) ++ ys) ks
      (steps.map (fun a => (none,a.2)) ++ ls) k u := by
  induction h with
  | done => exact ⟨qs,rest⟩
  | @round _ _ _ _ arrive taken e more one _ ih =>
    obtain ⟨ks,tail⟩ := ih (fun a h => edges a (.tail _ (.tail _ h))) rest
    rw [← one.stop] at tail
    exact ⟨_,.cons one.start (edges (arrive,.environment) (.head _))
      (.cons one.next (edges (taken,.entry e) (.tail _ (.head _))) tail)⟩

/-- After any number of rounds at its entry the comparator returns, on a
machine that meets the physical interface, and the signed result for real runs
holds of this run. -/
theorem comparatorInterrupted {e : LArgs} (C : ChipMemConfig) (init : ComparatorReady r e k s)
    (rounds : Rounds r D (SignerFootprint r) (entryControls (MachineProfile s))
      (ComparatorReady r e k) k n s steps t) :
    ∃ M : RealSys, Physical r D M C s ∧
      ∃ xs ks ls u, RealPath M k s xs ks ls k u ∧ Fetches xs ls ∧
        arrivals xs (ls.map Prod.snd) = n ∧ CardReturned e.ret u ∧
        (∀ st ∈ xs, ¬ CardReturned e.ret st.pre) ∧ Observed xs ls ∧
        resultFrame r k s (SignerFootprint r) 0
          (fun v => v = (e.a.lessThanBit e.b).toBitVec) k u ∧
        noDelta xs (ls.map Prod.snd) := by
  let atomic := edgesOf k steps
  have phys : Physical r D (recordedSys r.main atomic) C s := by
    apply recordedPhysical D C
    rintro a st src b ⟨rfl,rfl,mem⟩
    exact rounds.quiet _ mem
  obtain ⟨x,core,access⟩ := rounds.ready init
  obtain ⟨ys,qs,ms,u,path,_,_,plain,clean,done,first,_⟩ := comparatorReturns atomic x core access
  obtain ⟨ks,whole⟩ := rounds.before (M := recordedSys r.main atomic)
    (fun a mem => .inr ⟨rfl,rfl,rfl,mem⟩) path
  have out : ∀ v, ComparatorReady r e k v → v.regs._PC ≠ e.ret := by
    rintro v ⟨y,_⟩ back
    exact y.entry.retOut (back.symm.trans
      ((CertiFFI.Card.Rules.Release.Export.SvebAbiView.abiView_pc v y.env.level).symm.trans
        y.entry.pc))
  have early : ∀ st ∈ steps.map (·.1) ++ ys, ¬ CardReturned e.ret st.pre := by
    intro st mem
    rcases List.mem_append.mp mem with mem | mem
    · obtain ⟨a,at_,rfl⟩ := List.mem_map.mp mem
      exact rounds.waiting out init a at_
    · exact first st mem
  have fetch : Fetches (steps.map (·.1) ++ ys) (steps.map (fun a => (none,a.2)) ++ ms) := by
    intro i st label pos obs
    by_cases lt : i < steps.length
    · rw [List.getElem?_append_left (by simpa using lt)] at pos obs
      simp only [List.getElem?_map, List.getElem?_eq_getElem lt, Option.map_some,
        Option.some.injEq] at pos obs
      subst pos obs
      exact rounds.fetches _ (List.getElem_mem lt)
    · rw [List.getElem?_append_right (by simpa using Nat.le_of_not_lt lt)] at pos
      exact fun _ => clean st (List.mem_of_getElem? pos)
  obtain ⟨_,_,_,_,_,_,_,_,_,_,all⟩ :=
    ((comparatorResult r k s e ⟨init.1,init.2.1⟩ init.2.2).actual _ D C phys).1
  obtain ⟨seen,_,_,result,still⟩ := all _ _ _ _ _ whole fetch done early
  refine ⟨_,phys,_,_,_,u,whole,fetch,?_,done,early,seen,result,still⟩
  have labels : (steps.map (fun a => ((none : Option CycleObs),a.2)) ++ ms).map Prod.snd =
      steps.map (·.2) ++ ms.map Prod.snd := by simp
  rw [labels]
  apply rounds.count
  intro o mem
  obtain ⟨a,at_,rfl⟩ := List.mem_map.mp mem
  exact plain a at_

end CertiFFI.Programs.Signer.Runtime.EntryCard
end
