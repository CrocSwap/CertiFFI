/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Runtime.SealWitness.Path.Ready
public import CertiFFI.Programs.Signer.Function.Runtime.Link.ModelJoint

public section
namespace CertiFFI.Programs.Signer.Runtime.Seal.Paths.Generated
open Sail OSWitness.Machine OSWitness.Contract OSWitness.Deploy OSWitness.Linux OSWitness.Standard
open OSWitness.Standard.SealStep OSWitness.Deploy.MemLink
open IsaWitness.Std IsaWitness.Std.MemModel.Bridge
open CertiFFI.Card.Rules.Release.Export
open CertiFFI.Programs.Signer.Runtime.SealWitness.Path
open CertiFFI.Card.OS.Standard.Call
set_option autoImplicit false

@[expose] def action (n : Nat) (s t : State) : _root_.OSWitness.Machine.RunStep := ⟨n,false,.cycle,s,t⟩

/-- Adjacent edges of the generated state sequence. The last state is
separate so it can close a prefix without an extra transition. -/
@[expose] def edges (n : Nat) (u : State) : List State → List _root_.OSWitness.Machine.RunStep
  | [] => []
  | s :: xs => action n s (xs.headD u) :: edges n u xs

/-- Model-only label. The log is the exact Sail suffix and read bytes are
the model results. No hardware observation or conformance is asserted. -/
@[expose] def label (n : Nat) (st : _root_.OSWitness.Machine.RunStep) : CycleObs where
  pre := st.pre
  post := st.post
  trace := {
    log := suffix st.pre st.post
    mem := st.pre.mem
    obs := fun i => (Thread.bytesOfLog Thread.armCls (suffix st.pre st.post) st.pre.mem 0 0)[i].val
    singleThreaded := st.n = n }

@[expose] def labels (n : Nat) (seq : List _root_.OSWitness.Machine.RunStep) := seq.map (fun st => some (label n st))

theorem head {s xs u} (p : Steps s xs u) : xs.headD u = s := by cases p <;> rfl

theorem cyclesOnly (n : Nat) (u : State) (xs : List State) :
    ∀ st ∈ edges n u xs, st.n = n ∧ st.env = false ∧ st.kind = .cycle := by
  induction xs with
  | nil => simp [edges]
  | cons s xs ih =>
    intro st h
    rw [edges,List.mem_cons] at h
    rcases h with rfl|h
    · exact ⟨rfl,rfl,rfl⟩
    · exact ih _ h

theorem states (n : Nat) {s xs u} (p : Steps s xs u) :
    s :: threadStates (edges n u xs) n = xs ++ [u] := by
  induction p with
  | nil => rfl
  | cons _ _ _ tail ih =>
    rw [edges,head tail]
    simp [threadStates,action] at ih ⊢
    exact ih

theorem model (r : LaunchRecord) (D : DeploymentConstraints r.os) (k : LinuxK)
    {s xs u} (el : s.regs.PSTATE.EL = 0#2) (p : Steps s xs u) :
    Path r.vvar r.vdso r.fa Rat D r.tidOf r.main k s
      (edges r.main u xs) (List.replicate (xs.length+1) k)
      (labels r.main (edges r.main u xs)) k u := by
  induction p with
  | nil => exact .nil _ _
  | @cons s t u xs cyc post log tail ih =>
    rw [edges,head tail,List.length_cons,List.replicate_succ]
    refine .cons rfl (.inl ⟨label r.main (action r.main s t),rfl,
      ⟨rfl,rfl,rfl,?_,cyc,el,post⟩,rfl⟩) (ih post)
    refine ⟨_,rfl,rfl,?_⟩
    change t = {t with mem := replayWrites (suffix s t) s.mem}
    rw [← log.replay]

theorem count (n : Nat) (u : State) (xs : List State) : (edges n u xs).length = xs.length := by
  induction xs <;> simp_all [edges]

theorem splitAtEntry (n : Nat) {s xs e ys u} (pre : Steps s xs e) (rest : Steps e ys u) :
    edges n u (xs ++ ys) = edges n e xs ++ edges n u ys := by
  induction pre with
  | nil => rfl
  | @cons s t e xs cyc el log tail ih =>
    rw [List.cons_append,edges,head (tail.append rest),edges,head tail,List.cons_append,ih rest]

theorem entryPrefix (r : LaunchRecord) (D : DeploymentConstraints r.os) (k : LinuxK)
    {s xs e ys u} (el : s.regs.PSTATE.EL = 0#2) (pre : Steps s xs e) (rest : Steps e ys u) :
    let seq := edges r.main u (xs ++ ys)
    let ks := List.replicate ((xs ++ ys).length+1) k
    let os := labels r.main seq
    ownIdx r.main seq xs.length = xs.length ∧
    Path r.vvar r.vdso r.fa Rat D r.tidOf r.main k s (seq.take xs.length)
      (ks.take (xs.length+1)) (os.take xs.length) k e := by
  dsimp only
  have te : (edges r.main u (xs ++ ys)).take xs.length = edges r.main e xs := by
    rw [splitAtEntry _ pre rest,← count r.main e xs,List.take_left]
  constructor
  · rw [ownIdx,te,List.filter_eq_self.mpr, count]
    intro st hm
    obtain ⟨a,b,_⟩ := cyclesOnly _ _ _ _ hm
    simp [a,b]
  · rw [labels,← List.map_take,te,List.take_replicate,List.length_append,
      Nat.min_eq_left (by omega)]
    exact model r D k el pre


theorem asList (n : Nat) (xs : List State) (u : State) :
    (edges n u xs).filter (fun st => st.n == n && !st.env) = edges n u xs := by
  apply List.filter_eq_self.mpr
  intro st hm
  obtain ⟨a,b,_⟩ := cyclesOnly _ _ _ _ hm
  simp [a,b]

theorem viewEq (r : LaunchRecord) {D : DeploymentConstraints r.os} {k : LinuxK}
    {s u : State} {xs : List State} {v : List LinuxK}
    (view : V1ProcessFrame.IndexedView r.os Rat D (r.tidOf r.main) r.main s k (edges r.main u xs)
      (List.replicate (xs.length+1) k) v k u) : v = List.replicate (xs.length+1) k := by
  have len : v.length = (threadStates (edges r.main u xs) r.main).length + 1 := view.length
  rw [threadStates,asList,List.length_map,count] at len
  apply List.ext_getElem?
  intro i
  by_cases lt : i < xs.length+1
  · rw [List.getElem?_replicate,ite_eq_left lt]
    cases i with
    | zero => exact view.first
    | succ i =>
      have h : i < (threadStates (edges r.main u xs) r.main).length := by
        rw [threadStates,asList,List.length_map,count]; omega
      obtain ⟨j,st,hj,_,_,_,_,eq⟩ := view.positions i _ (List.getElem?_eq_getElem h)
      have jlt : j < (edges r.main u xs).length := List.getElem?_eq_some_iff.mp hj |>.choose
      rw [count] at jlt
      apply eq.trans; change (List.replicate (xs.length+1) k)[j+1]? = some k; rw [List.getElem?_replicate,ite_eq_left (by omega)]
  · rw [List.getElem?_eq_none (Nat.le_trans (Nat.le_of_eq len) (Nat.le_of_not_gt lt)),
      List.getElem?_eq_none (by rw [List.length_replicate];omega)]

theorem noEnv (n : Nat) {xs u lo hi}
    (env : EnvSeg (edges n u xs) lo hi) (bound : hi ≤ xs.length) : lo = hi := by
  apply Classical.byContradiction; intro h
  have lt : lo < hi := Nat.lt_of_le_of_ne env.1 h
  have l : lo < (edges n u xs).length := by rw [count]; omega
  have e := env.2 lo _ (Nat.le_refl _) lt (List.getElem?_eq_getElem l)
  have f := (cyclesOnly n u xs _ (List.getElem_mem l)).2.1
  simp [f] at e

end CertiFFI.Programs.Signer.Runtime.Seal.Paths.Generated
end
