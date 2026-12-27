/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Card.LessThanBit.SealCycleRun
public import OSWitness.Standard.Statements
public import CertiFFI.Card.Rules.Release.Export.SvebEnvRebuild

open IsaWitness.Release.Export.SvebEnvRebuild (SamePend)
@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Function.Card.LessThanBit.SealCycle
open CertiFFI.Card.OS.MemLink
open OSWitness.Machine OSWitness.Contract OSWitness.Standard OSWitness.Deploy.MemLink
open IsaWitness.Std (State)
open IsaWitness.Release.Export.SvebEnvRebuild (SamePend)
set_option autoImplicit false

open OSWitness.Deploy
variable {O : OSContract} {real : Type} [Sail.SailReal real] {D : DeploymentConstraints O}
  {tidOf : Nat → O.Tid} {main : Nat} {P : CycleProj} {x : RealRun}
  {seq : List RunStep} {ks : List O.K} {k0 : O.K}
  {j : Nat} {u : RunStep}

/-- The endpoint after exactly the own posts before raw index j. -/
def endpoint (x : RealRun) (main : Nat) (seq : List RunStep) (j : Nat) : Option State :=
  let ys := threadStates (seq.take j) main
  prevState x main ys ys.length

theorem endOwn (x : RealRun) (hj : seq[j]? = some u) (hn : u.n = main) (he : u.env = false) :
    endpoint x main seq (j+1) = some u.post := by
  simp only [endpoint, threadStates,List.take_add_one,hj,Option.toList_some,List.filter_append,
    List.filter_cons,hn,he,beq_self_eq_true,Bool.not_false,Bool.and_self,ite_true,
    List.filter_nil,List.map_append,List.map_cons,List.map_nil,List.length_append,
    List.length_cons,List.length_nil,prevState,List.getElem?_concat_length]

theorem endEnv (x : RealRun) (main : Nat) (hj : seq[j]? = some u) (he : u.env = true) :
    endpoint x main seq (j+1) = endpoint x main seq j := by
  simp [endpoint,threadStates,List.take_add_one,hj,he]

/-- A difference behind an environment step comes from this step or from an earlier one. -/
private theorem lastChange {α : Type _} (f : State → α) {s : State} {i : Nat} {r : RunStep}
    (hi : seq[i]? = some r) (he : r.env = true)
    (earlier : f s ≠ f r.pre → ∃ (m : Nat) (v : RunStep), m < i ∧ seq[m]? = some v ∧
      f v.post ≠ f v.pre ∧
      ∀ (l : Nat) (t : RunStep), m ≤ l → l < i → seq[l]? = some t → t.env = true)
    (ne : f s ≠ f r.post) : ∃ (m : Nat) (v : RunStep), m < i + 1 ∧ seq[m]? = some v ∧
      f v.post ≠ f v.pre ∧
      ∀ (l : Nat) (t : RunStep), m ≤ l → l < i + 1 → seq[l]? = some t → t.env = true := by
  have here : ∀ t, seq[i]? = some t → t.env = true := by
    intro t ht
    cases Option.some.inj (hi.symm.trans ht)
    exact he
  by_cases eq : f r.post = f r.pre
  · obtain ⟨m,v,lt,hv,change,trail⟩ := earlier (by rw [← eq]; exact ne)
    refine ⟨m,v,by omega,hv,change,?_⟩
    intro l t lo up ht
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ up) with rfl|before
    · exact here t ht
    · exact trail l t lo before ht
  · refine ⟨i,r,Nat.lt_succ_self _,hi,eq,?_⟩
    intro l t lo up ht
    have : l = i := by omega
    subst l
    exact here t ht

variable (run : SeqRunKWith O real D tidOf (Recorded P x) main x k0 seq ks)
include run

/-- An environment step changes no register except the pending interrupt. -/
private theorem envRegs (hj : seq[j]? = some u) (he : u.env = true) :
    SamePend u.pre.regs u.post.regs := by
  have h := run.2.2.1.1 j u hj
  cases hk : u.kind with
  | cycle =>
    rw [hk] at h
    exact absurd (he.symm.trans h.1) (by decide)
  | atomic =>
    rw [hk] at h
    obtain ⟨⟨_,_,_,_,a|a|a|a⟩,_⟩ := h
    · exact absurd (he.symm.trans a.1) (by decide)
    · exact absurd (he.symm.trans a.1) (by decide)
    · obtain ⟨_,_,_,_,_,_,_,_,eq,_⟩ := a
      exact .of_eq eq
    · obtain ⟨_,_,⟨i,eq⟩,_⟩ := a
      exact ⟨some i,congrArg (fun t : State => t.regs) eq⟩

/-- The previous own post (or launch) exists. Its registers are forced up to
the pending interrupt. Any difference in the registers or in the memory
requires a changing environment step after the last own post. No memory
equality is inferred from registers. -/
theorem endpointFacts (launch : LaunchK O tidOf main x k0) (hj : seq[j]? = some u) :
    ∃ s, endpoint x main seq j = some s ∧ SamePend s.regs u.pre.regs ∧
      (s.regs ≠ u.pre.regs → ∃ (m : Nat) (v : RunStep), m < j ∧ seq[m]? = some v ∧
        v.post.regs ≠ v.pre.regs ∧
        ∀ (i : Nat) (t : RunStep), m ≤ i → i < j → seq[i]? = some t → t.env = true) ∧
      (s.mem ≠ u.pre.mem → ∃ (m : Nat) (v : RunStep), m < j ∧ seq[m]? = some v ∧
        v.post.mem ≠ v.pre.mem ∧
        ∀ (i : Nat) (t : RunStep), m ≤ i → i < j → seq[i]? = some t → t.env = true) := by
  have hn := run.2.2.2.2.1
  induction j generalizing u with
  | zero =>
    obtain ⟨s,hs,_⟩ := launch
    have regs := run.2.2.2.1.1 0 u s hj (by rw [hn 0 u hj]; exact hs)
      (by intro m t lt; omega)
    exact ⟨{s with mem := x.init},by simp [endpoint,threadStates,prevState,hs],
      .of_eq regs,fun ne => False.elim (ne regs.symm),
      fun ne => False.elim (ne (run.2.2.1.2.1 u hj).symm)⟩
  | succ i ih =>
    have bound := (List.getElem?_eq_some_iff.mp hj).choose
    have hi : seq[i]? = some seq[i] := List.getElem?_eq_some_iff.mpr ⟨by omega,rfl⟩
    have mem := run.2.2.1.2.2.1 _ _ _ hi hj
    have regs := run.2.2.1.2.2.2 _ _ _ _ hi hj (Nat.lt_succ_self _)
      ((hn _ _ hi).trans (hn _ _ hj).symm) (by intro m t h k; omega)
    cases he : seq[i].env with
    | false =>
      exact ⟨_,endOwn x hi (hn _ _ hi) he,.of_eq regs,fun ne => False.elim (ne regs.symm),
        fun ne => False.elim (ne mem.symm)⟩
    | true =>
      obtain ⟨s,endAt,sr,badRegs,badMem⟩ := ih hi
      refine ⟨s,(endEnv x main hi he).trans endAt,
        (sr.trans (envRegs run hi he)).trans (.of_eq regs),?_,?_⟩
      · intro ne
        rw [regs] at ne
        exact lastChange (fun t => t.regs) hi he badRegs ne
      · intro ne
        rw [mem] at ne
        exact lastChange (fun t => t.mem) hi he badMem ne

end CertiFFI.Programs.Signer.Function.Card.LessThanBit.SealCycle
end
