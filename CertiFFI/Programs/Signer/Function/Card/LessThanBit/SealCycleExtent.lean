/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Card.LessThanBit.SealCycleRun

open OSWitness.Deploy.MemLink (sealPos)
public section
namespace CertiFFI.Programs.Signer.Function.Card.LessThanBit.SealCycle
open OSWitness.Deploy.MemLink
open OSWitness.Deploy.MemLink OSWitness.Machine
set_option autoImplicit false

open OSWitness.Contract OSWitness.Deploy IsaWitness.Std.MemModel
variable {O : OSContract} {real : Type} [Sail.SailReal real] {D : DeploymentConstraints O}
  {tidOf : Nat → O.Tid} {main : Nat} {P : CycleProj} {C : ChipMemConfig}
  {x : RealRun} {seq : List RunStep} {ks : List O.K} {k0 : O.K}
  {j n : Nat} {st : RunStep} {c : CycleObs} {r : VA}


/-- A marker anywhere in the raw execution suffices to bound the *first*
recorded hit. This direction requires no limit on excess observations. -/
theorem reached_iff
    (recAt : ∀ j u, seq[j]? = some u → u.kind = .cycle → Recorded P x seq j u) :
    (∃ (i : Nat) (u : RunStep), seq[i]? = some u ∧ u.kind = .cycle ∧ u.pre.regs._PC = r) ↔
      ∃ m, sealPos P r x = some m ∧ m < cycleIdx seq seq.length := by
  constructor
  · rintro ⟨i,u,hi,hk,hpc⟩
    obtain ⟨b,ob,pre,_⟩ := recAt _ _ hi hk
    rw [pre] at hpc
    obtain ⟨m,hit,le⟩ := sealPos_le (r := r) ⟨b,ob,hpc⟩
    exact ⟨m,hit, Nat.lt_of_le_of_lt le (strict hi hk (List.getElem?_eq_some_iff.mp hi).choose)⟩
  · rintro ⟨m,hit,lt⟩
    obtain ⟨⟨b,ob,_⟩,_⟩ := sealPos_eq_some_iff.mp hit
    obtain ⟨i,u,hi,hk,_,_,hr,_⟩ := (cut recAt hit ob).mp lt
    exact ⟨i,u,hi,hk,hr⟩

/-- Own atomics can make the thread's state list longer than the cycle
sequence. Environment actions do not contribute to either count. -/
theorem count_le (run : SeqRunKWith O real D tidOf (Recorded P x) main x k0 seq ks)
    (view : (threadStates seq main).map userSide = (x.states main).map userSide) :
    cycleIdx seq seq.length ≤ (x.states main).length := by
  let cyc := fun st : RunStep => match st.kind with | .cycle => true | _ => false
  let own := fun st : RunStep => st.n == main && !st.env
  have h : (seq.filter own).filter cyc = seq.filter cyc := by
    rw [List.filter_filter]
    apply List.filter_congr
    intro u hu
    obtain ⟨i,hi⟩ := List.mem_iff_getElem?.mp hu
    have a := run.2.2.1.1 i u hi
    have b := run.2.2.2.2.1 i u hi
    cases hk : u.kind with
    | atomic => simp [cyc,hk]
    | cycle =>
      rw [hk] at a
      simp [own,b,a.1]
  have len := congrArg List.length view
  simp only [threadStates,List.length_map] at len
  rw [← len, cycleIdx,List.take_length]
  change (seq.filter cyc).length ≤ (seq.filter own).length
  rw [← h]
  exact List.length_filter_le _ _

end CertiFFI.Programs.Signer.Function.Card.LessThanBit.SealCycle
end
