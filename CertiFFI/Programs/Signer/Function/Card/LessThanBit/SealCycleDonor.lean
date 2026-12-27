/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Card.LessThanBit.SealCycleExcess

open OSWitness.Deploy.MemLink (sealPos)
public section
namespace CertiFFI.Programs.Signer.Function.Card.LessThanBit.SealCycle.Excess
open OSWitness.Deploy.MemLink
open OSWitness.Deploy.MemLink OSWitness.Machine
set_option autoImplicit false

open OSWitness.Contract OSWitness.Deploy IsaWitness.Std.MemModel
variable {O : OSContract} {real : Type} [Sail.SailReal real] {D : DeploymentConstraints O}
  {tidOf : Nat → O.Tid} {main : Nat} {P : CycleProj} {C : ChipMemConfig}
  {x : RealRun} {seq : List RunStep} {ks : List O.K} {k0 : O.K}
  {j n : Nat} {st : RunStep} {c : CycleObs} {r : VA}



/-- Reusing a cycle from one executed run leaves all three per-observation
predicates true. This tests their scope, never a deployment projection. -/
theorem perObservation (main : Nat)
    (c2 : C2At O D C P) (isa : HwISAC O real D P) (range : CovRange O D P)
    {y : RealRun} (hy : D.Executes y) (obs : P.obs y j = some c) :
    C2At O D C (insert main P c) ∧ HwISAC O real D (insert main P c) ∧
    CovRange O D (insert main P c) := by
  have old : ∀ z, D.Executes z → ∀ i d, (insert main P c).obs z i = some d →
      ∃ w k, D.Executes w ∧ P.obs w k = some d := by
    intro z hz i d hd
    simp only [insert] at hd
    split at hd
    · obtain rfl := Option.some.inj hd
      exact ⟨y,j,hy,obs⟩
    · exact ⟨z,i,hz,hd⟩
  refine ⟨?_,?_,?_⟩
  · rintro tr ⟨z,i,d,hz,hd,ht⟩
    obtain ⟨w,k,hw,hk⟩ := old z hz i d hd
    exact c2 tr ⟨w,k,d,hw,hk,ht⟩
  · intro z hz i d hd
    obtain ⟨w,k,hw,hk⟩ := old z hz i d hd
    exact isa w hw k d hk
  · intro z hz i d hd
    obtain ⟨w,k,hw,hk⟩ := old z hz i d hd
    exact range w hw k d hk

/-- Given a miss and a donor cycle, the very same deployment still meets
all four projection-dependent whole-run conditions. No linked history of
the missed execution can realize the new first hit. -/
theorem beyondEveryRun
    (c2 : C2At O D C P) (isa : HwISAC O real D P) (range : CovRange O D P)
    (link : TrustLink O real D tidOf P main)
    {y : RealRun} (hy : D.Executes y) (obs : P.obs y j = some c)
    (hx : D.Executes x) (single : SingleThread main x) (missed : sealPos P c.pc x = none) :
    let Q := insert main P c
    C2At O D C Q ∧ HwISAC O real D Q ∧ CovRange O D Q ∧ TrustLink O real D tidOf Q main ∧
    (∃ k steps hist, SeqRunKWith O real D tidOf (Recorded Q x) main x k steps hist ∧
      (threadStates steps main).map userSide = (x.states main).map userSide) ∧
    sealPos Q c.pc x = some (x.states main).length ∧
    ∀ k steps hist, SeqRunKWith O real D tidOf (Recorded Q x) main x k steps hist →
      (threadStates steps main).map userSide = (x.states main).map userSide →
      ¬ ∃ (i : Nat) (u : RunStep), steps[i]? = some u ∧ u.kind = .cycle ∧
        u.pre.regs._PC = c.pc := by
  obtain ⟨a,b,d⟩ := perObservation main c2 isa range hy obs
  have l := preserves (c := c) link
  have hit := falseHit main missed
  obtain ⟨k₀,s₀,h₀,_,_,_,run₀,view₀,_⟩ := l x hx single
  refine ⟨a,b,d,l,⟨k₀,s₀,h₀,run₀,view₀⟩,hit,?_⟩
  intro k steps hist run view mark
  obtain ⟨m,hm,lt⟩ := (reached_iff (fun _ _ h e => recorded run h e)).mp mark
  obtain rfl := Option.some.inj (hm.symm.trans hit)
  exact Nat.not_lt_of_le (count_le run view) lt

end CertiFFI.Programs.Signer.Function.Card.LessThanBit.SealCycle.Excess
end
