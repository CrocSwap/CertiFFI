/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Card.LessThanBit.SealCycleExtent

open OSWitness.Deploy.MemLink (sealPos)
@[expose] public section
namespace CertiFFI.Programs.Signer.Function.Card.LessThanBit.SealCycle.Excess
open OSWitness.Deploy.MemLink
open OSWitness.Deploy.MemLink OSWitness.Machine
set_option autoImplicit false

open OSWitness.Contract OSWitness.Deploy IsaWitness.Std.MemModel
variable {O : OSContract} {real : Type} [Sail.SailReal real] {D : DeploymentConstraints O}
  {tidOf : Nat → O.Tid} {main : Nat} {P : CycleProj} {C : ChipMemConfig}
  {x : RealRun} {seq : List RunStep} {ks : List O.K} {k0 : O.K}
  {j n : Nat} {st : RunStep} {c : CycleObs} {r : VA}



/-- Negative control only. Insert an observation at an index beyond
every cycle that can be justified by this execution's state list. -/
def insert (main : Nat) (P : CycleProj) (c : CycleObs) : CycleProj where
  obs x i := if i = (x.states main).length then some c else P.obs x i

/-- The history does not constrain this index, even if the last own
step is a cycle. Retain the same launch, sequence and kernel records. -/
theorem unchanged (run : SeqRunKWith O real D tidOf (Recorded P x) main x k0 seq ks)
    (view : (threadStates seq main).map userSide = (x.states main).map userSide) :
    SeqRunKWith O real D tidOf (Recorded (insert main P c) x) main x k0 seq ks := by
  refine ⟨run.1,run.2.1,⟨?_,run.2.2.1.2⟩,run.2.2.2⟩
  intro i u hi
  have a := run.2.2.1.1 i u hi
  cases hk : u.kind with
  | atomic => rw [hk] at a; exact a
  | cycle =>
    rw [hk] at a
    obtain ⟨env,b,obs,pre,post⟩ := a
    have lt := Nat.lt_of_lt_of_le (strict hi hk (List.getElem?_eq_some_iff.mp hi).choose)
      (count_le run view)
    exact ⟨env,b,by simp only [insert,ite_eq_right (Nat.ne_of_lt lt),obs],pre,post⟩

theorem preserves (link : TrustLink O real D tidOf P main) :
    TrustLink O real D tidOf (insert main P c) main := by
  intro y hy sy
  obtain ⟨k,steps,hist,kf,l,g,run,view,last,out⟩ := link y hy sy
  exact ⟨k,steps,hist,kf,l,g,unchanged run view,view,last,out⟩

/-- A genuine miss becomes a hit at the excess index. -/
theorem falseHit (main : Nat) (missed : sealPos P c.pc x = none) :
    sealPos (insert main P c) c.pc x = some (x.states main).length := by
  refine sealPos_eq_some_iff.mpr ⟨⟨c,by simp [insert],rfl⟩,?_⟩
  intro j hj b ob
  simp only [insert,ite_eq_right (Nat.ne_of_lt hj)] at ob
  exact sealPos_eq_none_iff.mp missed j b ob

end CertiFFI.Programs.Signer.Function.Card.LessThanBit.SealCycle.Excess
end
