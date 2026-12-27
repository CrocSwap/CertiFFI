/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Card.LessThanBit.SealCycleDonor
public import CertiFFI.Programs.Signer.Function.Card.LessThanBit.SealCycleSamples

open OSWitness.Deploy.MemLink (sealPos)
@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Function.Card.LessThanBit.SealCycle.ExcessSample
open OSWitness.Deploy.MemLink
open OSWitness.Deploy.MemLink OSWitness.Machine
set_option autoImplicit false

open OSWitness.Contract OSWitness.Deploy IsaWitness.Std.MemModel
variable {O : OSContract} {real : Type} [Sail.SailReal real] {D : DeploymentConstraints O}
  {tidOf : Nat → O.Tid} {main : Nat} {P : CycleProj} {C : ChipMemConfig}
  {x : RealRun} {seq : List RunStep} {ks : List O.K} {k0 : O.K}
  {j n : Nat} {st : RunStep} {c : CycleObs} {r : VA}



open SealPosWitness

/-- Empty history with a start, and a variant with an unlaunched secondary
thread contributing a state. Neither is asserted to be a deployment run. -/
def sample (extra : Bool) : RealRun where
  init := ∅
  start i := if i = 0 then some (stPC 0) else none
  states i := if extra && i == 1 then [stPC 4] else []
  output := ([], [])

def blank : CycleProj := ⟨fun _ _ => none⟩

theorem secondary :
    SingleThread 0 (sample false) ∧
    (∀ i, i ≠ 0 → (sample true).start i = none) ∧
    ¬ SingleThread 0 (sample true) := by
  refine ⟨fun i h => ⟨by simp [sample,h],rfl⟩,fun i h => by simp [sample,h],?_⟩
  intro bad
  have h := (bad 1 (by decide)).2
  cases h

/-- On the same kernel history a marker appears despite zero cycles.
Only the sequencing and projection properties are exercised here. -/
theorem zero (D : DeploymentConstraints O) (real : Type) [Sail.SailReal real]
    (tidOf : Nat → O.Tid) (k : O.K) :
    let z := sample false
    let Q := Excess.insert 0 blank (obsAt 4)
    SeqRunKWith O real D tidOf (Recorded blank z) 0 z k [] [k] ∧
    SeqRunKWith O real D tidOf (Recorded Q z) 0 z k [] [k] ∧
    (threadStates [] 0).map userSide = (z.states 0).map userSide ∧
    sealPos blank 4 z = none ∧ sealPos Q 4 z = some 0 ∧ cycleIdx [] 0 = 0 := by
  have run : SeqRunKWith O real D tidOf (Recorded blank (sample false)) 0 (sample false) k [] [k] := by
    simp [SeqRunKWith, SCRunWith, StartsAt]
  have h : sealPos blank 4 (sample false) = none := by
    apply sealPos_eq_none_iff.mpr
    intro i b hb
    cases hb
  exact ⟨run,Excess.unchanged run rfl,rfl,h,Excess.falseHit (c := obsAt 4) 0 h,rfl⟩

end CertiFFI.Programs.Signer.Function.Card.LessThanBit.SealCycle.ExcessSample
end
