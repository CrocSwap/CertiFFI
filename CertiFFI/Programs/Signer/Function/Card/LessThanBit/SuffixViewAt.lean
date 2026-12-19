/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Card.LessThanBit.SuffixBody

@[expose] public section
set_option autoImplicit false

namespace CertiFFI.Programs.Signer.Function.Card.LessThanBit
open Sail IsaWitness.Std OSWitness.Machine OSWitness.Contract OSWitness.Standard OSWitness.Deploy

/-- M5 → SP. The state list is fixed by the chosen run. M3's view records
retain the run positions and the endpoints of each environment segment. -/
def SuffixViewAt (O : OSContract) (real : Type) [SailReal real] (D : DeploymentConstraints O)
    (tidOf : Nat → O.Tid) (main : Nat) (x : RealRun) (s0 : State) (kS : O.K)
    (seq : List RunStep) (ks vs : List O.K) : Prop :=
  (threadStates seq main).map userSide <:+ (x.states main).map userSide ∧
  ks[0]? = some kS ∧
  vs.length = (threadStates seq main).length + 1 ∧ vs[0]? = some kS ∧
  (∀ i b, (threadStates seq main)[i]? = some b → ViewAt O main seq ks vs i b) ∧
  (∀ i a b ka kb, (s0 :: threadStates seq main)[i]? = some a →
    (threadStates seq main)[i]? = some b → vs[i]? = some ka → vs[i + 1]? = some kb →
    OwnStepP O real D (SegEnds main s0 seq ks i) (tidOf main) ka a kb b) ∧
  ∃ kl sl kf p, vs[(threadStates seq main).length]? = some kl ∧
    (s0 :: threadStates seq main)[(threadStates seq main).length]? = some sl ∧
    EnvChain O D (tidOf main) kl sl kf p ∧ O.Output kf = x.output

end CertiFFI.Programs.Signer.Function.Card.LessThanBit
