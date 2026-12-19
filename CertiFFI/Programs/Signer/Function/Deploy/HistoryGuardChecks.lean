/- SPDX-License-Identifier: Apache-2.0 -/
module
import CertiFFI.Programs.Signer.Function.Deploy.HistoryGuard

namespace CertiFFI.Programs.Signer.Function.Deploy.HistoryGuardChecks
open OSWitness.Machine OSWitness.Contract OSWitness.Standard OSWitness.Deploy
open IsaWitness.Std (State)
set_option autoImplicit false

/-- One good synchronous decomposition suffices to invalidate the extended
guard, even when another decomposition is an ordinary EL0 cycle. Either
event outcome is sufficient. -/
example {O : OSContract} {real : Type} [Sail.SailReal real] {D : DeploymentConstraints O}
    {tid : O.Tid} {x : RealRun} {main i : Nat} {ys : List State} {ks : List O.K}
    {P : O.K → State → O.K → State → Prop} {s p t s' : State} {k kp k' : O.K}
    (hs : prevState x main ys i = some s) (ht : ys[i]? = some s')
    (hk : ks[i]? = some k) (hl : ks[i + 1]? = some k')
    (chain : EnvChain O D tid k s kp p) (good : P k s kp p)
    (entry : EntryStep real p t) (sync : (entryOf p t).kind = .sync)
    (outcome : O.Event p t kp tid (.resume s' tid k') ∨
      (O.Event p t kp tid (.block k') ∧ s' = t)) :
    NoCallSince O real D tid P x main ys ks i i ∧
    ¬ NoCallSince O real D tid P x main ys ks i (i + 1) := by
  constructor
  · intro j _ _ _ _ _ _
    omega
  · intro extended
    exact extended i s s' k k' (Nat.le_refl _) (Nat.lt_succ_self _) hs ht hk hl
      ⟨kp, p, t, chain, good, entry, sync, outcome⟩

end CertiFFI.Programs.Signer.Function.Deploy.HistoryGuardChecks
