/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Runtime.Proofs.T3Transition
public import CertiFFI.Programs.Signer.Function.Runtime.Proofs.SealEnvironment

public section
set_option autoImplicit false
namespace CertiFFI.Programs.Signer.Runtime.T3
open CertiFFI.Programs.Signer.Function.Card.LessThanBit
open CertiFFI.Programs.Signer.Function.Deploy
open OSWitness.Machine OSWitness.Contract OSWitness.Standard OSWitness.Deploy OSWitness.Linux
open IsaWitness.Std (State)

/-- K1. Linux starts unlocked. A prefix ending at the deployment seal must
contain a lock-setting own step. No choice of environment chain followed by
a user cycle can explain this edge. This does not identify the actual call. -/
theorem lock_step {r : LaunchRecord} {D : DeploymentConstraints r.os} {x : RealRun}
    {ys : List State} {ks : List LinuxK} {s0 : State} {k0 kS : LinuxK} {L : Launcher}
    (pre : PrefixView r.os Rat D r.tidOf r.main x s0 k0 ys ks)
    (last : ks.getLast? = some kS) (hseal : SealedK L (r.tidOf r.main) kS) :
    ∃ i k k' s t, i < ys.length ∧ ks[i]? = some k ∧ ks[i+1]? = some k' ∧
      prevState x r.main ys i = some s ∧ ys[i]? = some t ∧
      OwnStep r.os Rat D (r.tidOf r.main) k s k' t ∧
      k.mlockedAll = false ∧ k'.mlockedAll = true ∧
      ∀ p, ¬ EnvChain r.os D (r.tidOf r.main) k s k' p := by
  obtain ⟨_, _, launch⟩ := pre.1
  obtain ⟨_, _, _, _, _, _, _, _, _, _, unlocked, _⟩ := launch.2.1
  obtain ⟨i, k, k', s, t, hi, hk, hk', hp, ht, step, off, on⟩ :=
    Pair.prefix_transition (r := r) pre last (fun q => !q.mlockedAll)
      (by simp [unlocked]) (by simp [hseal.locked])
  simp only [Bool.not_eq_true', Bool.not_eq_false'] at off on
  refine ⟨i, k, k', s, t, hi, hk, hk', hp, ht, step, off, on, ?_⟩
  intro p chain
  have same : k'.mlockedAll = k.mlockedAll := (seal_env_fields (L := L) chain).2.1
  rw [on, off] at same
  contradiction

end CertiFFI.Programs.Signer.Runtime.T3
