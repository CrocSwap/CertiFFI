/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Card.CTKernel.CT0PublicPC
public import CertiFFI.Programs.Signer.Function.Card.CTKernel.CT0Transport

/-! Exact length and public program counter of a chain of one-cycle certificates. -/
@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Function.Card.CTKernel
open IsaWitness.Std IsaWitness.Std.TwoRun IsaWitness.Std.Leak IsaWitness.ModelIface.Model
open IsaWitness.Release.Export.FormInventory (fullInventory)
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.RegionRelLoop
open CertiFFI.Card.Walk.CT0Step CertiFFI.Card.Walk.OpStep
open CertiFFI.Programs.Signer.Function.CTKernel.Gen
open CertiFFI.Card.Rules.Release.TwoRun CT0KernelEnv CT0Route
set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 2400000

theorem scheduleOfSingleSteps {S : Nat → SLab} {n : Nat}
    {f : ∀ k, k < n → KernelLock (S k) (S (k+1))}
    (vis : ∀ i, i ≤ n → Loc.field ._PC ∈ (S i).lab.pub)
    (one : ∀ k hk, (f k hk).steps = 1) :
    (LockstepCert.chain S n f).steps = n ∧ Visible (LockstepCert.chain S n f) := by
  refine ⟨?_,PublicPC.chain vis one⟩
  clear vis
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [LockstepCert.chain]
    change (LockstepCert.chain S n _).steps + (f n _).steps = _
    rw [one,ih (fun i hi => one i (Nat.lt_succ_of_lt hi))]

end CertiFFI.Programs.Signer.Function.Card.CTKernel
end
