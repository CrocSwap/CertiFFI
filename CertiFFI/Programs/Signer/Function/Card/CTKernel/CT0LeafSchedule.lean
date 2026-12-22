/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Card.CTKernel.CT0Transport

/-! Exact length and public program counter of a chain of one-cycle certificates. -/
@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Function.Card.CTKernel
open IsaWitness.Std IsaWitness.Std.TwoRun IsaWitness.Std.Leak IsaWitness.ModelIface.Model
open IsaWitness.Release.Export.FormInventory (fullInventory)
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.RegionRelLoop
open CertiFFI.Card.Walk.CT0Step CertiFFI.Card.Walk.OpStep
open CertiFFI.Card.Rules.Release.TwoRun CT0KernelEnv CT0Route
set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 2400000

abbrev KernelLock := LockstepCert Rat fullInventory eraseValue
def PublicPC {A B : SLab} (c : KernelLock A B) : Prop :=
  ∀ i, i ≤ c.steps → Loc.field ._PC ∈ (c.sched i).lab.pub

theorem PublicPC.seq {A B C : SLab} {a : KernelLock A B} {b : KernelLock B C}
    (ha : PublicPC a) (hb : PublicPC b) : PublicPC (a.seq b) := by
  intro i hi
  change i ≤ a.steps + b.steps at hi
  change Loc.field ._PC ∈ (if i ≤ a.steps then a.sched i else b.sched (i - a.steps)).lab.pub
  split
  · exact ha i (by omega)
  · exact hb _ (by omega)

theorem PublicPC.call {A B C D : SLab} {a : KernelLock A B} {b : KernelLock B C}
    {c : KernelLock C D} (ha : PublicPC a) (hb : PublicPC b) (hc : PublicPC c) :
    PublicPC (a.call b c) := (ha.seq hb).seq hc

theorem PublicPC.chain {S : Nat → SLab} {n : Nat}
    {f : ∀ k, k < n → KernelLock (S k) (S (k+1))}
    (vis : ∀ i, i ≤ n → Loc.field ._PC ∈ (S i).lab.pub)
    (one : ∀ k hk, (f k hk).steps = 1) : PublicPC (LockstepCert.chain S n f) := by
  induction n with
  | zero =>
    rw [LockstepCert.chain]
    exact fun _ _ => vis 0 (by decide)
  | succ n ih =>
    rw [LockstepCert.chain]
    apply PublicPC.seq
    · exact ih (fun i hi => vis i (by omega)) (fun k hk => one k _)
    intro i hi
    let c := f n (Nat.lt_succ_self n)
    change i ≤ c.steps at hi
    have h : c.steps = 1 := one n _
    change Loc.field ._PC ∈ (c.sched i).lab.pub
    by_cases z : i = 0
    · rw [z, c.headEq]; exact vis n (by omega)
    rw [show i = c.steps by omega, c.tailEq]
    exact vis _ (by omega)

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
