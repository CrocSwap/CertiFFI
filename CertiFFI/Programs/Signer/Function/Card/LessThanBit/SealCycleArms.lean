/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Card.LessThanBit.SealCycleGuard
public import CertiFFI.Programs.Signer.Function.Card.LessThanBit.SealCycleExtent

open OSWitness.Deploy.MemLink (sealPos)
public section
namespace CertiFFI.Programs.Signer.Function.Card.LessThanBit.SealCycle
open OSWitness.Deploy.MemLink
open OSWitness.Machine OSWitness.Contract OSWitness.Standard OSWitness.Deploy.MemLink
open IsaWitness.Std (State)
set_option autoImplicit false

variable {P : CycleProj} {x : RealRun} {r lb : VA} {main off : Nat}
  {seq : List RunStep} {ys : List State}

variable
    (recAt : ∀ j u, seq[j]? = some u → u.kind = .cycle → Recorded P x seq j u)
    (init : ∀ s, x.start main = some s →
      FrameSafe lb off (userSide {s with mem := x.init}))
    (frames : ∀ (j : Nat) (u : RunStep), seq[j]? = some u → u.n = main → u.env = false →
      (∀ (m : Nat) (t : RunStep), m ≤ j → seq[m]? = some t → t.kind = .cycle →
        t.pre.regs._PC ≠ r) → FrameSafe lb off (userSide u.post))
include recAt init frames

/-- Full guard on an execution with no recorded return. -/
theorem missGuard
    (view : (threadStates seq main).map userSide = (x.states main).map userSide)
    (noneAt : sealPos P r x = none) :
    ∀ i s, prevState x main (x.states main) i = some s → ¬ Sealed lb off (userSide s) :=
  guardThrough seq.length init frames (fun _ _ _ => miss recAt noneAt)
    (by rw [List.take_length,view])

/-- The same frame checks cover a hit's prefix, including the launch
case when the first cycle is already at the return PC. -/
theorem hitGuard {j : Nat} {u : RunStep}
    (hj : seq[j]? = some u) (hk : u.kind = .cycle)
    (hit : sealPos P r x = some (cycleIdx seq j))
    (view : ys.map userSide = (threadStates (seq.take j) main).map userSide) :
    ∀ i s, i < ys.length → prevState x main ys i = some s → ¬ Sealed lb off (userSide s) := by
  intro i s _
  exact guardThrough j init frames ((atCycle recAt hj hk).mp hit).2 view i s

/-- A sealed view forces an actual marker, not merely an observation
somewhere past the end of the run. -/
theorem actualMarker
    (view : (threadStates seq main).map userSide = (x.states main).map userSide)
    {i : Nat} {s : State} (prev : prevState x main (x.states main) i = some s)
    (sealed : Sealed lb off (userSide s)) :
    ∃ n, sealPos P r x = some n ∧ n < cycleIdx seq seq.length := by
  apply (reached_iff recAt).mp
  apply Classical.byContradiction
  intro absent
  exact guardThrough seq.length init frames
    (fun j u _ hj hk pc => absent ⟨j,u,hj,hk,pc⟩)
    (by rw [List.take_length,view]) i s prev sealed

end CertiFFI.Programs.Signer.Function.Card.LessThanBit.SealCycle
end
