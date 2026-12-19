/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Card.LessThanBit.SuffixViewAt
public import OSWitness.Contract.Resume

public section
namespace CertiFFI.Programs.Signer.Function.Card.LessThanBit.EntryTransfer
open Sail IsaWitness.Std OSWitness.Contract OSWitness.Machine OSWitness.Standard
open OSWitness.Linux OSWitness.Deploy
set_option autoImplicit false

/-- B2 at a successor position in the fixed suffix. Identify the actual
pre-action state and retain the raw segment and both view kernel records.
A blocked or re-parked endpoint cannot have EL0. Only the direct arm gives
a Sail cycle to t. The other arm gives the Linux invariant, including for a
wake. The first state of the suffix has no such predecessor requirement. -/
theorem prior_cases {vvar vdso : VA}
    {fa : List (List Nat) → Nat → (Fin 6 → BitVec 64) → SeccompAction}
    {real : Type} [SailReal real] {D : DeploymentConstraints (linuxOS vvar vdso fa)}
    {tidOf : Nat → Nat} {main j : Nat} {x : RealRun} {s0 t : State} {kS : LinuxK}
    {seq : List RunStep} {raw vs : List LinuxK}
    (view : SuffixViewAt (linuxOS vvar vdso fa) real D tidOf main x s0 kS seq raw vs)
    (pos : sufPrev main s0 seq (j + 1) = some t) (el : t.regs.PSTATE.EL = 0#2) :
    ∃ a ka kp p kt, sufPrev main s0 seq j = some a ∧
      vs[j]? = some ka ∧ vs[j + 1]? = some kt ∧
      SegEnds main s0 seq raw j ka a kp p ∧
      EnvChain (linuxOS vvar vdso fa) D (tidOf main) ka a kp p ∧
      ((SailCycleV42 real p t ∧ p.regs.PSTATE.EL = 0#2 ∧ kt = kp) ∨
        linuxResumeInv t kt (tidOf main)) := by
  change (threadStates seq main)[j]? = some t at pos
  have bound := (List.getElem?_eq_some_iff.mp pos).choose
  obtain ⟨_, _, len, _, _, step, _⟩ := view
  change vs.length = (threadStates seq main).length + 1 at len
  have ha : j < (s0 :: threadStates seq main).length := by simp; omega
  have hk : j < vs.length := by omega
  have hn : j + 1 < vs.length := by omega
  have prev := List.getElem?_eq_some_iff.mpr ⟨ha, rfl⟩
  have before := List.getElem?_eq_some_iff.mpr ⟨hk, rfl⟩
  have after := List.getElem?_eq_some_iff.mpr ⟨hn, rfl⟩
  obtain ⟨kp, p, chain, ends, arm⟩ := step j _ _ _ _ prev pos before after
  refine ⟨_, _, kp, p, _, ?_, before, after, ends, chain, ?_⟩
  · cases j <;> exact prev
  rcases arm with ⟨cycle, level, _, same⟩ | ⟨_, _, event⟩ | ⟨_, enter, _, eq⟩ |
      ⟨above, _, _, ⟨_, _, ret⟩ | ⟨eq, _⟩⟩
  · exact .inl ⟨cycle, level, same⟩
  · exact .inr (event_resume event)
  · subst t
    exact absurd el enter.2.2
  · exact .inr (returnAs_resume ret)
  · subst t
    exact absurd el above

end CertiFFI.Programs.Signer.Function.Card.LessThanBit.EntryTransfer
