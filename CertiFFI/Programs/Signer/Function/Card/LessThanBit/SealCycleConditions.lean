/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Card.LessThanBit.SealCycleGuard
public import CertiFFI.Programs.Signer.Function.Card.LessThanBit.SealCycleRun
public import CertiFFI.Programs.Signer.Function.Card.LessThanBit.RunTrust

public import CertiFFI.Card.Bridge.Sail.AbstractRealRat

open OSWitness.Deploy.MemLink (sealPos)
public section
namespace CertiFFI.Programs.Signer.Function.Card.LessThanBit.SealCycle
open CertiFFI.Card.OS.MemLink
open OSWitness.Machine OSWitness.Contract OSWitness.Standard OSWitness.Deploy.MemLink
open IsaWitness.Std (State)
set_option autoImplicit false

variable {P : CycleProj} {main : Nat}
open OSWitness.Deploy OSWitness.Linux IsaWitness.Std.MemModel

/-- Under precisely the recorded whole-run inputs, the residual guard
is equivalent to checking the launch and the own posts of that history.
No seal fact is supplied by the projection. Both directions retain the
ordered user states and final output of the original execution. -/
theorem conditions_iff {vvar vdso : VA}
    {fa : List (List Nat) → Nat → (Fin 6 → BitVec 64) → SeccompAction}
    {D : DeploymentConstraints (linuxOS vvar vdso fa)} {tidOf : Nat → Nat}
    {C : ChipMemConfig} (I : CardImage) (lb : VA)
    (single : ExecSingleThread (linuxOS vvar vdso fa) D main)
    (c2 : C2At (linuxOS vvar vdso fa) D C P)
    (isa : HwISAC (linuxOS vvar vdso fa) Rat D P)
    (range : CovRange (linuxOS vvar vdso fa) D P)
    (link : TrustLink (linuxOS vvar vdso fa) Rat D tidOf P main) :
    RunConditions Rat D main I lb C P ↔
    ∀ y, D.Executes y → sealPos P (I.sealRet lb) y = none →
      ∃ k0 steps ks kf, OSWitness.Deploy.LaunchK (linuxOS vvar vdso fa) tidOf main y k0 ∧
        LaunchGround (linuxOS vvar vdso fa) D tidOf main y k0 ∧
        SeqRunKWith (linuxOS vvar vdso fa) Rat D tidOf (Recorded P y) main y k0 steps ks ∧
        (threadStates steps main).map userSide = (y.states main).map userSide ∧
        ks.getLast? = some kf ∧ (linuxOS vvar vdso fa).Output kf = y.output ∧
        (∀ s, y.start main = some s →
          FrameSafe lb I.sealOff (userSide {s with mem := y.init})) ∧
        (∀ (j : Nat) (u : RunStep), steps[j]? = some u → u.n = main → u.env = false →
          FrameSafe lb I.sealOff (userSide u.post)) := by
  constructor
  · intro h y hy noneAt
    obtain ⟨k0,steps,ks,kf,l,g,run,view,last,out⟩ := link y hy (single y hy)
    exact ⟨k0,steps,ks,kf,l,g,run,view,last,out,(guard_iff y view).mp (h.guard y hy noneAt)⟩
  · intro checked
    refine ⟨c2,isa,range,single,?_⟩
    intro y hy noneAt
    obtain ⟨_,_,_,_,_,_,_,view,_,_,frames⟩ := checked y hy noneAt
    exact (guard_iff y view).mpr frames

end CertiFFI.Programs.Signer.Function.Card.LessThanBit.SealCycle
end
