/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Card.LessThanBit.HistoryRun
public import CertiFFI.Programs.Signer.Function.Card.LessThanBit.SealCycleExtent
public import CertiFFI.Programs.Signer.Function.Card.LessThanBit.RunTrust

open OSWitness.Deploy.MemLink (sealPos)
public section
namespace CertiFFI.Programs.Signer.Function.Card.LessThanBit.SealCycle
open CertiFFI.Card.OS.MemLink
open OSWitness.Machine OSWitness.Contract OSWitness.Standard OSWitness.Deploy.MemLink
open OSWitness.Deploy IsaWitness.Std.MemModel
set_option autoImplicit false

variable {O : OSContract} {real : Type} [Sail.SailReal real] {D : DeploymentConstraints O}
  {tidOf : Nat → O.Tid} {main : Nat} {P : CycleProj} {C : ChipMemConfig}
  (single : ExecSingleThread O D main)
  (c2 : C2At O D C P) (isa : HwISAC O real D P) (range : CovRange O D P)
  (link : TrustLink O real D tidOf P main)
include single c2 isa range link

/-- Keep the whole view, its raw recording and both final observations
on one execution. A return in that recording is equivalent to a bounded
first hit. A hit outside the recording cannot witness a step here. -/
theorem execution (x : RealRun) (hx : D.Executes x) :
    ∃ k0 seq ks kf vs, LaunchK O tidOf main x k0 ∧ LaunchGround O D tidOf main x k0 ∧
      SeqRunKWith O real D tidOf (Recorded P x) main x k0 seq ks ∧
      (threadStates seq main).map userSide = (x.states main).map userSide ∧
      ks.getLast? = some kf ∧ O.Output kf = x.output ∧
      CertiFFI.Programs.Signer.Function.Card.LessThanBit.SeqViewV1Data
        O real D tidOf main x k0 (threadStates seq main) vs ∧
      (∀ i b, (threadStates seq main)[i]? = some b → ViewAt O main seq ks vs i b) ∧
      ∀ r, (∃ (i : Nat) (u : RunStep), seq[i]? = some u ∧ u.kind = .cycle ∧
        u.pre.regs._PC = r) ↔ ∃ m, sealPos P r x = some m ∧ m < cycleIdx seq seq.length := by
  obtain ⟨k0,seq,ks,kf,l,g,run,states,last,out⟩ := link x hx (single x hx)
  obtain ⟨vs,view,atView⟩ := History.wholeView l run
    (fun _ _ h => recordedSail c2 isa range hx h) states last out
  exact ⟨k0,seq,ks,kf,vs,l,g,run,states,last,out,view,atView,
    fun _ => reached_iff (fun _ _ h k => recorded run h k)⟩

/-- B10 at any return address. The view exists independently of the
miss guard. This does not supply B11's entry PC or launch image. -/
theorem preNone (r : VA) :
    ∀ x, D.Executes x → sealPos P r x = none →
      ∃ k0 ys vs, CertiFFI.Programs.Signer.Function.Card.LessThanBit.SeqViewV1Data
        O real D tidOf main x k0 ys vs := by
  intro x hx _
  obtain ⟨k0,seq,ks,kf,vs,_,_,_,_,_,_,view,_⟩ := execution single c2 isa range link x hx
  exact ⟨k0,threadStates seq main,vs,view⟩

end CertiFFI.Programs.Signer.Function.Card.LessThanBit.SealCycle
end
