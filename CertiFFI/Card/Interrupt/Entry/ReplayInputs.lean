/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Interrupt.CloseCycle
public import CertiFFI.Card.Interrupt.Entry.DecoderObs
public import CertiFFI.Card.Interrupt.Entry.SiteInputs

@[expose] public noncomputable section
namespace CertiFFI.Card.Interrupt.Entry
open CertiFFI.Card.Interrupt CertiFFI.Card.Interrupt.Replay
open OSWitness.Machine OSWitness.Linux
open IsaWitness.Std IsaWitness.Std.Translate IsaWitness.ModelIface.Model
open IsaWitness.Release.Export.FaultProjection
open CertiFFI.Card.Rules.Release.Export
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.step_StepFacts IsaWitness.Release.Export.SveV1Closed.modelFacts_ForArch
set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 2000000

def noCall {α : Type} (_ : State) (_ : Call α) : Prop := False

variable {P : VA → Prop} {k l : LinuxK} {p : RunStep} {s r a : State} {c d : Cfg}
  [IsaWitness.ModelIface.Step.S3SyncEnd.Facts]
  [IsaWitness.ModelIface.Arch.UserEntryFlags.Facts] [IsaWitness.ModelIface.Arch.UserEntryVlow.Facts]

theorem replayInputs (h : CyclePair P k p l s r a) (hr : CallFacts P r c)
    (ha : CallFacts P a d) (ref : CertiFFI.Card.Walk.Unfaulted r.regs)
    (act : CertiFFI.Card.Walk.Unfaulted a.regs) :
    SiteInputs P p r a (Related decoderObs replayWrites r.regs a.regs (PairMem P p.pre s))
      (CallFault P s p.pre a) decoderObs @noCall := by
  have pair : CallPair P k p l s r a c d :=
    ⟨⟨h.start,accessOfY h.ref,accessOfY h.act,h.ref.tables,h.act.tables,
      h.left.walks.cfg,h.right.walks.cfg,PairMem.start h.left h.right⟩,hr,ha⟩
  refine ⟨replayKit (fun _ m => m) decoderClosed
      (fun _ k => k.host (by decide +kernel) hr.host) (fun _ k => k.host (by decide +kernel) ha.host)
      (by intros; contradiction),decoderSub,
    ?_,congrArg (fun u => u.sp) h.left.regs.symm,ref,act,hr.controls.memory.lse2,
    pair.calls,?_⟩
  · apply Vector.ext
    intro i hi
    exact congrArg (fun u => u.gpr ⟨i,hi⟩) h.left.regs.symm
  · intro see op
    have calls : ReferenceCalls (fun x => x = ArmFull.Register.SEE.set see r.regs) r.mem P :=
      ReferenceCalls.of (fun _ g mem => ⟨c,hr.atCall see g mem⟩)
    exact calls.late op

end CertiFFI.Card.Interrupt.Entry
end
