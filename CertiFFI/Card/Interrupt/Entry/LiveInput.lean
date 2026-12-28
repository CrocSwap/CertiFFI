/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Interrupt.Entry.MakeInput
public import CertiFFI.Card.Interrupt.OriginStart
public import CertiFFI.Card.Interrupt.Entry.YBinding
public import CertiFFI.Card.Interrupt.CallBacking
public import CertiFFI.Card.Interrupt.KeepControls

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

open IsaWitness.Std.UserView (fetchWord?)
open IsaWitness.Std.Cycle IsaWitness.Std.SveV1 IsaWitness.Std.Release
open IsaWitness.Chip IsaWitness.Release.Export.TwoRunReachExec
open ArmFull ArmFull.Functions OSWitness.Standard
open CertiFFI.Card.Rules.Release.Export.KitMem (TagClosed)
open IsaWitness.Std.Cycle.Proof
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.modelFacts_Model_EndOfDecode

open IsaWitness.Release.Export.TwoRunCallProfile
variable {P : VA → Prop} {entry s a f : State} {c : Cfg} {acc : AccessDescriptor}
    {w : BitVec 32} {d : __InstrEnc × BitVec 32} {l : LinuxK}

theorem liveInput (pre : entryControls (MachineProfile entry) s)
    (y : EntryY.AccessOK (TagClosed P) l s) (save : SaveFeatures (resetSeeV42 s))
    (branch : IsaWitness.Release.Export.Walk.BranchOk s)
    (fetch : FetchHyp (resetSeeV42 s) c acc)
    (word : fetchWord? (resetSeeV42 s) s.regs._PC = some w)
    (reach : ReachExec (resetSeeV42 s) f a d w)
    (running : Halted () a = .ok false a)
    (low : s.regs._PC.getLsbD 55 = false) :
    FollowInput entry P (entryControls (MachineProfile entry)) l s a w := by
  have x := makeInput (entry := entry) ⟨pre.1,pre.2.replay⟩ y save branch fetch word reach running low
    pre.2.mmu
  refine ⟨x.frame,x.access,x.upper,x.regime,x.save,x.pass,x.fetch,x.reach,x.off,x.running,x.ctrl,
    x.guard,x.got,x.next,?_⟩
  intro z u t k sub btt event done post last walk el
  obtain ⟨e,rep⟩ := x.preserve z u t k sub btt event done post last walk el
  obtain ⟨early,back,mem⟩ := pre.2.early.keeps fetch reach z u t k sub btt event done post last walk el
  exact ⟨e,rep,early,back,mem⟩

end CertiFFI.Card.Interrupt.Entry
end
