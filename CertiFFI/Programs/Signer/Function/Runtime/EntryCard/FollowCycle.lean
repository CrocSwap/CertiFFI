/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Runtime.EntryCard.FollowDecode

@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Runtime.EntryCard
open CertiFFI.Card.Interrupt CertiFFI.Card.Interrupt.Replay
open OSWitness.Machine OSWitness.Linux
open IsaWitness.Std IsaWitness.Std.Translate IsaWitness.ModelIface.Model
open IsaWitness.Release.Export.FaultProjection
open CertiFFI.Card.Rules.Release.Export
attribute [local instance] SveV1Closed.step_StepFacts SveV1Closed.modelFacts_ForArch
set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 2000000

open IsaWitness.Std.UserView (fetchWord?)
open IsaWitness.Std.Cycle IsaWitness.Std.SveV1 IsaWitness.Std.Release
open IsaWitness.Chip IsaWitness.Release.Export.TwoRunReachExec
open ArmFull ArmFull.Functions OSWitness.Standard
open CertiFFI.Card.Rules.Release.Export.KitMem (TagClosed)
open IsaWitness.Std.Cycle.Proof
attribute [local instance] SveV1Closed.modelFacts_Model_EndOfDecode

variable {P : VA → Prop} {k l : LinuxK} {p : RunStep} {s r a : State} {c d : Cfg}
  [IsaWitness.ModelIface.Step.S3SyncEnd.Facts]
  [IsaWitness.ModelIface.Arch.UserEntryFlags.Facts] [IsaWitness.ModelIface.Arch.UserEntryVlow.Facts]


structure FollowInput (entry : State) (P : VA → Prop) (controls : State → Prop)
    (l : LinuxK) (s a : State) (w : BitVec 32) : Prop where
  frame : InputFrame s a
  access : EntryY.AccessOK (TagClosed P) l s
  upper : UpperBlocked s
  regime : ∀ v c, cfgAt s v = some c → c.regime = .Regime_EL20
  save : SaveProfile a
  fetch : ∃ c acc, FetchHyp (resetSeeV42 s) c acc ∧ CallFacts P a c
  reach : ∃ g da, ReachExec (resetSeeV42 s) g a da w
  off : Debug.Off (resetSeeV42 s)
  running : Halted () a = .ok false a
  ctrl : Template entry (resetSeeV42 s)
  guard : GuardTemplate entry s
  got : fetchWord? (resetSeeV42 s) s.regs._PC = some w
  next : Register.BTypeNext.get (resetSeeV42 s).regs = 0#2
  preserve : KeepsControls controls s a

variable {entry b t : State} {w : BitVec 32} {i : Fin 20}
    {inv : InventoryWitnesses} {form : DecodedForm inv}
    {controls : State → Prop} {tid : Nat}

def Completed (P : VA → Prop) (tid : Nat) (controls : State → Prop)
    (k : LinuxK) (p : RunStep) (l : LinuxK) (s t : State) : Prop :=
  (t.regs.PSTATE.EL = 0#2 ∧ WalkFrame s t ∧ Commit P k p l s t ∧
    EntryY.Config (TagClosed P) tid controls l t) ∨
  (t.regs.PSTATE.EL ≠ 0#2 ∧
    (WalkFrame p.pre p.post → Access P k p.post → Retry P k p l s t))

theorem followCycle (row : FullResidue entry P p w) (chip : CoreMatches (GB10.core i) entry.regs)
    (ev : RowEvidence P p w)
    (dec : CertiFFI.Card.Walk.Decoded p.pre p.post w r b form)
    (endOf : RefRun p w r b → EndFrame b p.post ∧ IsaWitness.Std.UserView.BttNotReset b.regs)
    (sample : RefRun p w r b → Register.SPESampleSubclass.get b.regs =
      Register.SPESampleSubclass.get r.regs)
    (left : FollowInput entry P controls k p.pre r w)
    (right : FollowInput entry P controls l s a w)
    (start : Start P k p l s) (mode : TagMode s p.pre) (cy : SailCycleV42 Rat s t) :
    Completed P tid controls k p l s t := by
  obtain ⟨c,ar,fr,hr⟩ := left.fetch
  obtain ⟨d,aa,fa,ha⟩ := right.fetch
  obtain ⟨f,dr,rr⟩ := left.reach
  obtain ⟨g,da,ra⟩ := right.reach
  obtain ⟨live,frame,it⟩ := IsaWitness.Release.Export.TwoRunReplayReady.start fa ra
  have h : CyclePair P k p l s r a :=
    ⟨start,left.access,right.access,left.frame,right.frame,left.upper,right.upper,mode,
      right.regime,right.save,live,frame,it⟩
  obtain ⟨run,wr,wa,decoded⟩ := followDecode row chip h hr ha left.save fr fa rr ra
    left.ctrl right.ctrl left.guard right.guard left.got right.got left.next right.next dec
  have sub := (reachFrame fr rr).subclass.trans left.ctrl.subclass
  have sub' := (reachFrame fa ra).subclass.trans right.ctrl.subclass
  exact h.close retireSub ev.ref.el ev.ref.elPost wr wa ev.plain run.done (endOf run).1
    (endOf run).2 right.off ra right.running cy decoded ((sample run).trans (sub.trans sub'.symm)) right.preserve

end CertiFFI.Programs.Signer.Runtime.EntryCard
end
