/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Interrupt.RetireReplay
public import CertiFFI.Card.Interrupt.MirrorEffect
public import CertiFFI.Card.Interrupt.FinishFault
public import CertiFFI.Card.Interrupt.Finish
public import IsaWitness.ModelIface.Step.Export.C2

/-! Complete the followed cycle on the outcome of the real decoder. -/
@[expose] public noncomputable section
namespace CertiFFI.Card.Interrupt
open OSWitness.Machine OSWitness.Linux OSWitness.Standard
open CertiFFI.Card.Rules.Release.Export.KitMem (TagClosed)
open IsaWitness.Std IsaWitness.ModelIface.Model
open IsaWitness.Std.Translate (cfgAt)
open IsaWitness.Std.UserView IsaWitness.Std.ArchFacts
open IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof
open IsaWitness.Release.Export.FaultProjection
open IsaWitness.Release.Export.TwoRunReplayReady
open CertiFFI.Card.Rules.Release.Export
attribute [local instance] SveV1Closed.step_StepFacts SveV1Closed.modelFacts_ForArch
open Sail ArmFull ArmFull.Functions
set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 2000000

variable {P : VA → Prop} {p : RunStep} {k l : LinuxK} {s t b r a z : State}
  {obs : List Loc} {w : BitVec 32}

def EndFrame (s t : State) : Prop :=
  ∀ l : Loc, (∀ y ∈ InstrFrame.endFp, y.overlaps l = false) → Agree [l] s.regs t.regs

theorem endWalk (h : WalkFrame s {s with mem := b.mem})
    (first : InputFrame s a) (k : Keeps replayWrites a.regs b.regs)
    (post : EndOfInstructionPost b t) (last : EndFrame b t) : WalkFrame s t := by
  have mid : ∀ v, cfgAt b v = cfgAt a v := by
    intro v
    apply IsaWitness.Export.C2.cfgAtControlLocal
    have off : ∀ l ∈ translationControlLocs, ∀ w ∈ replayWrites, w.overlaps l = false := by
      decide +kernel
    exact fun l hl => k l (off l hl) l (.head _)
  have fin : ∀ v, cfgAt t v = cfgAt b v := by
    intro v
    apply IsaWitness.Export.C2.cfgAtControlLocal
    have off : ∀ l ∈ translationControlLocs, ∀ w ∈ InstrFrame.endFp, w.overlaps l = false := by
      decide +kernel
    exact fun l hl => last l (off l hl) l (.head _)
  exact (walkOfMem (t := b) h (fun v => (mid v).trans (first.walks.cfg v))).retarget
    fin post.memPreserved

/-- The remaining control obligation after a normal instruction end.
The data and descriptor observations have already been transported. -/
def KeepsControls (controls : State → Prop) (s a : State) : Prop :=
  ∀ z u t, Keeps replayWrites a.regs z.regs →
    Register.SPESampleSubclass.get z.regs = Register.SPESampleSubclass.get a.regs → BttNotReset z.regs →
    (PMUEvent PMU_EVENT_INST_RETIRED : SailM Unit) z = .ok () u → userEnd u = .ok () t →
    EndOfInstructionPost z t → EndFrame z t → WalkFrame s t → t.regs.PSTATE.EL = 0#2 → controls t

structure CyclePair (P : VA → Prop) (k : LinuxK) (p : RunStep) (l : LinuxK)
    (s r a : State) : Prop where
  start : Start P k p l s
  ref : EntryY.AccessOK (TagClosed P) k p.pre
  act : EntryY.AccessOK (TagClosed P) l s
  left : InputFrame p.pre r
  right : InputFrame s a
  upper : UpperBlocked p.pre
  block : UpperBlocked s
  mode : TagMode s p.pre
  host : ∀ v c, cfgAt s v = some c → c.regime = .Regime_EL20
  save : SaveProfile a
  live : CycleExecReady a
  frame : ExecFrame a.regs
  it : Register.ShouldAdvanceIT.get a.regs = false

theorem CyclePair.close [IsaWitness.ModelIface.ModelFacts.Model.EndOfDecode.Facts]
    {tid : Nat} {controls : State → Prop} {f : State} {drawn : __InstrEnc × BitVec 32}
    (h : CyclePair P k p l s r a) (sub : retireReads ⊆ obs)
    (refEl : p.pre.regs.PSTATE.EL = 0#2) (last : p.post.regs.PSTATE.EL = 0#2)
    (wordR : Register.__ThisInstr.get r.regs = w) (wordA : Register.__ThisInstr.get a.regs = w)
    (plain : w.extractLsb' 12 20 ≠ 0b11010110100111110000#20)
    (refEnd : EndOfInstructionPost b p.post) (refKeep : EndFrame b p.post)
    (refBtt : BttNotReset b.regs)
    (off : Debug.Off (resetSeeV42 s)) (reach : ReachExec (resetSeeV42 s) f a drawn w)
    (running : Halted () a = .ok false a)
    (top : machineTop Rat (resetSeeV42 s) = .ok () t)
    (decoded : Replay.Decoded Rat (Related obs replayWrites r.regs a.regs (PairMem P p.pre s))
      (CallFault P s p.pre a) w b a)
    (sample : Register.SPESampleSubclass.get b.regs = Register.SPESampleSubclass.get a.regs)
    (preserve : KeepsControls controls s a) :
    (t.regs.PSTATE.EL = 0#2 ∧ WalkFrame s t ∧ Commit P k p l s t ∧
      EntryY.Config (TagClosed P) tid controls l t) ∨
    (t.regs.PSTATE.EL ≠ 0#2 ∧
      (WalkFrame p.pre p.post → Access P k p.post → Retry P k p l s t)) := by
  refine Replay.finish (good := fun t => t.regs.PSTATE.EL = 0#2 ∧ WalkFrame s t ∧
      Commit P k p l s t ∧ EntryY.Config (TagClosed P) tid controls l t)
    (bad := fun t => t.regs.PSTATE.EL ≠ 0#2 ∧
      (WalkFrame p.pre p.post → Access P k p.post → Retry P k p l s t))
    off reach running top decoded ?_ ?_
  · intro x rel _
    have same := h.left.regs.symm.trans (h.start.regs.trans h.right.regs)
    obtain ⟨_,u,v,ev,done,el,regs,mem,mem',post,kept⟩ :=
      rel.1.retire sub same (h.left.el.trans refEl) last wordR wordA plain
        refEnd refKeep refBtt h.live h.frame h.it
    have left := endWalk rel.2.left h.left rel.1.left refEnd refKeep
    have right := endWalk rel.2.right h.right rel.1.right post kept
    have both : PairedBytes P p.pre s p.post.mem v.mem := by rw [mem,mem']; exact rel.2.bytes
    have sample' : Register.SPESampleSubclass.get x.regs = Register.SPESampleSubclass.get a.regs := by
      rcases rel.1.written (.bBitVec_8 .SPESampleSubclass) (by decide +kernel) with same | changed
      · have e := congrArg (fun r : Regs => r.bank_BitVec_8 .SPESampleSubclass)
          (same _ (.head _))
        exact e.symm
      · have e := congrArg (fun r : Regs => r.bank_BitVec_8 .SPESampleSubclass)
          (changed _ (.head _))
        exact Eq.trans (show Register.SPESampleSubclass.get x.regs =
          Register.SPESampleSubclass.get b.regs from e.symm) sample
    refine ⟨u,v,ev,done,el,right,both.commit h.act h.ref h.block h.upper h.mode right left h.start regs,?_⟩
    unfold EntryY.Config
    rw [ite_eq_left el]
    exact ⟨preserve x u v rel.1.right sample' (rel.1.notReset h.live.1.btt refBtt) ev done post kept right el,
      (both.right.mapping h.act h.block right).preserve h.act⟩
  · intro rm am e x rel mem stop _
    obtain ⟨err,v,done,away,regs,right,m⟩ := stop.finish mem h.right h.act.tables h.host h.save h.it refEnd
    exact ⟨err,v,done,away,fun left post =>
      (m.effect h.act h.block h.mode right left post).retry h.start regs⟩

end CertiFFI.Card.Interrupt
end
