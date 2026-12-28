/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Interrupt.Entry.LiveInput
import CertiFFI.Card.Interrupt.FetchNoGIC
public import CertiFFI.Card.Interrupt.Entry.ReferenceFetch
public import CertiFFI.Card.Interrupt.FetchAt
public import CertiFFI.Card.Interrupt.OriginStart
public import CertiFFI.Card.Interrupt.Entry.YBinding
public import CertiFFI.Card.Interrupt.CallBacking
public import CertiFFI.Card.Interrupt.KeepControls
import IsaWitness.Release.Export.Interrupt.UserEntry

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
attribute [local instance] IsaWitness.Release.Export.Interrupt.userEntryFlags IsaWitness.Release.Export.Interrupt.userEntryVlow

open IsaWitness.Release.Export.TwoRunMachineTop
variable {P : VA → Prop} {k : LinuxK} {p : RunStep} {w : BitVec 32}
  {entry : State} {tid : Nat}
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.step_S3SyncEnd

/-- The step theorem for a reference with any BTYPE that its page accepts. -/
theorem liveOpenForm (ev : OpenEvidence P p w) (row : FullResidue entry P p w)
    (facts : CoreFacts entry.regs) :
    OpenForm P (EntryY.Config (TagClosed P) tid (entryControls (MachineProfile entry))) k p := by
  intro pre l s cfg clean start el
  unfold EntryY.Config at pre cfg
  rw [ite_eq_left ev.ref.el] at pre
  rw [ite_eq_left el] at cfg
  obtain ⟨c,acc,fr,got⟩ := ev.fetch
  have pc := start.pc el ev.ref.el
  have aligned : s.regs._PC.toNat % 4 = 0 := pc.symm ▸ ev.ref.aligned
  have code : ∀ j < 4, P (s.regs._PC + BitVec.ofNat 64 j) := by rw [pc]; exact ev.ref.covers
  have low : p.pre.regs._PC.getLsbD 55 = false := by
    simpa using ev.ref.byteLow (i := 0) (by decide)
  have ready : FetchReadyAt (resetSeeV42 s) := by
    rcases clean with rfl | h
    · refine ⟨c,acc,fr,pre.1.2.host (resetSeeV42 p.pre).regs._PC c ?_⟩
      cases fr.tr with
      | mapped h _ _ => exact h.cfg
      | fault _ _ h _ _ => exact h.cfg
    · exact cfg.1.2.fetch cfg.2 aligned code (cleanOfAtFetch h)
  refine ⟨(CertiFFI.Card.Interrupt.FetchNoGIC.FetchOffGIC.ofReady ready).ofReset,fun t cy => ?_⟩
  have irq := cfg.1.2.interrupt
  suffices go : DecodeExecFault Rat (resetSeeV42 s) t ∨ NormalInstrCommit Rat (resetSeeV42 s) t →
      OpenOutcome P (EntryY.Config (TagClosed P) tid (entryControls (MachineProfile entry))) k p l s t by
    rcases machineTop_four_way (real := Rat) (t := t) irq.ready.off cy with a | b | d | e
    · obtain ⟨x,y,z⟩ := async_projection_orClear irq.save irq.ready irq.config irq.host irq.tge irq.irq a
      exact earlyRetry el x y z
    · obtain ⟨_,_,hyp,host⟩ := ready
      obtain ⟨x,y,z⟩ := fetchFault_projection_orClear irq.save hyp aligned host b
      exact earlyRetry el x y z
    · exact go (.inl d)
    · exact go (.inr e)
  intro stage
  obtain ⟨_,_,_,_,_,fa,ra,running,word⟩ := ev.ref.actualPrefix start el (accessOfY cfg.2)
    ev.clean (Tables.fetch cfg.2.tables) ready stage
  have branch := start.branch el ev.ref.el pre.1.2.replay.2.1 cfg.1.2.replay.2.1 word ev.branch
  refine followOutcome row facts ev ?_ (liveInput cfg.1 cfg.2 irq.save branch fa word ra running
    (by rw [pc]; exact low)) start (tagOfProfiles cfg.1.2.replay pre.1.2.replay) cy
  intro r reaches run
  obtain ⟨_,_,reach⟩ := reaches
  exact liveInput pre.1 pre.2 pre.1.2.interrupt.save ev.branch fr got reach run low

theorem liveForm (ev : RowEvidence P p w) (row : FullResidue entry P p w)
    (facts : CoreFacts entry.regs) :
    CertiFFI.Card.Interrupt.Form P
      (EntryY.Config (TagClosed P) tid (entryControls (MachineProfile entry))) k p :=
  (liveOpenForm ev.toOpenEvidence row facts).form ev.ref.el ev.bt

/-- A system visit supplies only the exact instruction encoding. Derive its
decoder success at every reached input from the launch controls. -/
theorem liveOpenSystemForm {code : CertiFFI.Card.Walk.Text}
    (facts : CoreFacts entry.regs)
    (ref : Reference P p w) (clean : CleanSpan p p.pre.regs._PC 4)
    (cur : CertiFFI.Card.Walk.Cursor code p.pre p.pre.regs._PC w)
    (plain : w.extractLsb' 12 20 ≠ 0xD69F0#20)
    (word : ∃ op : CertiFFI.Card.Walk.SysOp, w = op.word) :
    OpenForm P
      (EntryY.Config (TagClosed P) tid (entryControls (MachineProfile entry))) k p := by
  intro pre
  apply liveOpenForm _ (.inr word) facts pre
  unfold EntryY.Config at pre
  rw [ite_eq_left ref.el] at pre
  refine ⟨ref,clean,cur.bt,cur.ready.next,plain,
    IsaWitness.Release.Export.FormInventory.fullInventory,fun _ _ h => h,cur.ready.start,
    CertiFFI.Card.Walk.Ready.endedOfSuccess cur.ready ?_ ref.cycle ref.elPost⟩
  obtain ⟨op,rfl⟩ := word
  obtain ⟨_,_,_,start⟩ := cur.ready.start
  have fetch := IsaWitness.Release.Export.SvebM1b.reachFetchHyp start.H
  intro f a drawn reach
  have pass : CertiFFI.Card.Walk.Unfaulted a.regs := by
    exact passOfReach cur.bt (reachFrame fetch reach)
  obtain ⟨b,ok,_⟩ := op.decode (systemInput facts pre.1.2.replay.1 fetch reach pass)
  exact ⟨b,ok⟩

theorem liveSystemForm {code : CertiFFI.Card.Walk.Text}
    (facts : CoreFacts entry.regs)
    (ref : Reference P p w) (clean : CleanSpan p p.pre.regs._PC 4)
    (cur : CertiFFI.Card.Walk.Cursor code p.pre p.pre.regs._PC w)
    (zero : p.pre.regs.PSTATE.BTYPE = 0#2)
    (plain : w.extractLsb' 12 20 ≠ 0xD69F0#20)
    (word : ∃ op : CertiFFI.Card.Walk.SysOp, w = op.word) :
    CertiFFI.Card.Interrupt.Form P
      (EntryY.Config (TagClosed P) tid (entryControls (MachineProfile entry))) k p :=
  (liveOpenSystemForm facts ref clean cur plain word).form ref.el zero

end CertiFFI.Card.Interrupt.Entry
end
