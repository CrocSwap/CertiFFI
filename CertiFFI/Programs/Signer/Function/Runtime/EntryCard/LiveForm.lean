/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Runtime.EntryCard.LiveInput
import CertiFFI.Card.Interrupt.FetchNoGIC
public import CertiFFI.Programs.Signer.Function.Runtime.EntryCard.ReferenceFetch
public import CertiFFI.Card.Interrupt.FetchAt
public import CertiFFI.Card.Interrupt.OriginStart
public import CertiFFI.Programs.Signer.Function.Runtime.EntryCard.YBinding
public import CertiFFI.Card.Interrupt.CallBacking
public import CertiFFI.Card.Interrupt.KeepControls
import CertiFFI.Card.Interrupt.UserEntry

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
attribute [local instance] CertiFFI.Card.Interrupt.userEntryFlags CertiFFI.Card.Interrupt.userEntryVlow

open IsaWitness.Release.Export.TwoRunMachineTop
variable {P : VA → Prop} {k : LinuxK} {p : RunStep} {w : BitVec 32}
  {entry : State} {i : Fin 20} {tid : Nat}
attribute [local instance] SveV1Closed.step_S3SyncEnd

theorem liveForm (ev : RowEvidence P p w) (row : FullResidue entry P p w)
    (chip : CoreMatches (GB10.core i) entry.regs) :
    CertiFFI.Card.Interrupt.Form P
      (EntryY.Config (TagClosed P) tid (entryControls (MachineProfile entry))) k p := by
  intro pre l s cfg clean start el
  unfold EntryY.Config at pre cfg
  rw [ite_eq_left ev.ref.el] at pre
  rw [ite_eq_left el] at cfg
  obtain ⟨c,acc,fr,got⟩ := ev.fetch
  have bt := (start.btype el ev.ref.el).trans ev.bt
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
  have irq := cfg.1.2.interrupt bt
  suffices go : DecodeExecFault Rat (resetSeeV42 s) t ∨ NormalInstrCommit Rat (resetSeeV42 s) t →
      Outcome P (EntryY.Config (TagClosed P) tid (entryControls (MachineProfile entry))) k p l s t by
    rcases machineTop_four_way (real := Rat) (t := t) irq.ready.off cy with a | b | d | e
    · obtain ⟨x,y,z⟩ := async_projection irq.save irq.ready irq.config irq.host irq.tge irq.irq a
      exact earlyRetry start el x y z
    · obtain ⟨_,_,hyp,host⟩ := ready
      obtain ⟨x,y,z⟩ := fetchFault_projection irq.save hyp aligned host b
      exact earlyRetry start el x y z
    · exact go (.inl d)
    · exact go (.inr e)
  intro stage
  obtain ⟨_,_,_,_,_,fa,ra,running,word⟩ := ev.ref.actualPrefix start el (accessOfY cfg.2)
    ev.clean (Tables.fetch cfg.2.tables) ready stage
  refine followOutcome row chip ev ?_ (liveInput cfg.1 cfg.2 irq.save fa word ra running
    (by rw [pc]; exact low)) start (tagOfProfiles cfg.1.2.replay pre.1.2.replay) cy
  intro r reaches run
  obtain ⟨_,_,reach⟩ := reaches
  exact liveInput pre.1 pre.2 (pre.1.2.interrupt ev.bt).save fr got reach run low

end CertiFFI.Programs.Signer.Runtime.EntryCard
end
