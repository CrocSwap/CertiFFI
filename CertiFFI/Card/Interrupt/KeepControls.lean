/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Interrupt.CloseCycle
public import CertiFFI.Card.Interrupt.Hidden
public import CertiFFI.Card.Interrupt.ReadAlias
public import IsaWitness.Std.MemModel.Bridge.EL0.Export
import IsaWitness.ModelIface.Step.Export.TwoRunMidSubclass
import IsaWitness.ModelIface.Step.Export.UserEndFrame
import IsaWitness.ModelIface.Step.Export.S3SyncEnd
import IsaWitness.Forms.Export.InstructionFacts.Common.Data0

@[expose] public noncomputable section
namespace CertiFFI.Card.Interrupt
open OSWitness.Machine IsaWitness.Std IsaWitness.ModelIface.Model
open IsaWitness.Std.UserView IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof
open IsaWitness.Std.Translate (Cfg cfgAt)
open IsaWitness.Std.MemModel
open IsaWitness.Release.Export.TwoRunReachExec
open IsaWitness.Release.Export.TwoRunReplayReady
open IsaWitness.ModelIface.ModelFacts.Model.LocFrame.Alg.Facts (agree_trans agree_symm agree_of_frames)
open CertiFFI.Card.Rules.Release.Export
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.step_StepFacts IsaWitness.Release.Export.SveV1Closed.modelFacts_ForArch
set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 2000000

def ReplayProfile (entry s : State) : Prop :=
  Template entry (resetSeeV42 s) ∧ GuardTemplate entry s ∧ UpperBlocked s ∧
  (∀ v c, cfgAt s v = some c → c.regime = .Regime_EL20) ∧
  (∀ v c, v.getLsbD 55 = false → cfgAt s v = some c →
    c.tbi = ((cfgAt entry v).map Cfg.tbi).getD false) ∧
  Register.BTypeNext.get (resetSeeV42 s).regs = 0#2

private def stable : List Loc :=
  [.pstate .nRW, .bBitVec_64 .PMBLIMITR_EL1] ++
    templateFields.filter fun l => l != .bBitVec_8 .SPESampleSubclass && l != .bBitVec_64 .SPESampleEvents

variable {s a z t entry : State} {c : Cfg}

private theorem stableFields (reach : ReachFrame (resetSeeV42 s) a c)
    (k : Keeps replayWrites a.regs z.regs) (last : EndFrame z t) :
    Agree stable (resetSeeV42 s).regs t.regs := by
  have first : Agree stable (resetSeeV42 s).regs a.regs := reach.agree (by decide +kernel)
  have dec : ∀ l ∈ stable, ∀ w ∈ replayWrites, w.overlaps l = false := by decide +kernel
  have fin : ∀ l ∈ stable, ∀ w ∈ InstrFrame.endFp, w.overlaps l = false := by decide +kernel
  intro l hl
  have h : Agree [l] (resetSeeV42 s).regs a.regs := by simpa [Agree] using first l hl
  exact agree_trans h (agree_trans (k l (dec l hl)) (last l (fin l hl))) l (.head _)

private theorem el0After (e : Bridge.EL0.EL0 s) (el : t.regs.PSTATE.EL = 0#2)
    (h : Agree stable (resetSeeV42 s).regs t.regs) : Bridge.EL0.EL0 t := by
  have nr := congrArg (fun r : Regs => r.PSTATE.nRW) (h (.pstate .nRW) (by decide +kernel))
  have idle := congrArg Register.SPESampleInFlight.get (h (.bBool .SPESampleInFlight) (by decide +kernel))
  have buf := congrArg Register.PMBLIMITR_EL1.get (h (.bBitVec_64 .PMBLIMITR_EL1) (by decide +kernel))
  have n : s.regs.PSTATE.nRW = t.regs.PSTATE.nRW := by
    simpa [Loc.copy, PField.set, PField.get] using! nr
  have i : Register.SPESampleInFlight.get s.regs = Register.SPESampleInFlight.get t.regs := by
    simpa [Loc.copy] using! idle
  have b : Register.PMBLIMITR_EL1.get s.regs = Register.PMBLIMITR_EL1.get t.regs := by
    simpa [Loc.copy] using! buf
  refine ⟨el,n.symm.trans e.2.1,i.symm.trans e.2.2.1,?_⟩
  unfold Bridge.EL0.SpeOff Bridge.EL0.speKey
  rw [← b]
  exact e.2.2.2

private theorem templateAfter (old : Template entry (resetSeeV42 s))
    (h : Agree stable (resetSeeV42 s).regs t.regs)
    (sub : Register.SPESampleSubclass.get t.regs = Register.SPESampleSubclass.get (resetSeeV42 s).regs)
    (ev : Register.SPESampleEvents.get t.regs = Register.SPESampleEvents.get (resetSeeV42 s).regs)
    (ed : Register._EDSCR.get t.regs = debugPipe (resetSeeV42 s).regs) :
    Template entry (resetSeeV42 t) := by
  have md := congrArg Register.MDCCSR_EL0.get (h (.bBitVec_64 .MDCCSR_EL0) (by decide +kernel))
  have md' : Register.MDCCSR_EL0.get (resetSeeV42 t).regs =
      Register.MDCCSR_EL0.get (resetSeeV42 s).regs := by
    simpa [Loc.copy] using! md.symm
  refine ⟨?_,(IsaWitness.ModelIface.Step.TwoRun.pipeStable ed md').trans old.debug⟩
  have see : ∀ l ∈ templateFields, ∀ w ∈ IsaWitness.Forms.Impl.BtiStep.seeFootprint,
      w.overlaps l = false := by decide +kernel
  intro l hl
  have reset : Agree [l] t.regs (resetSeeV42 t).regs :=
    agree_of_frames (IsaWitness.Forms.Impl.BtiStep.see_frames (-1)) (see l hl) t.regs
  have origin : Agree [l] (resetSeeV42 s).regs entry.regs := by simpa [Agree] using old.fields l hl
  suffices he : Agree [l] (resetSeeV42 s).regs t.regs from
    agree_trans (agree_symm (agree_trans he reset)) origin l (.head _)
  by_cases a : l = .bBitVec_8 .SPESampleSubclass
  · subst l
    have self := IsaWitness.ModelIface.ModelFacts.Model.LocFrame.Restore.Facts.agree_refl
      (r := t.regs) (l := .bBitVec_8 .SPESampleSubclass)
    change t.regs.bank_BitVec_8 _ = (resetSeeV42 s).regs.bank_BitVec_8 _ at sub
    simpa only [Agree, List.mem_singleton, forall_eq, Loc.copy, ← sub] using self
  by_cases b : l = .bBitVec_64 .SPESampleEvents
  · subst l
    have self := IsaWitness.ModelIface.ModelFacts.Model.LocFrame.Restore.Facts.agree_refl
      (r := t.regs) (l := .bBitVec_64 .SPESampleEvents)
    change t.regs.bank_BitVec_64 _ = (resetSeeV42 s).regs.bank_BitVec_64 _ at ev
    simpa only [Agree, List.mem_singleton, forall_eq, Loc.copy, ← ev] using self
  have mem : l ∈ stable := List.mem_append_right _ (List.mem_filter.mpr ⟨hl,by simp [a,b]⟩)
  simpa [Agree] using h l mem

/-- Preserve the entry controls on the actual post-state. Subclass
preservation comes separately from the decoder, since the load/store
footprint permits that write. -/
theorem ReplayProfile.keeps (old : ReplayProfile entry s) (e : Bridge.EL0.EL0 s)
    (reach : ReachFrame (resetSeeV42 s) a c)
    (frame : ExecFrame a.regs) (it : Register.ShouldAdvanceIT.get a.regs = false) :
    KeepsControls (fun t => Bridge.EL0.EL0 t ∧ ReplayProfile entry t) s a := by
  intro z u t k sub btt event done post last walk el
  have subWrites : ∀ w ∈ replayWrites, w ∈ integerWrites := by decide +kernel
  have kept : Keeps integerWrites a.regs z.regs :=
    fun l h => k l (fun w hw => h w (subWrites w hw))
  obtain ⟨ready,_⟩ := ofKeeps (t := z) reach.ready frame it kept btt
  obtain ⟨sample,events,pipe⟩ :=
    IsaWitness.ModelIface.Step.TwoRun.retireFields ready event done
  have ev := k (.bBitVec_64 .SPESampleEvents) (by decide +kernel)
  have ed := k (.bBitVec_32 ._EDSCR) (by decide +kernel)
  have ev' : Register.SPESampleEvents.get z.regs = Register.SPESampleEvents.get a.regs := by
    simpa [Loc.copy] using (congrArg Register.SPESampleEvents.get (ev _ (.head _))).symm
  have ed' : Register._EDSCR.get z.regs = Register._EDSCR.get a.regs := by
    simpa [Loc.copy] using (congrArg Register._EDSCR.get (ed _ (.head _))).symm
  have h := stableFields reach k last
  obtain ⟨templ,guard,upper,host,tbi,_⟩ := old
  refine ⟨el0After e el h, templateAfter templ h (sample.trans (sub.trans reach.subclass))
    (events.trans (ev'.trans reach.events)) (pipe.trans (ed'.trans reach.pipe)),
    guard.walk walk, ?_, ?_, ?_, post.btypeNextZero⟩
  · exact fun v d cfg => upper v d ((walk.cfg v).symm.trans cfg)
  · exact fun v d cfg => host v d ((walk.cfg v).symm.trans cfg)
  · exact fun v d lo cfg => tbi v d lo ((walk.cfg v).symm.trans cfg)

end CertiFFI.Card.Interrupt
end
