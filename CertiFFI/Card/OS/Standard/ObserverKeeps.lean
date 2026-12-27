/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.OS.Standard.ObserverControls
public import CertiFFI.Card.Interrupt.KeepControls
import IsaWitness.ModelIface.Arch.Export.CardArch
import IsaWitness.ModelIface.Step.Export.TwoRunMidSubclass
import IsaWitness.ModelIface.Step.Export.UserEndFrame
import IsaWitness.ModelIface.Step.Export.S3SyncEnd
import IsaWitness.Forms.Export.InstructionFacts.Common.Data0

/-! The maintained control atoms, the EL0 ID view, and `Bridge.EL0.EL0` survive an ordinary cycle.
Register frames only: the cycle writes none of the eleven registers under the atoms other than
EDSCR (whose PipeAdv update preserves HDE and TDA), writes none of the ID view registers or
feature table, and preserves `PSTATE.nRW`. -/
@[expose] public noncomputable section
namespace CertiFFI.Card.OS.Standard
open OSWitness.Machine IsaWitness.Std IsaWitness.ModelIface.Model
open IsaWitness.Std.UserView IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof
open IsaWitness.Std.Cycle (kernelMaintainedCfgAtoms)
open IsaWitness.Release.Export.TwoRunReachExec
open IsaWitness.Release.Export.TwoRunReplayReady
open IsaWitness.ModelIface.ModelFacts.Model.LocFrame.Alg.Facts (agree_trans agree_of_frames)
open CertiFFI.Card.Interrupt
open CertiFFI.Card.Rules.Release.Export
open Sail ArmFull ArmFull.Functions
open OSWitness.Chip (idViewOf)
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.step_StepFacts IsaWitness.Release.Export.SveV1Closed.modelFacts_ForArch
set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 2000000

/-- The registers under the maintained atoms, other than EDSCR. -/
def quietRegs : List Loc :=
  [.bBitVec_32 .EDESR, .bBitVec_32 ._EDECCR, .bBitVec_64 .OSECCR_EL1, .bBitVec_32 .EDECR,
   .bBitVec_64 .MDSCR_EL1, .bBitVec_64 .PMBLIMITR_EL1, .bBitVec_64 .PMSCR_EL1,
   .bBitVec_64 .PMSCR_EL2, .bBool .SPESampleInFlight, .bBitVec_64 .BRBCR_EL1,
   .bBitVec_64 .BRBCR_EL2]

variable {s a t : State} {c : IsaWitness.Std.Translate.Cfg} {r q : Regs}

private theorem w64 (h : Agree quietRegs r q) (x : Bank_BitVec_64)
    (m : Loc.bBitVec_64 x ∈ quietRegs) : q.bank_BitVec_64 x = r.bank_BitVec_64 x := by
  have e := congrArg (fun z : Regs => z.bank_BitVec_64 x) (h _ m)
  simpa [Loc.copy] using! e.symm

private theorem w32 (h : Agree quietRegs r q) (x : Bank_BitVec_32)
    (m : Loc.bBitVec_32 x ∈ quietRegs) : q.bank_BitVec_32 x = r.bank_BitVec_32 x := by
  have e := congrArg (fun z : Regs => z.bank_BitVec_32 x) (h _ m)
  simpa [Loc.copy] using! e.symm

private theorem wBool (h : Agree quietRegs r q) (x : Bank_Bool)
    (m : Loc.bBool x ∈ quietRegs) : q.bank_Bool x = r.bank_Bool x := by
  have e := congrArg (fun z : Regs => z.bank_Bool x) (h _ m)
  simpa [Loc.copy] using! e.symm

/-- The atoms move along agreement of their registers and of the two
EDSCR halt fields. -/
theorem Soft.after (h : Soft s) (f : Agree quietRegs s.regs t.regs)
    (hde : _get_EDSCR_Type_HDE (Register._EDSCR.get t.regs) =
      _get_EDSCR_Type_HDE (Register._EDSCR.get s.regs))
    (tda : _get_EDSCR_Type_TDA (Register._EDSCR.get t.regs) =
      _get_EDSCR_Type_TDA (Register._EDSCR.get s.regs)) : Soft t := by
  have hde' : (t.regs.bank_BitVec_32 ._EDSCR).extractLsb' 14 1 =
      (s.regs.bank_BitVec_32 ._EDSCR).extractLsb' 14 1 := hde
  have tda' : (t.regs.bank_BitVec_32 ._EDSCR).extractLsb' 21 1 =
      (s.regs.bank_BitVec_32 ._EDSCR).extractLsb' 21 1 := tda
  intro x hx
  have old := h x hx
  simp only [kernelMaintainedCfgAtoms, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp only [Atom.holds] at old ⊢
  · rw [hde']; exact old
  · rw [tda']; exact old
  · rw [w32 f _ (by decide)]; exact old
  · rw [w32 f _ (by decide)]; exact old
  · rw [w64 f _ (by decide)]; exact old
  · rw [w32 f _ (by decide)]; exact old
  · rw [w32 f _ (by decide)]; exact old
  · rw [w32 f _ (by decide)]; exact old
  · rw [w32 f _ (by decide)]; exact old
  · rw [w64 f _ (by decide)]; exact old
  · rw [w64 f _ (by decide)]; exact old
  · rw [w64 f _ (by decide)]; exact old
  · rw [w64 f _ (by decide)]; exact old
  · rw [w64 f _ (by decide)]; exact old
  · rw [wBool f _ (by decide)]; exact old
  · rw [w64 f _ (by decide)]; exact old
  · rw [w64 f _ (by decide)]; exact old

private theorem pipeHalt (w : BitVec 32) :
    _get_EDSCR_Type_HDE (_update_EDSCR_Type_PipeAdv w 1#1) = _get_EDSCR_Type_HDE w ∧
    _get_EDSCR_Type_TDA (_update_EDSCR_Type_PipeAdv w 1#1) = _get_EDSCR_Type_TDA w := by
  refine ⟨?_, ?_⟩ <;> ext i hi <;>
    have hi0 : i = 0 := by omega
  all_goals
    subst hi0
    simp (config := {decide := true}) [_update_EDSCR_Type_PipeAdv, _get_EDSCR_Type_HDE,
      _get_EDSCR_Type_TDA, Sail.BitVec.extractLsb, Sail.BitVec.updateSubrange,
      Sail.BitVec.updateSubrange', BitVec.getElem_or, BitVec.getElem_and, BitVec.getElem_shiftLeft]

/-- An ordinary cycle keeps the maintained control atoms. -/
theorem Soft.keeps (h : Soft s) (reach : ReachFrame (resetSeeV42 s) a c)
    (frame : ExecFrame a.regs) (it : Register.ShouldAdvanceIT.get a.regs = false) :
    KeepsControls Soft s a := by
  intro z u t k sub btt event done post last walk el
  have subWrites : ∀ w ∈ replayWrites, w ∈ integerWrites := by decide +kernel
  have kept : Keeps integerWrites a.regs z.regs :=
    fun l h => k l (fun w hw => h w (subWrites w hw))
  obtain ⟨ready,_⟩ := ofKeeps (t := z) reach.ready frame it kept btt
  obtain ⟨_,_,pipe⟩ := IsaWitness.ModelIface.Step.TwoRun.retireFields ready event done
  have ed := k (.bBitVec_32 ._EDSCR) (by decide +kernel)
  have ed' : Register._EDSCR.get z.regs = Register._EDSCR.get a.regs := by
    simpa [Loc.copy] using (congrArg Register._EDSCR.get (ed _ (.head _))).symm
  have edT := pipe.trans (ed'.trans reach.pipe)
  have see : ∀ l ∈ (.bBitVec_32 ._EDSCR :: quietRegs), ∀ w ∈ IsaWitness.Forms.Impl.BtiStep.seeFootprint,
      w.overlaps l = false := by decide +kernel
  have reset : ∀ l ∈ (.bBitVec_32 ._EDSCR :: quietRegs), Agree [l] s.regs (resetSeeV42 s).regs :=
    fun l hl => agree_of_frames (IsaWitness.Forms.Impl.BtiStep.see_frames (-1)) (see l hl) s.regs
  have first : Agree quietRegs (resetSeeV42 s).regs a.regs := reach.agree (by decide +kernel)
  have dec : ∀ l ∈ quietRegs, ∀ w ∈ replayWrites, w.overlaps l = false := by decide +kernel
  have fin : ∀ l ∈ quietRegs, ∀ w ∈ InstrFrame.endFp, w.overlaps l = false := by decide +kernel
  have fields : Agree quietRegs s.regs t.regs := by
    intro l hl
    have one : Agree [l] (resetSeeV42 s).regs a.regs := by simpa [Agree] using first l hl
    exact agree_trans (reset l (.tail _ hl))
      (agree_trans one (agree_trans (k l (dec l hl)) (last l (fin l hl)))) l (.head _)
  have raw : Register._EDSCR.get (resetSeeV42 s).regs = Register._EDSCR.get s.regs := by
    simpa [Loc.copy] using
      (congrArg Register._EDSCR.get (reset _ (.head _) _ (.head _))).symm
  have view (x : Regs) := IsaWitness.ModelIface.Arch.Export.CardArch.edscrHaltFields
    (Register._EDSCR.get x) (BitVec.slice (Register.MDCCSR_EL0.get x) 29 2)
  have p := pipeHalt (Exception.edscrB (resetSeeV42 s).regs)
  refine h.after fields ?_ ?_
  · rw [edT, p.1]; exact ((view _).1).trans (congrArg _ raw)
  · rw [edT, p.2]; exact ((view _).2.1).trans (congrArg _ raw)

/-- The registers under the EL0 ID view. -/
def idRegs : List Loc :=
  [.bBitVec_64 .CTR_EL0, .bBitVec_64 .DCZID_EL0, .bBitVec_64 .CNTFRQ_EL0, .field .FeatureImpl]

/-- An ordinary cycle keeps the EL0 ID view. -/
theorem idKeeps (reach : ReachFrame (resetSeeV42 s) a c) {z t : State}
    (k : Keeps replayWrites a.regs z.regs) (last : EndFrame z t) : idViewOf t = idViewOf s := by
  have see : ∀ l ∈ idRegs, ∀ w ∈ IsaWitness.Forms.Impl.BtiStep.seeFootprint,
      w.overlaps l = false := by decide +kernel
  have first : Agree idRegs (resetSeeV42 s).regs a.regs := reach.agree (by decide +kernel)
  have dec : ∀ l ∈ idRegs, ∀ w ∈ replayWrites, w.overlaps l = false := by decide +kernel
  have fin : ∀ l ∈ idRegs, ∀ w ∈ InstrFrame.endFp, w.overlaps l = false := by decide +kernel
  have fields : Agree idRegs s.regs t.regs := by
    intro l hl
    have zero : Agree [l] s.regs (resetSeeV42 s).regs :=
      agree_of_frames (IsaWitness.Forms.Impl.BtiStep.see_frames (-1)) (see l hl) s.regs
    have one : Agree [l] (resetSeeV42 s).regs a.regs := by simpa [Agree] using first l hl
    exact agree_trans zero
      (agree_trans one (agree_trans (k l (dec l hl)) (last l (fin l hl)))) l (.head _)
  have ctr := congrArg (fun x : Regs => x.bank_BitVec_64 .CTR_EL0)
    (fields (.bBitVec_64 .CTR_EL0) (by decide))
  have dcz := congrArg (fun x : Regs => x.bank_BitVec_64 .DCZID_EL0)
    (fields (.bBitVec_64 .DCZID_EL0) (by decide))
  have cnt := congrArg (fun x : Regs => x.bank_BitVec_64 .CNTFRQ_EL0)
    (fields (.bBitVec_64 .CNTFRQ_EL0) (by decide))
  have feat := congrArg (fun x : Regs => x.FeatureImpl)
    (fields (.field .FeatureImpl) (by decide))
  have ctr' : t.regs.bank_BitVec_64 .CTR_EL0 = s.regs.bank_BitVec_64 .CTR_EL0 := by
    simpa [Loc.copy] using! ctr.symm
  have dcz' : t.regs.bank_BitVec_64 .DCZID_EL0 = s.regs.bank_BitVec_64 .DCZID_EL0 := by
    simpa [Loc.copy] using! dcz.symm
  have cnt' : t.regs.bank_BitVec_64 .CNTFRQ_EL0 = s.regs.bank_BitVec_64 .CNTFRQ_EL0 := by
    simpa [Loc.copy] using! cnt.symm
  have feat' : t.regs.FeatureImpl = s.regs.FeatureImpl := by
    simpa [Loc.copy] using! feat.symm
  have fa : featureAt t.regs = featureAt s.regs := by
    funext x
    simp only [featureAt, feat']
  simp only [idViewOf, ctr', dcz', cnt', fa]

/-- An ordinary cycle keeps `PSTATE.nRW`. -/
theorem nrwKeeps (reach : ReachFrame (resetSeeV42 s) a c) {z t : State}
    (k : Keeps replayWrites a.regs z.regs) (last : EndFrame z t) :
    t.regs.PSTATE.nRW = s.regs.PSTATE.nRW := by
  have see : ∀ w ∈ IsaWitness.Forms.Impl.BtiStep.seeFootprint,
      w.overlaps (.pstate .nRW) = false := by decide +kernel
  have zero : Agree [.pstate .nRW] s.regs (resetSeeV42 s).regs :=
    agree_of_frames (IsaWitness.Forms.Impl.BtiStep.see_frames (-1)) see s.regs
  have first : Agree [.pstate .nRW] (resetSeeV42 s).regs a.regs := reach.agree (by decide +kernel)
  have dec : ∀ w ∈ replayWrites, w.overlaps (.pstate .nRW) = false := by decide +kernel
  have fin : ∀ w ∈ InstrFrame.endFp, w.overlaps (.pstate .nRW) = false := by decide +kernel
  have field := agree_trans zero (agree_trans first (agree_trans (k _ dec) (last _ fin))) _ (.head _)
  have nr := congrArg (fun x : Regs => x.PSTATE.nRW) field
  simpa [Loc.copy, PField.set, PField.get] using! nr.symm

/-- An ordinary cycle keeps the control atoms and the ID view. -/
theorem Controls.keeps {F₀ : ArmFull.Feature → Bool} (h : Controls F₀ s)
    (reach : ReachFrame (resetSeeV42 s) a c)
    (frame : ExecFrame a.regs) (it : Register.ShouldAdvanceIT.get a.regs = false) :
    KeepsControls (Controls F₀) s a :=
  fun z u t k sub btt event done post last walk el =>
    ⟨h.soft.keeps reach frame it z u t k sub btt event done post last walk el,
      (idKeeps reach k last).trans h.id⟩

/-- An ordinary cycle keeps `Bridge.EL0.EL0` together with `Controls F₀`. -/
theorem Controls.keepsEL0 {F₀ : ArmFull.Feature → Bool} (h : Controls F₀ s)
    (nrw : s.regs.PSTATE.nRW = 0#1) (reach : ReachFrame (resetSeeV42 s) a c)
    (frame : ExecFrame a.regs) (it : Register.ShouldAdvanceIT.get a.regs = false) :
    KeepsControls (fun t => IsaWitness.Std.MemModel.Bridge.EL0.EL0 t ∧ Controls F₀ t) s a := by
  intro z u t k sub btt event done post last walk el
  have ctrl := h.keeps reach frame it z u t k sub btt event done post last walk el
  exact ⟨ctrl.el0 el ((nrwKeeps reach k last).trans nrw), ctrl⟩

end CertiFFI.Card.OS.Standard
end
