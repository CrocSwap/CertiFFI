/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Rules.Release.TwoRun.RetFrameKeepDefs
public import CertiFFI.Card.Rules.Release.TwoRun.RetWordInv
public import IsaWitness.Release.Export.InstructionFacts.TwoRun.ReadyCfgFrame
public import CertiFFI.Card.Rules.Release.TwoRun.ViewKeep
public import CertiFFI.Card.Rules.Release.Export.S3RebuildCfg
public import IsaWitness.ModelIface.Arch.Export.QuietPoll

/-! # `Release.TwoRun.RetFrameKeep`: frames along a `RET` step (D2122 E-ret, E-frame for `RetFrame`)

`RetFrame s t` changes registers only on `retFp`, keeps memory and gives `StepReady t`. Along it:
* `retFrame_agree`: `s` and `t` agree on every location list disjoint from `retFp` (the card
  checks the disjointness by `decide`);
* `featureAt`, `ProfInv`, `ProfOffInv`, implementation parameters, census and `QuietPend` are
  kept (none reads a `retFp` location);
* `cfgAt` is kept (`rebuildLocs` avoids `retFp`), hence `ViewKeep s t` (code, read and leaf views);
* `PSTATE`, `BrbeOffR` and every register bank entry off `retFp` are kept;
* the `StepReady` facts of `t` (`Debug.Off`, `Debug.UserCtx`, `BttNotReset`, `EdesrZero`,
  `EmulatorTerminationOff`).
`retBase_stepInv`: the readiness base `RetBase` alone is a closure record; `RetStepInv.and` conjoins
a part kept along `RetFrame`; `RetStepInv.of_parts` builds the record from card-level parts.
Not a CT0 claim.
-/

@[expose] public section
open Sail ArmFull IsaWitness.Std IsaWitness.ModelIface.Model
open IsaWitness.Std.UserView (StepReady)
namespace CertiFFI.Card.Rules.Release.TwoRun.RetWord
open IsaWitness.Release.TwoRun.RetWord
open IsaWitness.Release.TwoRun
set_option autoImplicit false

private theorem restore_iff {P : Regs → Prop} {fp : Footprint}
    (hP : ∀ l ∈ fp, ∀ a r, P (l.copy a r) ↔ P r) (a r : Regs) :
    P (Footprint.restore fp a r) ↔ P r := by
  induction fp generalizing r with
  | nil => exact Iff.rfl
  | cons l fp ih =>
    show P (Footprint.restore fp a (l.copy a r)) ↔ P r
    rw [ih (fun l hl => hP l (List.mem_cons_of_mem _ hl))]
    exact hP l List.mem_cons_self a r

/-- A register predicate that reads no `retFp` location. -/
private def Indep (P : Regs → Prop) : Prop := ∀ l ∈ retFp, ∀ a r, P (l.copy a r) ↔ P r

private theorem regs_iff {P : Regs → Prop} (hP : Indep P) {s t : State} (h : RetFrame s t) :
    P t.regs ↔ P s.regs := by
  have e := restore_iff hP s.regs t.regs
  rw [h.2.2] at e
  exact e.symm

local macro "retfp_cases" : tactic => `(tactic| (
  simp only [Indep, retFp, CycleAmbient, List.cons_append, List.nil_append, List.forall_mem_cons,
    List.not_mem_nil, false_imp_iff, implies_true, and_true]
  and_intros))

variable {s t : State}

theorem retFrame_featureAt (h : RetFrame s t) (f : Feature) :
    featureAt t.regs f = featureAt s.regs f :=
  (regs_iff (P := fun r => featureAt r f = featureAt s.regs f)
    (by retfp_cases <;> exact fun _ _ => Iff.rfl) h).2 rfl

theorem retFrame_implParams (h : RetFrame s t) :
    ImplementationParametersWellFormed t.regs ↔ ImplementationParametersWellFormed s.regs :=
  regs_iff (by retfp_cases <;> exact fun _ _ => Iff.rfl) h

theorem retFrame_census (h : RetFrame s t) : CensusReady t.regs ↔ CensusReady s.regs :=
  regs_iff (by
    retfp_cases <;> exact fun _ _ =>
      ⟨fun h => ⟨h.1, h.2, h.3, h.4, h.5, h.6, ⟨h.7.1, h.7.2, h.7.3, h.7.4⟩⟩,
        fun h => ⟨h.1, h.2, h.3, h.4, h.5, h.6, ⟨h.7.1, h.7.2, h.7.3, h.7.4⟩⟩⟩) h

theorem retFrame_profInv (h : RetFrame s t) :
    IsaWitness.Forms.TwoRun.ProfInv t.regs ↔ IsaWitness.Forms.TwoRun.ProfInv s.regs :=
  regs_iff (by retfp_cases <;> exact fun _ _ => Iff.rfl) h

theorem retFrame_quietPend (h : RetFrame s t) :
    IsaWitness.ModelIface.Arch.Export.QuietPoll.QuietPend t.regs ↔
      IsaWitness.ModelIface.Arch.Export.QuietPoll.QuietPend s.regs :=
  regs_iff (by retfp_cases <;> exact fun _ _ => Iff.rfl) h

theorem retFrame_brbeOffR (h : RetFrame s t) :
    IsaWitness.ModelIface.Arch.BranchProfOff.BrbeOffR t.regs ↔
      IsaWitness.ModelIface.Arch.BranchProfOff.BrbeOffR s.regs :=
  regs_iff (by retfp_cases <;> exact fun _ _ => Iff.rfl) h

/-- `RET` leaves `PSTATE` alone. -/
theorem retFrame_pstate (h : RetFrame s t) : t.regs.PSTATE = s.regs.PSTATE := by
  have e := congrArg (fun b : Regs => b.PSTATE) h.2.2
  simp only [retFp, CycleAmbient, Footprint.restore, List.cons_append, List.nil_append,
    List.foldl_cons, List.foldl_nil, Loc.copy] at e
  exact e

theorem RetFrame.stepReady (h : RetFrame s t) : StepReady t := h.2.1
theorem RetFrame.mem (h : RetFrame s t) : t.mem = s.mem := h.1
theorem RetFrame.off (h : RetFrame s t) : Debug.Off t := h.2.1.off
theorem RetFrame.user (h : RetFrame s t) : Debug.UserCtx t := h.2.1.user
theorem RetFrame.btt (h : RetFrame s t) : IsaWitness.Std.UserView.BttNotReset t.regs := h.2.1.btt
theorem RetFrame.edesrZero (h : RetFrame s t) : EdesrZero t.regs := h.2.1.cycle.edesrZero
theorem RetFrame.emulatorOff (h : RetFrame s t) : EmulatorTerminationOff t.regs :=
  h.2.1.cycle.emulatorOff

/-- `s` and `t` agree on every location list that avoids `retFp`. -/
theorem retFrame_agree [IsaWitness.ModelIface.ModelFacts.Model.LocFrame.Restore.Facts]
    {L : List Loc} (hL : ∀ l ∈ L, ∀ w ∈ retFp, w.overlaps l = false) (h : RetFrame s t) :
    Agree L s.regs t.regs :=
  fun l hl => IsaWitness.ModelIface.ModelFacts.Model.LocFrame.Restore.Facts.agree_of_restore
    h.2.2 (hL l hl) l List.mem_cons_self

/-! ## Register banks off `retFp` -/

section Banks
variable [IsaWitness.ModelIface.ModelFacts.Model.LocFrame.Restore.Facts]

private theorem agree1 {l : Loc} (hl : ∀ w ∈ retFp, w.overlaps l = false) (h : RetFrame s t) :
    l.copy s.regs t.regs = t.regs :=
  retFrame_agree (L := [l]) (fun l' hl' => by
    rw [List.mem_singleton] at hl'; subst hl'; exact hl) h l List.mem_cons_self

theorem retFrame_bank64 (h : RetFrame s t) (k : Bank_BitVec_64)
    (hk : ∀ w ∈ retFp, w.overlaps (.bBitVec_64 k) = false) :
    t.regs.bank_BitVec_64 k = s.regs.bank_BitVec_64 k := by
  have e := congrArg (fun b : Regs => b.bank_BitVec_64 k) (agree1 hk h)
  simpa [Loc.copy, RegMap.set] using e.symm

theorem retFrame_bank32 (h : RetFrame s t) (k : Bank_BitVec_32)
    (hk : ∀ w ∈ retFp, w.overlaps (.bBitVec_32 k) = false) :
    t.regs.bank_BitVec_32 k = s.regs.bank_BitVec_32 k := by
  have e := congrArg (fun b : Regs => b.bank_BitVec_32 k) (agree1 hk h)
  simpa [Loc.copy, RegMap.set] using e.symm

theorem retFrame_bank128 (h : RetFrame s t) (k : Bank_BitVec_128)
    (hk : ∀ w ∈ retFp, w.overlaps (.bBitVec_128 k) = false) :
    t.regs.bank_BitVec_128 k = s.regs.bank_BitVec_128 k := by
  have e := congrArg (fun b : Regs => b.bank_BitVec_128 k) (agree1 hk h)
  simpa [Loc.copy, RegMap.set] using e.symm

theorem retFrame_bankVB32 (h : RetFrame s t) (k : Bank_Vector_Bool_32)
    (hk : ∀ w ∈ retFp, w.overlaps (.bVector_Bool_32 k) = false) :
    t.regs.bank_Vector_Bool_32 k = s.regs.bank_Vector_Bool_32 k := by
  have e := congrArg (fun b : Regs => b.bank_Vector_Bool_32 k) (agree1 hk h)
  simpa [Loc.copy, RegMap.set] using e.symm

theorem retFrame_bankIntId (h : RetFrame s t) (k : Bank_Option_InterruptID)
    (hk : ∀ w ∈ retFp, w.overlaps (.bOption_InterruptID k) = false) :
    t.regs.bank_Option_InterruptID k = s.regs.bank_Option_InterruptID k := by
  have e := congrArg (fun b : Regs => b.bank_Option_InterruptID k) (agree1 hk h)
  simpa [Loc.copy, RegMap.set] using e.symm

theorem retFrame_bankSignal (h : RetFrame s t) (k : Bank_Signal)
    (hk : ∀ w ∈ retFp, w.overlaps (.bSignal k) = false) :
    t.regs.bank_Signal k = s.regs.bank_Signal k := by
  have e := congrArg (fun b : Regs => b.bank_Signal k) (agree1 hk h)
  simpa [Loc.copy, RegMap.set] using e.symm

theorem retFrame_bankBool (h : RetFrame s t) (k : Bank_Bool)
    (hk : ∀ w ∈ retFp, w.overlaps (.bBool k) = false) :
    t.regs.bank_Bool k = s.regs.bank_Bool k := by
  have e := congrArg (fun b : Regs => b.bank_Bool k) (agree1 hk h)
  simpa [Loc.copy, RegMap.set] using e.symm

end Banks

private theorem rebuild_avoids : ∀ l ∈ CertiFFI.Card.Rules.Release.Export.S3RebuildCfg.rebuildLocs,
    ∀ w ∈ retFp, w.overlaps l = false := by
  have hb : (CertiFFI.Card.Rules.Release.Export.S3RebuildCfg.rebuildLocs.all fun l =>
      retFp.all fun w => !w.overlaps l) = true := by decide +kernel
  simpa [List.all_eq_true] using hb

theorem retFrame_cfgAt [IsaWitness.ModelIface.Step.StepFacts]
    [IsaWitness.ModelIface.ModelFacts.Model.LocFrame.Restore.Facts] (h : RetFrame s t)
    (va : BitVec 64) : Translate.cfgAt t va = Translate.cfgAt s va :=
  CertiFFI.Card.Rules.Release.Export.S3RebuildCfg.cfgAt_of_agree (retFrame_agree rebuild_avoids h) va

theorem retFrame_viewKeep [IsaWitness.ModelIface.Step.StepFacts]
    [IsaWitness.ModelIface.ModelFacts.Model.LocFrame.Restore.Facts] (h : RetFrame s t) :
    CertiFFI.Card.Rules.Release.TwoRun.ViewKeep.ViewKeep s t :=
  CertiFFI.Card.Rules.Release.TwoRun.ViewKeep.viewKeep_of_cfg_mem (retFrame_cfgAt h) h.1

private theorem spe_avoids : ∀ l ∈ IsaWitness.Std.UserView.SpeQuery.speReads,
    ∀ w ∈ retFp, w.overlaps l = false := by
  have hb : (IsaWitness.Std.UserView.SpeQuery.speReads.all fun l =>
      retFp.all fun w => !w.overlaps l) = true := by decide +kernel
  simpa [List.all_eq_true] using hb

theorem retFrame_profOffInv [IsaWitness.ModelIface.Step.StepFacts]
    [IsaWitness.ModelIface.ModelFacts.Model.LocFrame.Restore.Facts]
    (h : RetFrame s t) (hp : IsaWitness.Release.TwoRun.ProfOffInv s.regs) :
    IsaWitness.Release.TwoRun.ProfOffInv t.regs :=
  ⟨(retFrame_profInv h).2 hp.1,
    IsaWitness.ModelIface.Step.TwoRun.ProfileOff.profOffR_agree hp.2 (retFrame_agree spe_avoids h)⟩

/-! ## The readiness base -/

/-- E-frame: the base is a closure record. -/
theorem retBase_stepInv [IsaWitness.ModelIface.Step.StepFacts]
    [IsaWitness.ModelIface.ModelFacts.Model.LocFrame.Restore.Facts] :
    RetStepInv RetBase :=
  ⟨fun _ _ h hf => ⟨hf.2.1, retFrame_profOffInv hf h.2.1, (retFrame_implParams hf).2 h.2.2.1,
    (retFrame_census hf).2 h.2.2.2⟩, fun _ h => h.1, fun _ h => h.2.1, fun _ h => h.2.2.1,
    fun _ h => h.2.2.2⟩

/-- Conjoining a part kept along `RetFrame` keeps the record. -/
theorem RetStepInv.and {I J : State → Prop} (hI : RetStepInv I)
    (hJ : ∀ s t, J s → RetFrame s t → J t) : RetStepInv (fun s => I s ∧ J s) :=
  ⟨fun s t h hf => ⟨hI.keep s t h.1 hf, hJ s t h.2 hf⟩, fun s h => hI.ready s h.1,
    fun s h => hI.prof s h.1, fun s h => hI.impl s h.1, fun s h => hI.census s h.1⟩

/-- The record from card-level parts: `I` kept along `RetFrame`, and per state the readiness
facts (`StepReady`'s parts), `ProfInv`, `BrbeOffR`, implementation parameters and census. -/
theorem RetStepInv.of_parts [IsaWitness.ModelIface.Step.StepFacts] {I : State → Prop}
    (hkeep : ∀ s t, I s → RetFrame s t → I t)
    (off : ∀ s, I s → Debug.Off s) (user : ∀ s, I s → Debug.UserCtx s)
    (emu : ∀ s, I s → EmulatorTerminationOff s.regs) (edesr : ∀ s, I s → EdesrZero s.regs)
    (btt : ∀ s, I s → IsaWitness.Std.UserView.BttNotReset s.regs)
    (prof : ∀ s, I s → IsaWitness.Forms.TwoRun.ProfInv s.regs)
    (brbe : ∀ s, I s → IsaWitness.ModelIface.Arch.BranchProfOff.BrbeOffR s.regs)
    (impl : ∀ s, I s → ImplementationParametersWellFormed s.regs)
    (census : ∀ s, I s → CensusReady s.regs) : RetStepInv I :=
  ⟨hkeep, fun s h => ⟨off s h, user s h, ⟨emu s h, edesr s h⟩, btt s h⟩,
    fun s h => ⟨prof s h,
      IsaWitness.ModelIface.Step.TwoRun.ProfileOff.profOffR_of_off (off s h) (brbe s h)⟩,
    impl, census⟩

end CertiFFI.Card.Rules.Release.TwoRun.RetWord
