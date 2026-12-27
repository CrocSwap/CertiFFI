/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Bridge.ModelIface.Step.Export.DebugOffAgree
public import CertiFFI.Card.Rules.Release.Export.TwoRunRegAgree
public import CertiFFI.Card.Rules.Release.Export.CycleKeepsUser
public import CertiFFI.Card.Bridge.Release.TwoRun.CycleBaseline
public import CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.RetOffLtb
public import CertiFFI.Card.Rules.Release.TwoRun.ViewKeep

/-!
# `Release.TwoRun.CycleRegFrame`: the cycle's register-only writes (D2122 T6 frames)

* `debugOff_of_agree` (`ModelIface.Step.Export.DebugOffAgree`): `Debug.Off` by register
  agreement on `debugOffLocs` and `EDSCR`'s `HDE`/`TDA`/`STATUS` fields.
* `FpKeep fp s t`: registers outside `fp` copied, `EDSCR`'s `HDE`/`TDA`/`STATUS` kept, memory,
  tags, events equal; the label facts it keeps (`Debug.Off`, `UserCtx`, `BrbeOffR`,
  `CensusReady`, implementation parameters, `QuietPend`, `ProfInv`, `cfgAt`/`ViewKeep`, `PC`,
  `SEE`, `X[i]`, ...), each under a `decide`-checked disjointness of `fp` from what it reads.
* `BookKeep = FpKeep bookFp`, at the prefix's `PipeAdv`, the fetch address, the fetch's
  register writes, and `midState`; `fpKeep_endCore` at the cycle end (`endFp`).

Memory (reviewer-2, D2169): every step here is register-only. The fetch's translation walk may
update memory (the AF flag; `SvcCycleAF`), so `bookKeep_fetchInstr` frames the fetch's REGISTER
writes alone: a cycle decomposition must take the walk's memory update through the D2169
relation (`applyUpdate` of a fetch-walk alternative, `SvcCycleAF`'s keeps) or restrict itself to
the `noUpd` fetch and say so at its witness. Not a CT0 claim.
-/

open IsaWitness.Release.Export.CycleKeepsUser (keepLocs)
public section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Debug IsaWitness.Std.UserView
open IsaWitness.Std.Kit.Core.ObservationFrame
open IsaWitness.Std.Kit.Closure.RL
namespace CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CycleRegFrame
open IsaWitness.Release.TwoRun
open CertiFFI.Card.Rules.Release.TwoRun
open CertiFFI.Card.Rules.Std.Cycle
open IsaWitness.ModelIface.Step.DebugOffAgree
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxRecDepth 30000
set_option maxHeartbeats 2000000

variable [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
  [hSF : IsaWitness.ModelIface.Step.StepFacts]
  [hCfg : IsaWitness.ModelIface.Arch.ArchFacts.Debug.Internal.Config.Facts]


/-! ## The cycle's bookkeeping register writes -/

open IsaWitness.ModelIface.Step.TwoRun (fetchAddrFp fetchAddrSet fetchAddr_frames midRestFp
  midRest midRest_frames condFp condSet cond_frames midState pipe_frames fetchInstrRegs)
open IsaWitness.ModelIface.Arch.S3Fetch (pipeReg setReg)

/-- The fetch's register writes. -/
@[expose] def fetchInstrFp : List Loc :=
  [.bBool .InGuardedPage, .bBool .__InstructionStep, .field .BTypeCompatible]

/-- Every register the cycle's bookkeeping writes before the decode touch: the prefix's
`EDSCR.PipeAdv`, the fetch address's `ShouldAdvance*`, the fetch's `BTypeCompatible`,
`__InstructionStep`, `InGuardedPage`, and `userMid`'s `__ThisInstr*`, `__BranchTaken`,
`__ExclusiveMonitorSet`, `__currentCond`. -/
@[expose] def bookFp : List Loc :=
  [.bBitVec_32 ._EDSCR] ++ fetchAddrFp ++ fetchInstrFp ++ midRestFp ++ condFp

/-- No location of `fp` overlaps one of `ls`. -/
@[expose, reducible] def Disj (fp ls : List Loc) : Prop := ∀ l ∈ ls, ∀ w ∈ fp, w.overlaps l = false

theorem Disj.sub {fp ls ls' : List Loc} (hd : Disj fp ls) (hs : ∀ l ∈ ls', l ∈ ls) :
    Disj fp ls' := fun l hl => hd l (hs l hl)

/-- `t` is `s` after register writes within `fp`: the registers outside `fp` are `s`'s,
`EDSCR`'s `HDE`, `TDA`, `STATUS` fields are kept, and memory, tags and events are unchanged. -/
structure FpKeep (fp : List Loc) (s t : State) : Prop where
  out : ∀ l, (∀ w ∈ fp, w.overlaps l = false) → l.copy s.regs t.regs = t.regs
  hde : _get_EDSCR_Type_HDE (Exception.edscrB t.regs) =
    _get_EDSCR_Type_HDE (Exception.edscrB s.regs)
  tda : _get_EDSCR_Type_TDA (Exception.edscrB t.regs) =
    _get_EDSCR_Type_TDA (Exception.edscrB s.regs)
  status : _get_EDSCR_Type_STATUS (Exception.edscrB t.regs) =
    _get_EDSCR_Type_STATUS (Exception.edscrB s.regs)
  mem : t.mem = s.mem
  tags : t.tags = s.tags
  events : t.events = s.events

/-- The bookkeeping writes before the decode touch. -/
abbrev BookKeep : State → State → Prop := FpKeep bookFp

open IsaWitness.Std.ArchFacts (translationControlLocs)
open IsaWitness.Release.Export.CycleKeepsUser (keepLocs)

section facts
variable {fp : List Loc} {s t : State} (h : FpKeep fp s t)
include h

theorem FpKeep.agree {ls : List Loc} (hd : Disj fp ls) : Agree ls s.regs t.regs :=
  fun l hl => h.out l (hd l hl)

private theorem cp {l : Loc} (hd : Disj fp [l]) : l.copy s.regs t.regs = t.regs :=
  h.out l (hd l (List.mem_singleton_self l))

theorem FpKeep.debugOff (hd : Disj fp debugOffLocs :=
      by set_option maxRecDepth 30000 in decide) (hoff : Debug.Off s) :
    Debug.Off t :=
  debugOff_of_agree hoff h.mem h.tags h.events (h.agree hd) h.hde h.tda h.status

theorem FpKeep.featureImpl (hd : Disj fp [.field .FeatureImpl] :=
      by set_option maxRecDepth 30000 in decide) :
    t.regs.FeatureImpl = s.regs.FeatureImpl := by
  have e := congrArg (fun q : Regs => q.FeatureImpl) (cp h hd)
  simpa [Loc.copy] using e.symm

theorem FpKeep.featureAt (hd : Disj fp [.field .FeatureImpl] :=
      by set_option maxRecDepth 30000 in decide) (f : Feature) :
    featureAt t.regs f = featureAt s.regs f :=
  IsaWitness.Std.featureAt_congr (h.featureImpl hd) f

theorem FpKeep.pc (hd : Disj fp [.field ._PC] :=
      by set_option maxRecDepth 30000 in decide) : t.regs._PC = s.regs._PC := by
  have e := congrArg (fun q : Regs => q._PC) (cp h hd)
  simpa [Loc.copy] using e.symm

theorem FpKeep.see (hd : Disj fp [.bInt .SEE] :=
      by set_option maxRecDepth 30000 in decide) :
    Register.SEE.get t.regs = Register.SEE.get s.regs := by
  have e := congrArg (fun q : Regs => q.bank_Int .SEE) (cp h hd)
  simpa [Loc.copy] using e.symm

theorem FpKeep.gpr (hd : ∀ i : Fin 31, Disj fp [.gpr i] :=
      by set_option maxRecDepth 30000 in decide) (i : Fin 31) :
    t.regs.gpr[i] = s.regs.gpr[i] := by
  have e := congrArg (fun q : Regs => q.gpr[i]) (cp h (hd i))
  simpa [Loc.copy] using e.symm

theorem FpKeep.pstate (f : PField) (hf : Disj fp [.pstate f]) :
    f.get t.regs.PSTATE = f.get s.regs.PSTATE := by
  have hread := congrArg (fun q : Regs => f.get q.PSTATE) (cp h hf)
  cases f <;> exact hread.symm

theorem FpKeep.bttNotReset (hd : Disj fp [.field .Branchtypetaken] :=
      by set_option maxRecDepth 30000 in decide) :
    UserView.BttNotReset t.regs ↔ UserView.BttNotReset s.regs := by
  have e := congrArg (fun q : Regs => q.Branchtypetaken) (cp h hd)
  simp only [Loc.copy] at e
  simp only [UserView.BttNotReset, ← e]

theorem FpKeep.edesrZero (hd : Disj fp [.bBitVec_32 .EDESR] :=
      by set_option maxRecDepth 30000 in decide) :
    EdesrZero t.regs ↔ EdesrZero s.regs := by
  have e := CertiFFI.Card.Rules.Release.Export.TwoRunRegAgree.agree_bank32 (h.agree hd) (reg := .EDESR)
    (by simp)
  simp only [EdesrZero, Register.EDESR, Regs.ref_BitVec_32]
  rw [e]

theorem FpKeep.emulatorOff (hd : Disj fp [.field .__emulator_termination_opcode] :=
      by set_option maxRecDepth 30000 in decide) :
    EmulatorTerminationOff t.regs ↔ EmulatorTerminationOff s.regs := by
  have e := congrArg (fun q : Regs => q.__emulator_termination_opcode) (cp h hd)
  simp only [Loc.copy] at e
  simp only [EmulatorTerminationOff, ← e]

theorem FpKeep.cfgAt (hd : Disj fp translationControlLocs :=
      by set_option maxRecDepth 30000 in decide) (va : BitVec 64) :
    Translate.cfgAt t va = Translate.cfgAt s va :=
  IsaWitness.Export.C2.cfgAtControlLocal s t va (h.agree hd)

theorem FpKeep.viewKeep (hd : Disj fp translationControlLocs :=
      by set_option maxRecDepth 30000 in decide) :
    ViewKeep.ViewKeep s t :=
  ViewKeep.viewKeep_of_cfg_mem (h.cfgAt hd) h.mem

theorem FpKeep.brbeOffR (hd : Disj fp IsaWitness.Release.TwoRun.brbeLocs :=
      by set_option maxRecDepth 30000 in decide) :
    IsaWitness.ModelIface.Arch.BranchProfOff.BrbeOffR s.regs →
      IsaWitness.ModelIface.Arch.BranchProfOff.BrbeOffR t.regs := fun hb =>
  IsaWitness.Release.TwoRun.brbeOffR_agreeB hb (h.agree hd)

theorem FpKeep.census (hd : Disj fp keepLocs :=
      by set_option maxRecDepth 30000 in decide) :
    CensusReady s.regs → CensusReady t.regs := fun hc =>
  IsaWitness.Release.Export.CycleKeepsUser.census_of_agree (h.agree hd) hc

private theorem bank64 {reg : Bank_BitVec_64} (hd : Disj fp [.bBitVec_64 reg]) :
    t.regs.bank_BitVec_64 reg = s.regs.bank_BitVec_64 reg :=
  (CertiFFI.Card.Rules.Release.Export.TwoRunRegAgree.agree_bank64 (h.agree hd) (by simp)).symm

private theorem bankInt {reg : Bank_Int} (hd : Disj fp [.bInt reg]) :
    t.regs.bank_Int reg = s.regs.bank_Int reg := by
  have e := congrArg (fun q : Regs => q.bank_Int reg) (cp h hd)
  simpa [Loc.copy] using e.symm

/-- The locations `Debug.UserCtx` reads. -/
@[expose] def userCtxLocs : List Loc :=
  [.field .FeatureImpl, .pstate .EL, .pstate .nRW, .bBitVec_64 .SCR_EL3, .bInt .NUM_PMU_COUNTERS]

theorem FpKeep.userCtx (hd : Disj fp userCtxLocs :=
      by set_option maxRecDepth 30000 in decide) (hu : Debug.UserCtx s) :
    Debug.UserCtx t := by
  have hF := h.featureAt (hd.sub (by simp [userCtxLocs]))
  have hEL : t.regs.PSTATE.EL = s.regs.PSTATE.EL := h.pstate .EL (hd.sub (by simp [userCtxLocs]))
  have hRW : t.regs.PSTATE.nRW = s.regs.PSTATE.nRW :=
    h.pstate .nRW (hd.sub (by simp [userCtxLocs]))
  have hSCR : Register.SCR_EL3.get t.regs = Register.SCR_EL3.get s.regs :=
    bank64 h (hd.sub (by simp [userCtxLocs]))
  have hN : Register.NUM_PMU_COUNTERS.get t.regs = Register.NUM_PMU_COUNTERS.get s.regs :=
    bankInt h (hd.sub (by simp [userCtxLocs]))
  obtain ⟨a, b, c, d, e, f⟩ := hu
  refine ⟨hEL ▸ a, hRW ▸ b, ?_, ?_, (hF _).trans e, ?_⟩
  · simp only [hF]; exact c
  · simp only [SecurityEncodingValid, effectiveSCR_EL3_NS, rmeEL3, hF, hSCR]; exact d
  · simp only [PmuCountersWellFormed, hN]; exact f

/-- The locations `QuietPend` reads. -/
@[expose] def quietPendLocs : List Loc :=
  [.bBitVec_64 .HCR_EL2, .bOption_InterruptID .__GIC_Pending]

theorem FpKeep.quietPend (hd : Disj fp quietPendLocs :=
      by set_option maxRecDepth 30000 in decide) :
    IsaWitness.ModelIface.Arch.Export.QuietPoll.QuietPend t.regs ↔
      IsaWitness.ModelIface.Arch.Export.QuietPoll.QuietPend s.regs := by
  have hH : Register.HCR_EL2.get t.regs = Register.HCR_EL2.get s.regs :=
    bank64 h (hd.sub (by simp [quietPendLocs]))
  have hG : Register.__GIC_Pending.get t.regs = Register.__GIC_Pending.get s.regs := by
    have e := congrArg (fun q : Regs => q.bank_Option_InterruptID .__GIC_Pending)
      (cp h (l := .bOption_InterruptID .__GIC_Pending) (hd.sub (by simp [quietPendLocs])))
    simpa [Loc.copy] using e.symm
  simp only [IsaWitness.ModelIface.Arch.Export.QuietPoll.QuietPend, hH, hG]

theorem FpKeep.profInv (hd : Disj fp [.pstate .BTYPE, .field .FeatureImpl] :=
      by set_option maxRecDepth 30000 in decide) :
    IsaWitness.Forms.TwoRun.ProfInv t.regs ↔ IsaWitness.Forms.TwoRun.ProfInv s.regs := by
  have hB : t.regs.PSTATE.BTYPE = s.regs.PSTATE.BTYPE := h.pstate .BTYPE (hd.sub (by simp))
  simp only [IsaWitness.Forms.TwoRun.ProfInv, hB, h.featureAt (hd.sub (by simp))]

/-- The locations `ImplementationParametersWellFormed` reads. -/
@[expose] def implLocs : List Loc :=
  [.field .FeatureImpl, .bInt .__max_implemented_sveveclen, .bInt .__max_implemented_smeveclen]

theorem FpKeep.implParams (hd : Disj fp implLocs :=
      by set_option maxRecDepth 30000 in decide) :
    ImplementationParametersWellFormed t.regs ↔ ImplementationParametersWellFormed s.regs := by
  have h1 : Register.__max_implemented_sveveclen.get t.regs =
      Register.__max_implemented_sveveclen.get s.regs := bankInt h (hd.sub (by simp [implLocs]))
  have h2 : Register.__max_implemented_smeveclen.get t.regs =
      Register.__max_implemented_smeveclen.get s.regs := bankInt h (hd.sub (by simp [implLocs]))
  simp only [ImplementationParametersWellFormed, maximumNonStreamingVectorLength, h1, h2,
    h.featureAt (hd.sub (by simp [implLocs]))]

end facts

/-! ## The four bookkeeping writes -/

private theorem out_of_frames {fp : List Loc} {g : Regs → Regs} (fr : Footprint.Frames fp g)
    (hsub : ∀ l, (∀ w ∈ bookFp, w.overlaps l = false) → ∀ w ∈ fp, w.overlaps l = false)
    (r : Regs) (l : Loc) (hl : ∀ w ∈ bookFp, w.overlaps l = false) : l.copy r (g r) = g r := by
  have hA : IsaWitness.ModelIface.ModelFacts.Model.LocFrame.Alg.Facts := inferInstance
  exact hA.agree_of_frames fr (fun w hw => hsub l hl w hw) r l (List.mem_singleton_self l)

private theorem sub_of {fp : List Loc} (hfp : ∀ w ∈ fp, w ∈ bookFp) :
    ∀ l, (∀ w ∈ bookFp, w.overlaps l = false) → ∀ w ∈ fp, w.overlaps l = false :=
  fun l hl w hw => hl w (hfp w hw)

theorem bookKeep_pipeReg (s : State) : BookKeep s (setReg pipeReg () s) where
  out := out_of_frames pipe_frames (sub_of (by decide)) s.regs
  hde := by
    show _get_EDSCR_Type_HDE (Exception.edscrB (pipeReg.set () s.regs)) = _
    unfold Exception.edscrB
    exact hde_pipeB _ _
  tda := by
    show _get_EDSCR_Type_TDA (Exception.edscrB (pipeReg.set () s.regs)) = _
    unfold Exception.edscrB
    exact tda_pipeB _ _
  status := by
    show _get_EDSCR_Type_STATUS (Exception.edscrB (pipeReg.set () s.regs)) = _
    unfold Exception.edscrB
    exact status_pipeB _ _
  mem := rfl
  tags := rfl
  events := rfl

theorem bookKeep_fetchAddr (s : State) : BookKeep s { s with regs := fetchAddrSet s.regs } where
  out := out_of_frames fetchAddr_frames (sub_of (by decide)) s.regs
  hde := rfl
  tda := rfl
  status := rfl
  mem := rfl
  tags := rfl
  events := rfl

theorem fetchInstr_frames (gp : Option Bool) :
    Footprint.Frames fetchInstrFp (fun r => fetchInstrRegs r gp) := by
  intro r
  cases r
  cases gp <;>
  simp only [fetchInstrFp, fetchInstrRegs, Footprint.restore, List.foldl_cons, List.foldl_nil,
    Loc.copy, Register.__InstructionStep, Register.BTypeCompatible, Register.InGuardedPage,
    Regs.ref_Bool, IsaWitness.ModelIface.Step.TwoRun.rm_set_set,
    IsaWitness.Std.UserView.LocAlg.regmap_set_self] <;>
  (congr 1 <;> funext j <;> simp only [RegMap.set] <;> by_cases h1 : j = .InGuardedPage <;>
    by_cases h2 : j = .__InstructionStep <;> simp_all)

theorem bookKeep_fetchInstr (s : State) (gp : Option Bool) :
    BookKeep s { s with regs := fetchInstrRegs s.regs gp } where
  out := out_of_frames (fetchInstr_frames gp) (sub_of (by decide)) s.regs
  hde := by cases gp <;> rfl
  tda := by cases gp <;> rfl
  status := by cases gp <;> rfl
  mem := rfl
  tags := rfl
  events := rfl

theorem bookKeep_midState (w : BitVec 32) (u : State) (c : BitVec 4) :
    BookKeep u (midState w u c) where
  out := fun l hl => by
    have h1 := out_of_frames (midRest_frames w) (sub_of (by decide)) u.regs l hl
    have h2 := out_of_frames (cond_frames c) (sub_of (by decide)) (midRest w u.regs) l hl
    exact IsaWitness.Release.Export.CycleKeepsUser.agree_comp (ls := [l])
      (fun l' hl' => by simp at hl'; subst hl'; exact h1)
      (fun l' hl' => by simp at hl'; subst hl'; exact h2) l (List.mem_singleton_self l)
  hde := rfl
  tda := rfl
  status := rfl
  mem := rfl
  tags := rfl
  events := rfl


/-! ## Any frame-respecting register write away from `EDSCR` (the cycle end) -/

/-- A register write that frames `fp`, with `fp` away from `EDSCR` and `MDCCSR_EL0`, is an
`FpKeep fp` step. -/
theorem fpKeep_of_frames {fp : List Loc} {g : Regs → Regs} (fr : Footprint.Frames fp g)
    (hd : Disj fp [.bBitVec_32 ._EDSCR, .bBitVec_64 .MDCCSR_EL0] :=
      by set_option maxRecDepth 30000 in decide) (s : State) :
    FpKeep fp s { s with regs := g s.regs } := by
  have hout : ∀ l, (∀ w ∈ fp, w.overlaps l = false) → l.copy s.regs (g s.regs) = g s.regs :=
    fun l hl => by
      have hA : IsaWitness.ModelIface.ModelFacts.Model.LocFrame.Alg.Facts := inferInstance
      exact hA.agree_of_frames fr (fun w hw => hl w hw) s.regs l (List.mem_singleton_self l)
  have hE : Exception.edscrB (g s.regs) = Exception.edscrB s.regs := by
    have h1 := CertiFFI.Card.Rules.Release.Export.TwoRunRegAgree.agree_bank32
      (fun l hl => hout l (hd l (by simp at hl; simp [hl]))) (reg := ._EDSCR)
      (ls := [.bBitVec_32 ._EDSCR]) (by simp)
    have h2 := CertiFFI.Card.Rules.Release.Export.TwoRunRegAgree.agree_bank64
      (fun l hl => hout l (hd l (by simp at hl; simp [hl]))) (reg := .MDCCSR_EL0)
      (ls := [.bBitVec_64 .MDCCSR_EL0]) (by simp)
    simp only [Exception.edscrB, Register._EDSCR, Register.MDCCSR_EL0, Regs.ref_BitVec_32,
      Regs.ref_BitVec_64, h1, h2]
  exact ⟨hout, by rw [hE], by rw [hE], by rw [hE], rfl, rfl, rfl⟩

open IsaWitness.ModelIface.Step.TwoRun (endFp endCoreFn endCore_frames) in
/-- The cycle end's register writes (`InGuardedPage`, `PSTATE.BTYPE`, `PSTATE.IT`, `BTypeNext`,
`_PC`): register-only, so the cycle end is an `FpKeep endFp` step; memory is not written here
(the fetch walk's AF update is the only memory write of the bookkeeping, see the module doc). -/
theorem fpKeep_endCore (s : State) : FpKeep endFp s { s with regs := endCoreFn s.regs } :=
  fpKeep_of_frames endCore_frames (by decide) s


/-! ## `CycleEpilogueReady` -/

/-- The locations `CycleEpilogueReady` reads. -/
@[expose] def epilogueLocs : List Loc :=
  [.bBool .SPESampleInFlight, .field .ShouldAdvanceSS, .field .FeatureImpl, .bBitVec_64 .SCR_EL3,
    .pstate .EL, .bBitVec_64 .MDSCR_EL1]

theorem FpKeep.epilogueReady {fp : List Loc} {s t : State} (h : FpKeep fp s t)
    (hd : Disj fp epilogueLocs :=
      by set_option maxRecDepth 30000 in decide)
    (he : StepInt.CycleEpilogueReady s) : StepInt.CycleEpilogueReady t := by
  have hF := h.featureAt (hd.sub (by simp [epilogueLocs]))
  have hEL : t.regs.PSTATE.EL = s.regs.PSTATE.EL := h.pstate .EL (hd.sub (by simp [epilogueLocs]))
  have hSCR : Register.SCR_EL3.get t.regs = Register.SCR_EL3.get s.regs :=
    (CertiFFI.Card.Rules.Release.Export.TwoRunRegAgree.agree_bank64
      (h.agree (ls := [.bBitVec_64 .SCR_EL3]) (hd.sub (by simp [epilogueLocs]))) (by simp)).symm
  have hMD : Register.MDSCR_EL1.get t.regs = Register.MDSCR_EL1.get s.regs :=
    (CertiFFI.Card.Rules.Release.Export.TwoRunRegAgree.agree_bank64
      (h.agree (ls := [.bBitVec_64 .MDSCR_EL1]) (hd.sub (by simp [epilogueLocs]))) (by simp)).symm
  have hSP : Register.SPESampleInFlight.get t.regs = Register.SPESampleInFlight.get s.regs := by
    have e := congrArg (fun q : Regs => q.bank_Bool .SPESampleInFlight)
      (h.out (.bBool .SPESampleInFlight) ((hd.sub (by simp [epilogueLocs])) _
        (List.mem_singleton_self _)))
    simpa [Loc.copy] using e.symm
  have hSS : t.regs.ShouldAdvanceSS = s.regs.ShouldAdvanceSS := by
    have e := congrArg (fun q : Regs => q.ShouldAdvanceSS)
      (h.out (.field .ShouldAdvanceSS) ((hd.sub (by simp [epilogueLocs])) _
        (List.mem_singleton_self _)))
    simpa [Loc.copy] using e.symm
  obtain ⟨h1, h2⟩ := (cycleEpilogueReady_iff s).1 he
  refine (cycleEpilogueReady_iff t).2 ⟨hSP ▸ h1, fun hs => ?_⟩
  obtain ⟨r1, r2, r3, r4, r5, r6, r7⟩ := (cycleEndRouting_iff s).1 (h2 (hSS ▸ hs))
  refine (cycleEndRouting_iff t).2
    ⟨(hF _).trans r1, ?_, hSCR ▸ r3, ?_, (hF _).trans r5, fun he2 => ?_, hMD ▸ r7⟩
  · simp only [Regime.haveEL, hF] at r2 ⊢; exact r2
  · simp only [Regime.noAArch32Above, hF] at r4 ⊢; exact r4
  · have := r6 (hEL ▸ he2)
    simp only [SimdAccess.el2At, SimdAccess.hasEL2, SimdAccess.hasEL3, SimdAccess.nonSecure,
      SimdAccess.secureEL2, SimdAccess.secureEL2Allowed, hF, hSCR] at this ⊢
    exact this

/-! ## The census at the two concrete footprints (the `decide` needs a deep recursion) -/

theorem bookFp_keepLocs : Disj bookFp keepLocs := by decide

open IsaWitness.ModelIface.Step.TwoRun (endFp) in
theorem endFp_keepLocs : Disj endFp keepLocs := by decide

theorem BookKeep.censusB {s t : State} (h : BookKeep s t) :
    CensusReady s.regs → CensusReady t.regs :=
  h.census bookFp_keepLocs

open IsaWitness.ModelIface.Step.TwoRun (endFp) in
theorem FpKeep.censusE {s t : State} (h : FpKeep endFp s t) :
    CensusReady s.regs → CensusReady t.regs :=
  h.census endFp_keepLocs

end CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CycleRegFrame
