/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Rules.Release.TwoRun.CycleFetchPFok
public import CertiFFI.Card.Rules.Release.TwoRun.BodyOk
public import CertiFFI.Card.Rules.Release.TwoRun.CycleRestOf
public import CertiFFI.Card.Rules.Release.TwoRun.CT0VE
public import CertiFFI.Card.Bridge.Release.TwoRun.CyclePubOK
public import CertiFFI.Programs.Signer.Function.Evidence.Release.Export.CT0HundCard
public import CertiFFI.Programs.Signer.Function.Evidence.Release.Export.CT0EpilogueCard
public import CertiFFI.Card.Rules.Release.TwoRun.CycleFetchPFH
public import CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CycleRegFrame
public import CertiFFI.Card.Bridge.Release.TwoRun.FetchReadySame
public import CertiFFI.Card.Rules.Release.TwoRun.ViewKeep
public import CertiFFI.Card.Bridge.ModelIface.Step.Export.DebugOffRegs
public import CertiFFI.Card.Rules.Release.Export.QuietOff
public import CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.FetchViewKeep
public import CertiFFI.Card.Bridge.ModelIface.Step.Export.ChoiceAgreeOff
public import CertiFFI.Card.Bridge.ModelIface.Arch.Export.PmuOcc
public import CertiFFI.Card.Bridge.ModelIface.Step.Export.TpiChoiceOff

/-!
# `CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CT0T6`: the CT0 chain from per-word card facts (D2122 T6 (3))

`ct0V_of_words`: for `N` words `w k` with card labels `L k` (boundary), `D k` (decode start and
error label) and `E k` (decode end), the indexed CT0 claim `CT0ClaimV real inv eraseValue L N`
(stated unfolded, `ct0ClaimV_iff`, so that it applies outside `CT0V`) holds from the card's
per-word facts: the decode step pair (`hdec`), the decode's normal run
(`hok`), the SEE reset into `D` with fetch readiness (`hsee`), the boundary step (`hup`), progress
(`hprog`), the end label's labels (`hElab`, `hDlow`), the core single-state facts (`WordCore`,
`EndCore`), the frames of `D`'s state invariant (`hfrR` for register-only steps, which keep
`__ThisInstrEnc` or set it to `A64`; `hfrF` for the fetch with its access-flag update), and the
public sets (`hpub`, `hpcPub`, and `hpubR` over the control reads `ctlReads`). The
cycle's fetch, prelude, poll, epilogue and frames are discharged inside.

Internal (stage 1). Non-vacuity: by the CT0 card instance, at the Export land (stage 2).
Not a CT0 claim.
-/

open IsaWitness.Release.Export.QuietOff (pmuEvent_keeps_off spePre_keeps_off)
open IsaWitness.Release.TwoRun (hpoll_of_quiet sFetchPairAt_weakHDE₀)
@[expose] public section
namespace CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CT0T6
open CertiFFI.Card.Rules.Release.TwoRun
open CertiFFI.Programs.Signer.Function.Evidence.Release.Export
open CertiFFI.Card.Rules.Release.Export
open CertiFFI.Card.Rules.Std.Cycle
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.ModelIface.Model IsaWitness.Std IsaWitness.Std.TwoRun IsaWitness.Std.UserView
open IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.Translate IsaWitness.Std.Leak
open IsaWitness.Release.TwoRun IsaWitness.Release.Export
open IsaWitness.Std.Cycle.InstrFrame (agree_sub)
open IsaWitness.ModelIface.Arch.QuietEdscr (pmuEvent_edscr spePre_edscr)
open IsaWitness.Release.Export.QuietOff (pmuEvent_keeps_off spePre_keeps_off)
open IsaWitness.Std.Mem IsaWitness.Std.Mem.Store IsaWitness.ModelIface.Step.TwoRun
set_option autoImplicit false

/-- The single-state facts at word `w`'s decode label. -/
structure WordCore (w : BitVec 32) (s : State) : Prop where
  code : ∃ b0 b1 b2 b3 : BitVec 8,
    CodeFetchView.CodeAtPC s s.regs._PC b0 b1 b2 b3 ∧ CodeFetchView.codeWord b0 b1 b2 b3 = w
  off : Debug.Off s
  user : Debug.UserCtx s
  nmi : featureAt s.regs .FEAT_NMI = false
  quiet : IsaWitness.ModelIface.Arch.Export.QuietPoll.QuietPend s.regs
  tme : featureAt s.regs .FEAT_TME = false
  btt : BttNotReset s.regs
  edesr : EdesrZero s.regs
  icntr : featureAt s.regs .FEAT_PMUv3_ICNTR = false
  emu : EmulatorTerminationOff s.regs
  ns : NonSecureCycle s.regs
  btype : s.regs.PSTATE.BTYPE = 0#2
  sep : IsaWitness.Cycle.Proof.User.Translation.ReadDescDisjoint s

/-- The single-state facts at a decode end label. -/
structure EndCore (s : State) : Prop where
  off : Debug.Off s
  user : Debug.UserCtx s
  icntr : featureAt s.regs .FEAT_PMUv3_ICNTR = false
  ns : NonSecureCycle s.regs

/-- The locations away from the cycle's bookkeeping writes (`bookFp`) and from what its quiet
PMU/SPE draws may change (`CycleAmbient`). -/
def BookFree (l : Loc) : Bool :=
  (CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CycleRegFrame.bookFp ++ CycleAmbient).all (fun w => !w.overlaps l)

/-- What the cycle's bookkeeping and quiet draws keep: every `BookFree` register, the EL0 view of
memory (`ViewKeep`: translation configuration, EL0 read addresses and bytes, code, leaves,
fetchability, descriptor separation), and, spelled out, the general-purpose registers, `PC`,
`SEE`, `FeatureImpl`, `SCR_EL3` and the BRBE controls. -/
structure ObsKeep (s t : State) : Prop where
  out : ∀ l, BookFree l = true → l.copy s.regs t.regs = t.regs
  view : CertiFFI.Card.Rules.Release.TwoRun.ViewKeep.ViewKeep s t
  gpr : ∀ i : Fin 31, t.regs.gpr[i] = s.regs.gpr[i]
  pc : t.regs._PC = s.regs._PC
  see : Register.SEE.get t.regs = Register.SEE.get s.regs
  feat : t.regs.FeatureImpl = s.regs.FeatureImpl
  scr : Register.SCR_EL3.get t.regs = Register.SCR_EL3.get s.regs
  brbe : CT0RetCard.BrbeOffR s.regs → CT0RetCard.BrbeOffR t.regs


/-- The control reads the G4 frames need the two runs to agree on: the interrupt poll's
draw-steering reads (`PollPub.pollPubReads`, which contain the SPE query's `speReads`) and
`PSTATE.EL`/`nRW`. All are in `cyclePubP` (`ctlReads_sub_cyclePubP`) and in G4's
`ChoiceAgreeOff.ctlReads` (`ctlReads_sub_canonical`), whose other entries (`__GIC_Pending`,
MDCCSR_EL0, the PMU and BRBE controls) these frames do not need. -/
def ctlReads : List Loc := PollPub.pollPubReads ++ [.pstate .EL, .pstate .nRW]

theorem ctlReads_sub_cyclePubP : ∀ l ∈ ctlReads, l ∈ IsaWitness.Release.TwoRun.cyclePubP := by
  decide

theorem ctlReads_sub_canonical :
    ∀ l ∈ ctlReads, l ∈ IsaWitness.ModelIface.Step.ChoiceAgreeOff.ctlReads := by
  decide

/-! The G4 choice frames (`TpiChoiceOff`, `ChoiceAgreeOff`), at `ctlReads`. -/

private theorem tpi_choice [IsaWitness.ModelIface.ModelFacts.ForArch] {S : SLab}
    {req : InterruptReq} (huser : ∀ s, S.sinv s → Debug.UserCtx s)
    (htme : ∀ s, S.sinv s → featureAt s.regs .FEAT_TME = false)
    (hagree : ∀ s s' : State, SLow S s s' → Agree ctlReads s.regs s'.regs)
    (hsinv : ∀ s t : State, S.sinv s → t.regs = s.regs → t.mem = s.mem → S.sinv t) :
    TpiChoicePair S req := by
  letI : IsaWitness.ModelIface.Step.StepFacts := IsaWitness.Std.SveV1.stepSupplier
  intro s s' t t' h ht ht'
  have hV : ∀ l ∈ PollPub.pollPubReads, l ∈ ctlReads := fun _ hl => List.mem_append_left _ hl
  obtain ⟨hcs, hocc⟩ := IsaWitness.ModelIface.Step.TpiChoiceOff.takePending_false_choice_agreeOff
    req hV (by decide) (by decide) (huser s h.2.1) (huser s' h.2.2) (hagree s s' h) h.1.choice
    h.1.occ ht ht'
  have e := takePending_false_same _ (huser s h.2.1) (htme s h.2.1) ht
  have e' := takePending_false_same _ (huser s' h.2.2) (htme s' h.2.2) ht'
  exact ⟨hcs, hocc, hsinv s t h.2.1 e.1 e.2.1, hsinv s' t' h.2.2 e'.1 e'.2.1⟩

private theorem occ_pmu [IsaWitness.ModelIface.ModelFacts.ForArch] (ev : BitVec 16)
    {s₁ s₂ t₁ t₂ : State} (hoff₁ : Debug.Off s₁) (hoff₂ : Debug.Off s₂)
    (hu₁ : Debug.UserCtx s₁) (hu₂ : Debug.UserCtx s₂)
    (hic₁ : featureAt s₁.regs .FEAT_PMUv3_ICNTR = false)
    (hic₂ : featureAt s₂.regs .FEAT_PMUv3_ICNTR = false)
    (hcs : s₁.choiceState = s₂.choiceState) (hocc : s₁.choiceOcc = s₂.choiceOcc)
    (h₁ : (PMUEvent ev : SailM Unit) s₁ = .ok () t₁)
    (h₂ : (PMUEvent ev : SailM Unit) s₂ = .ok () t₂) : t₁.choiceOcc = t₂.choiceOcc := by
  obtain ⟨u₁, u₂, e₁, e₂, -, ho⟩ :=
    IsaWitness.ModelIface.Step.ChoiceAgreeOff.pmuEvent_choice_agreeOff ev hoff₁ hoff₂ hu₁ hu₂
      hic₁ hic₂ hcs hocc
  rw [h₁] at e₁; rw [h₂] at e₂
  cases e₁; cases e₂
  exact ho

private theorem occ_spe [IsaWitness.ModelIface.ModelFacts.ForArch]
    {s₁ s₂ t₁ t₂ : State} (hoff₁ : Debug.Off s₁) (hoff₂ : Debug.Off s₂)
    (hreg : Agree ctlReads s₁.regs s₂.regs)
    (hcs : s₁.choiceState = s₂.choiceState) (hocc : s₁.choiceOcc = s₂.choiceOcc)
    (h₁ : (SPEPreExecution () : SailM Unit) s₁ = .ok () t₁)
    (h₂ : (SPEPreExecution () : SailM Unit) s₂ = .ok () t₂) : t₁.choiceOcc = t₂.choiceOcc := by
  letI : IsaWitness.ModelIface.Step.StepFacts := IsaWitness.Std.SveV1.stepSupplier
  have hsub : ∀ l ∈ SpeQuery.speReads, l ∈ ctlReads := by decide
  exact (IsaWitness.ModelIface.Step.ChoiceAgreeOff.spePre_choice_agreeOff hoff₁ hoff₂
    (agree_sub hsub hreg) hcs hocc h₁ h₂).2

/-- `ct0V_chain_RE` with the cycle-rest fact needed only at the SEE reset of a boundary state,
where the boundary's progress run gives it (`cycleRest_of_userCycle`). -/
private theorem chain_of_prog [IsaWitness.ModelIface.ModelFacts.Model.EndOfDecode.Facts]
    [IsaWitness.ModelIface.ModelFacts.ForArch]
    [IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.IntHookEl0.Facts]
    [IsaWitness.ModelIface.ModelFacts.Add.PairReads.Facts]
    {real : Type} [SailReal real] {inv : InventoryWitnesses} {er : Event → Event}
    {L L₀ Le Lb : Nat → SLab} {N : Nat} (hle : ∀ i, i < N → (Le i).Le (Lb i))
    (hlab : ∀ i, i < N → (Lb i).lab = (L (i + 1)).lab)
    (hup : ∀ i, i < N → ∀ s t, (L i).sinv s → UserCycle real inv s t → (L (i + 1)).sinv t)
    (hprog : ∀ i, i < N → ∀ s, (L i).sinv s → ∃ t, UserCycle real inv s t)
    (hoff : ∀ i, i < N → ∀ s, (L₀ i).sinv s → Debug.Off s)
    (hq : ∀ i, i < N → ∀ s, (L₀ i).sinv s → Debug.UserCtx s ∧
      featureAt s.regs .FEAT_NMI = false ∧
      IsaWitness.ModelIface.Arch.Export.QuietPoll.QuietPend s.regs)
    (htme : ∀ i, i < N → ∀ s, (L₀ i).sinv s → featureAt s.regs .FEAT_TME = false)
    (hbtt : ∀ i, i < N → ∀ s, (L₀ i).sinv s → BttNotReset s.regs)
    (hagreeP : ∀ i, i < N → ∀ s s' : State, SLow (L₀ i) s s' →
      Agree ctlReads s.regs s'.regs)
    (hsinvT : ∀ i, i < N → ∀ s t : State, (L₀ i).sinv s → t.regs = s.regs → t.mem = s.mem →
      (L₀ i).sinv t)
    (hsee : ∀ i, i < N → ∀ s s', SLow (L i) s s' → SLow (L₀ i) (seeReset s) (seeReset s'))
    (hnsR : ∀ i, i < N → ∀ s, (L₀ i).sinv s → ∀ (req : InterruptReq) (s0 u : State),
      cycleDraws s = .ok req s0 → TakePendingInterrupts req s0 = .ok false u →
      ∀ (b : Bool) (r : State),
      (do resetCheck; (userBody (real := real) : SailM Unit)) u ≠
        .error (.User (.Error_SError b)) r)
    (hbody : ∀ i, i < N → SPairM er (L₀ i) (Le i) (Lb i) Eq
      (__InstructionExecute (real := real) () : SailM Unit)
      (__InstructionExecute (real := real) ())) :
    CT0ClaimV real inv er L N := by
  have htop : ∀ i, i < N → SPairM er (L₀ i) (Le i) (Lb i) Eq
      (__TopLevel (real := real) () : SailM Unit) (__TopLevel (real := real) ()) := by
    intro i hi
    have huser : ∀ s, (L₀ i).sinv s → Debug.UserCtx s := fun s h => (hq i hi s h).1
    exact topLevel_spair_nsRE (er := er) (hle i hi) (hoff i hi) huser (htme i hi)
      (hpoll_of_quiet (hq i hi))
      (fun _ => tpi_choice huser (htme i hi) (hagreeP i hi) (hsinvT i hi))
      (hbtt i hi) (hbody i hi) (hnsR i hi)
  have hlock : LockstepV real inv L N := by
    refine lockstepV_intro fun i hi s s' t hs ht => ?_
    have hu := ht
    unfold UserCycle InstrCycle at ht ⊢
    have h0 := hsee i hi s s' hs
    have p := htop i hi _ _ h0
    unfold SPairAt at p
    rw [ht.1] at p
    cases h' : (__TopLevel (real := real) () : SailM Unit) (seeReset s') with
    | ok a t' =>
      cases a
      obtain ⟨t0, ht0⟩ := hprog i hi s' hs.2.2
      obtain ⟨r1, r2, r3⟩ := cycleRest_of_userCycle ht0 h'
      exact ⟨t', rfl, r1, r2, r3⟩
    | error e t' =>
      rw [h'] at p
      exact p.elim
  refine ct0V_of_stepPairs hlock ?_
  intro i hi
  have h1 := stepPair_userCycle (inv := inv) (hsee i hi) (stepPair_instrCycle (htop i hi))
  have h2 := StepPair.upgrade h1 (hup i hi)
  have e : (⟨(Lb i).lab, (L (i + 1)).sinv⟩ : SLab) = L (i + 1) := by rw [hlab i hi]
  exact e ▸ h2

/-! ### Frames of the core facts -/

section frames
variable [IsaWitness.ModelIface.ModelFacts.ForArch] [IsaWitness.ModelIface.Step.StepFacts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Debug.Internal.Config.Facts]
open CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CycleRegFrame
open IsaWitness.ModelIface.Step.TwoRun (endFp endCoreFn nonOcc)
set_option maxRecDepth 30000

private theorem scr_keep {fp : List Loc} {s t : State} (h : FpKeep fp s t)
    (hd : Disj fp [.bBitVec_64 .SCR_EL3]) :
    Register.SCR_EL3.get t.regs = Register.SCR_EL3.get s.regs :=
  (IsaWitness.Release.Export.TwoRunRegAgree.agree_bank64
    (h.agree (ls := [.bBitVec_64 .SCR_EL3]) hd) (by simp)).symm

private theorem nsc_keep {fp : List Loc} {s t : State} (h : FpKeep fp s t)
    (hd : Disj fp [.field .FeatureImpl, .bBitVec_64 .SCR_EL3]) (hn : NonSecureCycle s.regs) :
    NonSecureCycle t.regs := by
  have hF := h.featureAt (hd.sub (by simp))
  have hSCR := scr_keep h (hd.sub (by simp))
  obtain ⟨h1, h2, h3⟩ := hn
  refine ⟨(hF _).trans h1, ?_, hSCR ▸ h3⟩
  simp only [Regime.haveEL, hF] at h2 ⊢
  exact h2

omit [IsaWitness.ModelIface.ModelFacts.ForArch] [IsaWitness.ModelIface.Step.StepFacts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Debug.Internal.Config.Facts] in
private theorem userCtx_regs {s t : State} (hr : t.regs = s.regs) (h : Debug.UserCtx s) :
    Debug.UserCtx t := by
  obtain ⟨a, b, c, d, e, f⟩ := h
  exact ⟨by rw [hr]; exact a, by rw [hr]; exact b, by rw [hr]; exact c, by rw [hr]; exact d,
    by rw [hr]; exact e, by rw [hr]; exact f⟩

omit [IsaWitness.ModelIface.ModelFacts.ForArch]
  [IsaWitness.ModelIface.Arch.ArchFacts.Debug.Internal.Config.Facts] in
/-- The core facts at `t` from those at `s` (memory side, through the view) and at `s'` (the
registers, `t.regs = s'.regs`). -/
private theorem wordCore_of {w : BitVec 32} {s s' t : State} (hc : WordCore w s)
    (hc' : WordCore w s') (hr : t.regs = s'.regs) (hpc : t.regs._PC = s.regs._PC)
    (hv : ViewKeep.ViewKeep s t) : WordCore w t := by
  obtain ⟨b0, b1, b2, b3, hcd, hw⟩ := hc.code
  have hcode : CodeFetchView.CodeAtPC t t.regs._PC b0 b1 b2 b3 := by
    rw [hpc]; exact hv.code _ _ _ _ _ hcd
  exact ⟨⟨b0, b1, b2, b3, hcode, hw⟩,
    IsaWitness.ModelIface.Step.DebugOffRegs.debugOff_of_regs hr hc'.off, userCtx_regs hr hc'.user,
    by rw [hr]; exact hc'.nmi, by rw [hr]; exact hc'.quiet, by rw [hr]; exact hc'.tme,
    by rw [hr]; exact hc'.btt, by rw [hr]; exact hc'.edesr, by rw [hr]; exact hc'.icntr,
    by rw [hr]; exact hc'.emu, by rw [hr]; exact hc'.ns, by rw [hr]; exact hc'.btype,
    hv.sep hc.sep⟩

omit [IsaWitness.ModelIface.ModelFacts.ForArch] [IsaWitness.ModelIface.Step.StepFacts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Debug.Internal.Config.Facts] in
private theorem obsKeep_of {s s' t : State} (hk : ObsKeep s s') (hr : t.regs = s'.regs)
    (hv : ViewKeep.ViewKeep s t) : ObsKeep s t :=
  ⟨fun l hl => by rw [hr]; exact hk.out l hl, hv,
    fun i => by rw [hr]; exact hk.gpr i, by rw [hr]; exact hk.pc, by rw [hr]; exact hk.see,
    by rw [hr]; exact hk.feat, by rw [hr]; exact hk.scr, fun hb => by rw [hr]; exact hk.brbe hb⟩

omit [IsaWitness.ModelIface.ModelFacts.ForArch] [IsaWitness.ModelIface.Step.StepFacts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Debug.Internal.Config.Facts] in
private theorem obsKeep_refl (s : State) : ObsKeep s s :=
  ⟨fun l _ => IsaWitness.Std.UserView.LocAlg.copy_self l s.regs, ViewKeep.ViewKeep.refl s,
    fun _ => rfl, rfl, rfl, rfl, rfl, id⟩

private theorem wordCore_book {w : BitVec 32} {s t : State} (h : BookKeep s t)
    (hc : WordCore w s) : WordCore w t := by
  obtain ⟨b0, b1, b2, b3, hcd, hw⟩ := hc.code
  have hpc : t.regs._PC = s.regs._PC := h.pc
  have hcode : CodeFetchView.CodeAtPC t t.regs._PC b0 b1 b2 b3 := by
    rw [hpc]; exact h.viewKeep.code _ _ _ _ _ hcd
  exact ⟨⟨b0, b1, b2, b3, hcode, hw⟩, h.debugOff (hoff := hc.off), h.userCtx (hu := hc.user),
    (h.featureAt (f := .FEAT_NMI)).trans hc.nmi, h.quietPend.2 hc.quiet,
    (h.featureAt (f := .FEAT_TME)).trans hc.tme, h.bttNotReset.2 hc.btt, h.edesrZero.2 hc.edesr,
    (h.featureAt (f := .FEAT_PMUv3_ICNTR)).trans hc.icntr, h.emulatorOff.2 hc.emu,
    nsc_keep h (by decide) hc.ns, (h.pstate .BTYPE (by decide)).trans hc.btype,
    h.viewKeep.sep hc.sep⟩

omit [IsaWitness.ModelIface.ModelFacts.ForArch] [IsaWitness.ModelIface.Step.StepFacts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Debug.Internal.Config.Facts] in
private theorem bookFree_fp {fp : List Loc} (hfp : ∀ w ∈ fp, w ∈ bookFp ++ CycleAmbient)
    {l : Loc} (h : BookFree l = true) : ∀ w ∈ fp, w.overlaps l = false := fun w hw => by
  have := List.all_eq_true.1 h w (hfp w hw)
  simpa using this

/-- The locations `BrbeOffR` reads (`RetOffLtb.brbeLocs`, whose body is not exposed). -/
private def brbeLocsV : List Loc := [.pstate .EL, .field .FeatureImpl, .bBitVec_64 .MDCR_EL3]

/-- `BrbeOffR` depends only on `brbeLocsV` (as `RetOffLtb.brbeOffR_agreeB`). -/
private theorem brbeOffR_agreeV {r r' : Regs}
    (h : IsaWitness.ModelIface.Arch.BranchProfOff.BrbeOffR r) (hag : Agree brbeLocsV r r') :
    IsaWitness.ModelIface.Arch.BranchProfOff.BrbeOffR r' := by
  obtain ⟨h0, h32, h3, hoff⟩ := h
  have hfi : r.FeatureImpl = r'.FeatureImpl := by
    have e := congrArg (fun q : Regs => q.FeatureImpl) (hag (Loc.field .FeatureImpl) (by decide))
    simpa [Loc.copy] using e
  have hf : ∀ f, featureAt r f = featureAt r' f := IsaWitness.Std.featureAt_congr hfi
  have hel : r.PSTATE.EL = r'.PSTATE.EL :=
    IsaWitness.Std.SimdAccess.agree_pstateField hag .EL (by decide)
  have hm : r.bank_BitVec_64 .MDCR_EL3 = r'.bank_BitVec_64 .MDCR_EL3 :=
    IsaWitness.Std.agree_b64 hag .MDCR_EL3 (by decide)
  refine ⟨hel ▸ h0, hf _ ▸ h32, ?_, ?_⟩
  · simpa only [IsaWitness.Std.Regime.haveEL, hf] using h3
  · show _get_MDCR_EL3_Type_SBRBE (r'.bank_BitVec_64 .MDCR_EL3) = 0#2
    rw [← hm]; exact hoff

private theorem obsKeep_book {s t : State} (h : BookKeep s t) : ObsKeep s t := by
  have hv := h.viewKeep
  exact ⟨fun l hl => h.out l (bookFree_fp (fun w hw => List.mem_append_left _ hw) hl), hv,
    fun i => h.gpr (i := i), h.pc, h.see, h.featureImpl, scr_keep h (by decide),
    fun hb => brbeOffR_agreeV hb (h.agree (by decide))⟩

private theorem wordCore_amb {w : BitVec 32} {s t : State} (h : FpKeep CycleAmbient s t)
    (hoffT : Debug.Off t) (hc : WordCore w s) : WordCore w t := by
  obtain ⟨b0, b1, b2, b3, hcd, hw⟩ := hc.code
  have hpc : t.regs._PC = s.regs._PC := h.pc
  have hcode : CodeFetchView.CodeAtPC t t.regs._PC b0 b1 b2 b3 := by
    rw [hpc]; exact h.viewKeep.code _ _ _ _ _ hcd
  exact ⟨⟨b0, b1, b2, b3, hcode, hw⟩, hoffT, h.userCtx (hu := hc.user),
    (h.featureAt (f := .FEAT_NMI)).trans hc.nmi, h.quietPend.2 hc.quiet,
    (h.featureAt (f := .FEAT_TME)).trans hc.tme, h.bttNotReset.2 hc.btt, h.edesrZero.2 hc.edesr,
    (h.featureAt (f := .FEAT_PMUv3_ICNTR)).trans hc.icntr, h.emulatorOff.2 hc.emu,
    nsc_keep h (by decide) hc.ns, (h.pstate .BTYPE (by decide)).trans hc.btype,
    h.viewKeep.sep hc.sep⟩

private theorem obsKeep_amb {s t : State} (h : FpKeep CycleAmbient s t) : ObsKeep s t := by
  have hv := h.viewKeep
  exact ⟨fun l hl => h.out l (bookFree_fp (fun w hw => List.mem_append_right _ hw) hl), hv,
    fun i => h.gpr (i := i), h.pc, h.see, h.featureImpl, scr_keep h (by decide),
    fun hb => brbeOffR_agreeV hb (h.agree (by decide))⟩

private theorem fpKeep_end {s t : State} (hr : t.regs = endCoreFn s.regs)
    (hn : nonOcc t = nonOcc s) : FpKeep endFp s t := by
  have h := fpKeep_endCore s
  unfold nonOcc at hn
  have hm : t.mem = s.mem := congrArg (fun p => p.1) hn
  have htg : t.tags = s.tags := congrArg (fun p => p.2.1) hn
  have hev : t.events = s.events := congrArg (fun p => p.2.2.1) hn
  refine ⟨fun l hl => ?_, ?_, ?_, ?_, hm, htg, hev⟩
  · rw [hr]; exact h.out l hl
  · rw [hr]; exact h.hde
  · rw [hr]; exact h.tda
  · rw [hr]; exact h.status

private theorem endCore_end {s t : State} (h : FpKeep endFp s t) (hc : EndCore s) :
    EndCore t :=
  ⟨h.debugOff (hoff := hc.off), h.userCtx (hu := hc.user),
    (h.featureAt (f := .FEAT_PMUv3_ICNTR)).trans hc.icntr, nsc_keep h (by decide) hc.ns⟩

private theorem endCore_amb {s t : State} (h : FpKeep CycleAmbient s t) (hoffT : Debug.Off t)
    (hc : EndCore s) : EndCore t :=
  ⟨hoffT, h.userCtx (hu := hc.user),
    (h.featureAt (f := .FEAT_PMUv3_ICNTR)).trans hc.icntr, nsc_keep h (by decide) hc.ns⟩

omit [IsaWitness.ModelIface.ModelFacts.ForArch]
  [IsaWitness.ModelIface.Arch.ArchFacts.Debug.Internal.Config.Facts] in
/-- A quiet run with the `EDSCR` debug fields kept is a `CycleAmbient` frame step. -/
private theorem fpKeep_quiet {s t : State} (hm : t.mem = s.mem) (htg : t.tags = s.tags)
    (hev : t.events = s.events) (hres : Footprint.restore CycleAmbient s.regs t.regs = s.regs)
    (hed : _get_EDSCR_Type_HDE (Exception.edscrB t.regs) =
        _get_EDSCR_Type_HDE (Exception.edscrB s.regs) ∧
      _get_EDSCR_Type_TDA (Exception.edscrB t.regs) =
        _get_EDSCR_Type_TDA (Exception.edscrB s.regs) ∧
      _get_EDSCR_Type_STATUS (Exception.edscrB t.regs) =
        _get_EDSCR_Type_STATUS (Exception.edscrB s.regs)) :
    FpKeep CycleAmbient s t :=
  ⟨fun l hl => agree_of_restoreAmb hres hl l (List.mem_singleton_self l), hed.1, hed.2.1,
    hed.2.2, hm, htg, hev⟩

end frames

/-! ### The quiet PMU/SPE draws at labels keeping `Debug.Off` -/

section quiet
variable [IsaWitness.ModelIface.ModelFacts.ForArch]

/-- The state after a quiet run, as `hkeep` takes it. -/
private abbrev QuietStep (s t : State) : Prop :=
  t.mem = s.mem ∧ t.tags = s.tags ∧ t.events = s.events ∧
    Footprint.restore CycleAmbient s.regs t.regs = s.regs

private theorem quietPair_pmuS
    [hP : IsaWitness.ModelIface.Arch.ArchFacts.Debug.Internal.Off.Pmu.Facts] {S : SLab}
    (hoff : ∀ s, S.sinv s → Debug.Off s) (huser : ∀ s, S.sinv s → Debug.UserCtx s)
    (hic : ∀ s, S.sinv s → featureAt s.regs .FEAT_PMUv3_ICNTR = false)
    (hkeep : ∀ s t : State, S.sinv s →
      (PMUEvent PMU_EVENT_INST_SPEC : SailM Unit) s = .ok () t → QuietStep s t → S.sinv t) :
    QuietChoicePair S (PMUEvent PMU_EVENT_INST_SPEC) := by
  letI : IsaWitness.ModelIface.Step.StepFacts := IsaWitness.Std.SveV1.stepSupplier
  intro s s' t t' a b h ht ht'
  cases a; cases b
  have hocc := occ_pmu PMU_EVENT_INST_SPEC (hoff s h.2.1) (hoff s' h.2.2) (huser s h.2.1)
    (huser s' h.2.2) (hic s h.2.1) (hic s' h.2.2) h.1.choice h.1.occ ht ht'
  obtain ⟨u, hu, hm, htg, hev, -, hres⟩ :=
    hP.pmu_quiet s (hoff s h.2.1) (huser s h.2.1) PMU_EVENT_INST_SPEC
  obtain ⟨u', hu', hm', htg', hev', -, hres'⟩ :=
    hP.pmu_quiet s' (hoff s' h.2.2) (huser s' h.2.2) PMU_EVENT_INST_SPEC
  rw [ht] at hu; cases hu
  rw [ht'] at hu'; cases hu'
  exact ⟨hocc, hkeep s t h.2.1 ht ⟨hm, htg, hev, hres⟩,
    hkeep s' t' h.2.2 ht' ⟨hm', htg', hev', hres'⟩⟩

private theorem quietPair_spe
    [hS : IsaWitness.ModelIface.Arch.ArchFacts.Debug.Internal.Off.SpePre.Facts] {S : SLab}
    (hoff : ∀ s, S.sinv s → Debug.Off s)
    (hagree : ∀ s s' : State, SLow S s s' → Agree ctlReads s.regs s'.regs)
    (hkeep : ∀ s t : State, S.sinv s →
      (SPEPreExecution () : SailM Unit) s = .ok () t → QuietStep s t → S.sinv t) :
    QuietChoicePair S (SPEPreExecution ()) := by
  letI : IsaWitness.ModelIface.Step.StepFacts := IsaWitness.Std.SveV1.stepSupplier
  intro s s' t t' a b h ht ht'
  cases a; cases b
  have hocc := occ_spe (hoff s h.2.1) (hoff s' h.2.2)
    (hagree s s' h) h.1.choice h.1.occ ht ht'
  obtain ⟨u, hu, hm, htg, hev, -, hres⟩ := hS.spePre_quiet s (hoff s h.2.1)
  obtain ⟨u', hu', hm', htg', hev', -, hres'⟩ := hS.spePre_quiet s' (hoff s' h.2.2)
  rw [ht] at hu; cases hu
  rw [ht'] at hu'; cases hu'
  exact ⟨hocc, hkeep s t h.2.1 ht ⟨hm, htg, hev, hres⟩,
    hkeep s' t' h.2.2 ht' ⟨hm', htg', hev', hres'⟩⟩

private theorem quietPair_pmuR
    [hP : IsaWitness.ModelIface.Arch.ArchFacts.Debug.Internal.Off.Pmu.Facts] {S : SLab}
    (hoff : ∀ s, S.sinv s → Debug.Off s) (huser : ∀ s, S.sinv s → Debug.UserCtx s)
    (hic : ∀ s, S.sinv s → featureAt s.regs .FEAT_PMUv3_ICNTR = false)
    (hkeep : ∀ s t : State, S.sinv s →
      (PMUEvent PMU_EVENT_INST_RETIRED : SailM Unit) s = .ok () t → QuietStep s t → S.sinv t) :
    QuietChoicePair S (PMUEvent PMU_EVENT_INST_RETIRED) := by
  letI : IsaWitness.ModelIface.Step.StepFacts := IsaWitness.Std.SveV1.stepSupplier
  intro s s' t t' a b h ht ht'
  cases a; cases b
  have hocc := occ_pmu PMU_EVENT_INST_RETIRED (hoff s h.2.1) (hoff s' h.2.2)
    (huser s h.2.1) (huser s' h.2.2) (hic s h.2.1) (hic s' h.2.2) h.1.choice h.1.occ ht ht'
  obtain ⟨u, hu, hm, htg, hev, -, hres⟩ :=
    hP.pmu_quiet s (hoff s h.2.1) (huser s h.2.1) PMU_EVENT_INST_RETIRED
  obtain ⟨u', hu', hm', htg', hev', -, hres'⟩ :=
    hP.pmu_quiet s' (hoff s' h.2.2) (huser s' h.2.2) PMU_EVENT_INST_RETIRED
  rw [ht] at hu; cases hu
  rw [ht'] at hu'; cases hu'
  exact ⟨hocc, hkeep s t h.2.1 ht ⟨hm, htg, hev, hres⟩,
    hkeep s' t' h.2.2 ht' ⟨hm', htg', hev', hres'⟩⟩

end quiet

/-- The fetch label: `D` with `BTYPE = 0` as its register invariant. -/
private def fetchLab (D : SLab) : SLab :=
  { lab := { D.lab with inv := fun r => r.PSTATE.BTYPE = 0#2 }, sinv := D.sinv }

/-- The cycle's start predicate at `D`. -/
private def q0 (D : SLab) (s : State) : Prop :=
  D.sinv s ∧ IsaWitness.Release.TwoRun.FetchReady D.lab.pubMem s

/-- The end label at the next boundary label `Ln`. -/
private def endLab (Ln : SLab) : SLab :=
  { lab := Ln.lab, sinv := fun s => EndCore s ∧ StepInt.CycleEpilogueReady s }


section btype
variable [IsaWitness.ModelIface.ModelFacts.ForArch] [IsaWitness.ModelIface.Step.StepFacts]

omit [IsaWitness.ModelIface.ModelFacts.ForArch] [IsaWitness.ModelIface.Step.StepFacts] in
private theorem btype_of_agree {r r' : Regs} (h : Agree [.pstate .BTYPE] r r') :
    r'.PSTATE.BTYPE = r.PSTATE.BTYPE := by
  have h1 := h (.pstate .BTYPE) (List.mem_singleton_self _)
  have hread := congrArg (fun q : Regs => PField.BTYPE.get q.PSTATE) h1
  exact hread.symm

omit [IsaWitness.ModelIface.ModelFacts.ForArch] [IsaWitness.ModelIface.Step.StepFacts] in
/-- A register write framing `fp` away from `PSTATE.BTYPE` keeps `BTYPE`. -/
private theorem btype_frames {fp : List Loc} {g : Regs → Regs} (fr : Footprint.Frames fp g)
    (hd : ∀ w ∈ fp, w.overlaps (.pstate .BTYPE) = false) (r : Regs) :
    (g r).PSTATE.BTYPE = r.PSTATE.BTYPE := by
  have hA : IsaWitness.ModelIface.ModelFacts.Model.LocFrame.Alg.Facts := inferInstance
  have h := hA.agree_of_frames fr hd r (.pstate .BTYPE) (List.mem_singleton_self _)
  have hread := congrArg (fun q : Regs => PField.BTYPE.get q.PSTATE) h
  exact hread.symm

end btype

theorem ct0V_of_words {real : Type} [SailReal real] [SailReal.Laws real]
    {inv : InventoryWitnesses} {L D E : Nat → SLab} {w : Nat → BitVec 32} {N : Nat}
    (hdec : ∀ k, k < N → SPairM eraseValue (D k) (D k) (E k) Eq
      (__DecodeExecute (real := real) .__A64 (w k) : SailM Unit)
      (__DecodeExecute (real := real) .__A64 (w k)))
    (hok : ∀ k, k < N → ∀ s, (D k).sinv s →
      ∃ t, (__DecodeExecute (real := real) .__A64 (w k) : SailM Unit) s = .ok () t)
    (hsee : ∀ k, k < N → ∀ s s', SLow (L k) s s' →
      SLow (D k) (seeReset s) (seeReset s') ∧
        IsaWitness.Release.TwoRun.FetchReady (D k).lab.pubMem (seeReset s) ∧
        IsaWitness.Release.TwoRun.FetchReady (D k).lab.pubMem (seeReset s'))
    (hup : ∀ k, k < N → ∀ s t, (L k).sinv s → UserCycle real inv s t → (L (k + 1)).sinv t)
    (hprog : ∀ k, k < N → ∀ s, (L k).sinv s → ∃ t, UserCycle real inv s t)
    (hElab : ∀ k, k < N → (E k).lab = (L (k + 1)).lab)
    (hDlow : ∀ k, k < N → ∀ s s', Low (D k).lab s s' → Low (L (k + 1)).lab s s')
    (hLinv : ∀ k, k < N → ∀ r, (L (k + 1)).lab.inv r)
    (hDinv : ∀ k, k < N → ∀ r : Regs, r.PSTATE.BTYPE = 0#2 → (D k).lab.inv r)
    (hcore : ∀ k, k < N → ∀ s, (D k).sinv s → WordCore (w k) s)
    (hend : ∀ k, k < N → ∀ s, (E k).sinv s → EndCore s)
    (hfrR : ∀ k, k < N → ∀ s t, (D k).sinv s → ObsKeep s t → t.mem = s.mem →
      (t.regs.«__ThisInstrEnc» = s.regs.«__ThisInstrEnc» ∨ t.regs.«__ThisInstrEnc» = .__A64) →
      WordCore (w k) t → (D k).sinv t)
    (hfrF : ∀ k, k < N → ∀ s t (c : Cfg) pa upd, (D k).sinv s → ObsKeep s t →
      cfgAt { s with regs := fetchInstrRegs s.regs none } s.regs._PC = some c →
      okResult (translate c (memOf s) fetchAccess s.regs._PC) = some (pa, upd) →
      t.regs = fetchInstrRegs s.regs
        (fetchInstrGp (translate c (memOf s) fetchAccess s.regs._PC)) →
      t.mem = applyUpdate c.ee s.mem upd → WordCore (w k) t → (D k).sinv t)
    (hwalk : ∀ k, k < N → ∀ s s', SLow (D k) s s' →
      IsaWitness.ModelIface.Step.TwoRun.WalkCongr.WalkRegsEqHDE s.regs s'.regs)
    (hpcPub : ∀ k, k < N → Loc.field ._PC ∈ (D k).lab.pub)
    (hpub : ∀ k, k < N → CyclePubOK (D k).lab.pub)
    (hpubL : ∀ k, k < N → CyclePubOK (L (k + 1)).lab.pub)
    (hpubR : ∀ k, k < N → ∀ l ∈ ctlReads, l ∈ (D k).lab.pub) :
    ∀ (s s' t : State), SLow (L 0) s s' → RunG (UserCycle real inv) N s t →
      ∃ t', RunG (UserCycle real inv) N s' t' ∧ SameObs eraseValue s t s' t' ∧
        SLow (L N) t t' := by
  refine ct0ClaimV_iff.mp ?_
  haveI : IsaWitness.ModelIface.Step.StepFacts := IsaWitness.Std.SveV1.stepSupplier
  have endOf : ∀ {w : BitVec 32} {s : State}, WordCore w s →
      EndCore s ∧ StepInt.CycleEpilogueReady s := fun c =>
    ⟨⟨c.off, c.user, c.icntr, c.ns⟩, CT0EpilogueCard.epilogueReady_of_off c.off c.user c.ns⟩
  have hle : ∀ k, k < N → (D k).Le (endLab (L (k + 1))) := fun k hk s s' h =>
    ⟨hDlow k hk s s' h.1, endOf (hcore k hk s h.2.1), endOf (hcore k hk s' h.2.2)⟩
  have hFD : ∀ k, k < N → (fetchLab (D k)).Le (D k) := fun k hk s s' h =>
    ⟨⟨h.1.regs, h.1.choice, h.1.occ, h.1.mem, hDinv k hk _ h.1.inv, hDinv k hk _ h.1.inv'⟩,
      h.2.1, h.2.2⟩
  -- `D.sinv` through a register-and-view frame step
  have hobs : ∀ k, k < N → ∀ s s' t, (D k).sinv s → ObsKeep s s' → WordCore (w k) s' →
      t.regs = s'.regs → ViewKeep.ViewKeep s t → ObsKeep s t ∧ WordCore (w k) t :=
    fun k hk s s' t hs hk' hc' hr hv => ⟨obsKeep_of hk' hr hv,
      wordCore_of (hcore k hk s hs) hc' hr (by rw [hr]; exact hk'.pc) hv⟩
  have hbookD : ∀ k, k < N → ∀ s t, (D k).sinv s → CycleRegFrame.BookKeep s t →
      (t.regs.«__ThisInstrEnc» = s.regs.«__ThisInstrEnc» ∨ t.regs.«__ThisInstrEnc» = .__A64) →
      (D k).sinv t :=
    fun k hk s t hs h he => hfrR k hk s t hs (obsKeep_book h) h.mem he
      (wordCore_book h (hcore k hk s hs))
  have hsame : ∀ k, k < N → ∀ s t : State, q0 (D k) s → t.regs = s.regs → t.mem = s.mem →
      q0 (D k) t := fun k hk s t hs hr hm =>
    have o := hobs k hk s s t hs.1 (obsKeep_refl s) (hcore k hk s hs.1) hr
      (ViewKeep.viewKeep_sameRegs hr hm)
    ⟨hfrR k hk s t hs.1 o.1 hm (.inl (by rw [hr])) o.2,
      FetchReadySame.fetchReady_same_regs_mem hs.2 hr hm⟩
  -- the quiet draws keep the labels
  have hqD : ∀ k, k < N → ∀ (x : SailM Unit), (∀ s t, (D k).sinv s → x s = .ok () t →
      Debug.Off t ∧ _get_EDSCR_Type_HDE (Exception.edscrB t.regs) =
        _get_EDSCR_Type_HDE (Exception.edscrB s.regs) ∧
      _get_EDSCR_Type_TDA (Exception.edscrB t.regs) =
        _get_EDSCR_Type_TDA (Exception.edscrB s.regs) ∧
      _get_EDSCR_Type_STATUS (Exception.edscrB t.regs) =
        _get_EDSCR_Type_STATUS (Exception.edscrB s.regs)) →
      ∀ s t, (D k).sinv s → x s = .ok () t → QuietStep s t → (D k).sinv t :=
    fun k hk x hx s t hs ht hq => by
      obtain ⟨hoffT, hed⟩ := hx s t hs ht
      have hfp := fpKeep_quiet hq.1 hq.2.1 hq.2.2.1 hq.2.2.2 hed
      have he : t.regs.«__ThisInstrEnc» = s.regs.«__ThisInstrEnc» := by
        have e := congrArg (fun r : Regs => r.«__ThisInstrEnc»)
          (hfp.out (.field .«__ThisInstrEnc») (by decide))
        simpa [Loc.copy] using e.symm
      exact hfrR k hk s t hs (obsKeep_amb hfp) hq.1 (.inl he)
        (wordCore_amb hfp hoffT (hcore k hk s hs))
  have endOf' : ∀ {s : State}, EndCore s → EndCore s ∧ StepInt.CycleEpilogueReady s := fun c =>
    ⟨c, CT0EpilogueCard.epilogueReady_of_off c.off c.user c.ns⟩
  have hEE : ∀ k, k < N → (E k).Le (endLab (L (k + 1))) := fun k hk s s' h =>
    ⟨show Low (L (k + 1)).lab s s' by rw [← hElab k hk]; exact h.1, endOf' (hend k hk s h.2.1),
      endOf' (hend k hk s' h.2.2)⟩
  have key : ∀ k, k < N →
      SPairM eraseValue ⟨(fetchLab (D k)).lab, q0 (D k)⟩ (D k) (endLab (L (k + 1))) Eq
        (__InstructionExecute (real := real) () : SailM Unit)
        (__InstructionExecute (real := real) ()) ∧
      ∀ u, q0 (D k) u → ∀ (b : Bool) (r : State),
        (do resetCheck; (userBody (real := real) : SailM Unit)) u ≠
          .error (.User (.Error_SError b)) r := by
    intro k hk
    have hc := hcore k hk
    have hagF : ∀ s s' : State, SLow (fetchLab (D k)) s s' → Agree ctlReads s.regs s'.regs :=
      fun s s' h => agree_sub (hpubR k hk) h.1.regs
    have hsinvP₀ : ∀ s, q0 (D k) s → q0 (D k) (IsaWitness.ModelIface.Arch.S3Fetch.setReg
        IsaWitness.ModelIface.Arch.S3Fetch.pipeReg () s) := fun s hs =>
      ⟨hbookD k hk _ _ hs.1 (CycleRegFrame.bookKeep_pipeReg s) (.inl rfl),
        IsaWitness.Release.TwoRun.FetchPre.fetchReady_pipeReg hs.2⟩
    have hsinvA₀ : ∀ s, q0 (D k) s → q0 (D k) { s with regs := fetchAddrSet s.regs } :=
      fun s hs => ⟨hbookD k hk _ _ hs.1 (CycleRegFrame.bookKeep_fetchAddr s)
        (.inl rfl),
        IsaWitness.Release.TwoRun.FetchPre.fetchReady_fetchAddrSet hs.2⟩
    have hF : SFetchPairAt eraseValue ⟨(fetchLab (D k)).lab, q0 (D k)⟩ (fetchLab (D k))
        (fetchLab (D k)) (fun _ => True) := by
      refine sFetchPairAt_weakHDE₀ (hpcPub k hk)
        (fun s₁ s₂ h => hwalk k hk s₁ s₂ (hFD k hk s₁ s₂ ⟨h.1, h.2.1.1, h.2.2.1⟩))
        (fun s hs => hs.2) (fun r gp h => ?_) ?_
      · show (fetchInstrRegs r gp).PSTATE.BTYPE = 0#2
        rw [btype_frames (CycleRegFrame.fetchInstr_frames gp) (by decide) r]; exact h
      · intro s t c pa upd hs hcfg hok' htr htm _
        have o := hobs k hk s _ t hs.1 (obsKeep_book (CycleRegFrame.bookKeep_fetchInstr s _))
          (wordCore_book (CycleRegFrame.bookKeep_fetchInstr s _) (hc s hs.1)) htr
          (FetchViewKeep.fetch_viewKeep (hc s hs.1).sep hcfg hok' htr htm)
        exact hfrF k hk s t c pa upd hs.1 o.1 hcfg hok' htr htm o.2
    have hP : ∀ u t f, q0 (D k) u →
        (__FetchInstr u.regs._PC : SailM (__InstrEnc × BitVec 32)) u = .ok f t →
        f = (.__A64, w k) := fun u t f hu hf => by
      obtain ⟨b0, b1, b2, b3, hcd, hw⟩ := (hc u hu.1).code
      rw [IsaWitness.Release.Export.FetchWord.fetch_eq_of_fetchReady hu.2 hcd hf, hw]
    have okff : ∀ t, q0 (D k) t → ∃ f u, (userFetchAddr >>= fun pc =>
        (__FetchInstr pc : SailM (__InstrEnc × BitVec 32))) t = .ok f u := fun t ht => by
      obtain ⟨b0, b1, b2, b3, hcd, -⟩ := (hc t ht.1).code
      exact CT0HundCard.fetchPrefix_ok ht.2 hcd
    have hpmuS : QuietChoicePair (fetchLab (D k)) (PMUEvent PMU_EVENT_INST_SPEC) :=
      quietPair_pmuS (S := fetchLab (D k)) (fun s hs => (hc s hs).off)
        (fun s hs => (hc s hs).user) (fun s hs => (hc s hs).icntr)
        (hqD k hk _ fun s t hs ht => ⟨pmuEvent_keeps_off _ (hc s hs).off ht,
          pmuEvent_edscr _ ht⟩)
    have hspe : QuietChoicePair (fetchLab (D k)) (SPEPreExecution ()) :=
      quietPair_spe (S := fetchLab (D k)) (fun s hs => (hc s hs).off) hagF
        (hqD k hk _ fun s t hs ht => ⟨spePre_keeps_off (hc s hs).off ht,
          spePre_edscr ht⟩)
    have hpmuR : QuietChoicePair (endLab (L (k + 1))) (PMUEvent PMU_EVENT_INST_RETIRED) := by
      refine quietPair_pmuR (S := endLab (L (k + 1))) (fun s hs => hs.1.off)
        (fun s hs => hs.1.user) (fun s hs => hs.1.icntr) ?_
      intro s t hs ht hq
      have hfp := fpKeep_quiet hq.1 hq.2.1 hq.2.2.1 hq.2.2.2
        (pmuEvent_edscr _ ht)
      exact endOf' (endCore_amb hfp (pmuEvent_keeps_off _ hs.1.off ht) hs.1)
    have hdecW : ∀ f, f = ((.__A64 : __InstrEnc), w k) → SPairM eraseValue (D k) (D k)
        (endLab (L (k + 1))) Eq (__DecodeExecute (real := real) f.1 f.2 : SailM Unit)
        (__DecodeExecute (real := real) f.1 f.2) := fun f hf => by
      subst hf
      exact SPairM.mono (fun _ _ h => h) (fun _ _ h => h) (hEE k hk) (fun _ _ h => h) (hdec k hk)
    have okdec : ∀ f u, f = ((.__A64 : __InstrEnc), w k) → (D k).sinv u → ∃ u',
        (__DecodeExecute (real := real) f.1 f.2 : SailM Unit) u = .ok () u' :=
      fun f u hf hu => by subst hf; exact hok k hk u hu
    have hinvQ : ∀ r r', (fetchLab (D k)).lab.inv r →
        Footprint.restore CycleAmbient r r' = r → (fetchLab (D k)).lab.inv r' :=
      fun r r' h hres => by
        show r'.PSTATE.BTYPE = 0#2
        rw [btype_of_agree (agree_of_restoreAmb hres (l := .pstate .BTYPE) (by decide))]; exact h
    have hinvA : ∀ r, (fetchLab (D k)).lab.inv r → (fetchLab (D k)).lab.inv (fetchAddrSet r) :=
      fun r h => by
        show (fetchAddrSet r).PSTATE.BTYPE = 0#2
        rw [btype_frames fetchAddr_frames (by decide) r]; exact h
    have hinvR : ∀ w r, (fetchLab (D k)).lab.inv r → (fetchLab (D k)).lab.inv (midRest w r) :=
      fun w r h => by
        show (midRest w r).PSTATE.BTYPE = 0#2
        rw [btype_frames (midRest_frames w) (by decide) r]; exact h
    have hinvC : ∀ r c, (fetchLab (D k)).lab.inv r → (fetchLab (D k)).lab.inv (condSet c r) :=
      fun r c h => by
        show (condSet c r).PSTATE.BTYPE = 0#2
        rw [btype_frames (cond_frames c) (by decide) r]; exact h
    have hsinvM : ∀ w (u : State) (c : BitVec 4), (D k).sinv u → (D k).sinv (midState w u c) :=
      fun w u c hu => hbookD k hk _ _ hu (CycleRegFrame.bookKeep_midState w u c) (.inr rfl)
    refine ⟨instructionExecute_spair_fetchedW_nuPFokH (F := fetchLab (D k)) (S := D k)
      (E := endLab (L (k + 1))) (q₀ := q0 (D k)) (hpub k hk) (hpubL k hk) (hFD k hk) (hle k hk)
      (fun s hs => hs.1) (P := fun f => f = (.__A64, w k)) (fun f hf => by rw [hf])
      hsinvP₀ hsinvA₀ hF hP (fun s hs => (hc s hs.1).btype) okff okdec hpmuS hspe hpmuR hdecW
      (fun s hs => (hc s hs).edesr) ?_ (fun s hs => (hc s hs).user.aarch64) hinvA
      (fun s hs => (hc s hs).emu) (fun s hs => (hc s hs).off) (fun s hs => (hc s hs).user)
      hinvQ hinvR hinvC hsinvM (fun s hs => hs.1.off) (fun s hs => hs.1.user)
      (fun _ r' _ _ => hLinv k hk r') (fun s hs => hs.2) (fun r _ => hLinv k hk _)
      (fun s t hs hr hn => endOf' (endCore_end (fpKeep_end hr hn) hs.1)), ?_⟩
    · intro r h
      show (IsaWitness.ModelIface.Arch.S3Fetch.pipeReg.set () r).PSTATE.BTYPE = 0#2
      rw [btype_frames pipe_frames (by decide) r]; exact h
    · intro u hu b r
      exact bodyNS_nuPFokH (F := fetchLab (D k)) (S := D k) (E := endLab (L (k + 1)))
        (q₀ := q0 (D k)) (hpub k hk) (hFD k hk) (fun s hs => hs.1)
        (P := fun f => f = (.__A64, w k)) (fun f hf => by rw [hf])
        hsinvP₀ hsinvA₀ hF hP (fun s hs => (hc s hs.1).btype) okff okdec hpmuS hspe hpmuR hdecW
        (fun s hs => (hc s hs).edesr) (fun s hs => (hc s hs).user.aarch64) hinvA
        (fun s hs => (hc s hs).emu) (fun s hs => (hc s hs).off) (fun s hs => (hc s hs).user)
        hinvQ hinvR hinvC hsinvM (fun s hs => hs.1.off) (fun s hs => hs.1.user)
        (fun s hs => hs.2) (fun s hs => (hc s hs.1).btt) hu b r
  refine chain_of_prog (L₀ := fun k => ⟨(fetchLab (D k)).lab, q0 (D k)⟩) (Le := D)
    (Lb := fun k => endLab (L (k + 1))) hle (fun _ _ => rfl) hup hprog
    (fun k hk s hs => (hcore k hk s hs.1).off)
    (fun k hk s hs => ⟨(hcore k hk s hs.1).user, (hcore k hk s hs.1).nmi,
      (hcore k hk s hs.1).quiet⟩)
    (fun k hk s hs => (hcore k hk s hs.1).tme) (fun k hk s hs => (hcore k hk s hs.1).btt)
    (fun k hk s s' h => agree_sub (hpubR k hk) h.1.regs) hsame ?_ ?_ ?_
  · intro k hk s s' h
    obtain ⟨h1, f1, f2⟩ := hsee k hk s s' h
    exact ⟨⟨h1.1.regs, h1.1.choice, h1.1.occ, h1.1.mem, (hcore k hk _ h1.2.1).btype,
      (hcore k hk _ h1.2.2).btype⟩, ⟨h1.2.1, f1⟩, ⟨h1.2.2, f2⟩⟩
  · intro k hk s hs req s0 u hd ht b r
    rw [cycleDraws_run] at hd
    cases hd
    have e := takePending_false_same _ (hcore k hk s hs.1).user (hcore k hk s hs.1).tme ht
    exact (key k hk).2 u (hsame k hk s u hs e.1 e.2.1) b r
  · exact fun k hk => (key k hk).1

end CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CT0T6
