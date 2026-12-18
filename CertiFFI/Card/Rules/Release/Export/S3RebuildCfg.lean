/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Rules.Release.Export.CensusSteps
public import CertiFFI.Card.Rules.Release.Export.CycleKeepsUserSplitPT
public import IsaWitness.ModelIface.Step.Export.C2
/-!
# S3Rebuild R1: the configuration premises across a user cycle (Doug D1746, boss 07:29Z)

`rebuildLocs := cfgLocs ++ midLocs ++ [PSTATE.EL] ++ extraLocs`, with `extraLocs :=
translationControlLocs ++ [CPTR_EL3, PSTATE.SS, PSTATE.IL]`. It is disjoint from the reach and
end footprints (`rebuildLocs_reach`, `rebuildLocs_end`, by kernel-decided checks) and lies in
`rebuildAvoid := avoidLocs ++ extraLocs`. So `cycle_agree_splitPL` frames it across a user cycle
under the card's `FormAvoidsOkPL @scallPT userPcall inv rebuildAvoid w` (`rebuild_agree`). That is
the card's own obligation at a longer list, and it also gives the M1a hypothesis
(`formAvoidsOkPL_locs_anti`). Option (A), agreed with reviewer-2 and sve-byte.

The configuration fields then move by transport lemmas from `Agree` on explicit lists:
- `CfgCarry` (sync/int configuration, non-secure, GCS/PIE/ESM gates, LS64/MTE features, PMU user
  access, LSE2/MTE2): `cfgCarry_of_agree`;
- `cfgAt` at every `va`: C2a `cfgAtControlLocal` (`cfgAt_of_agree`);
- `AlignmentEnforced`: `alignmentEnforced_of_regime` at the common configuration's regime, with
  `SCTLR_EL1/EL2 ∈ translationControlLocs` (`noAlignCheck_of_agree`);
- `PSTATE.SS`, `PSTATE.IL`: `pstate_SS_of_agree`, `pstate_IL_of_agree`.

Discharge per word: `formAvoidsOkPL_rebuild_of_check` (kernel-decided `writesOkR w` plus the
calls half; `calls_of_bti` when every call is BTI). Non-vacuity: `formAvoidsOkPL_rebuild_W11`.
Read-set evidence by name: `mdscr_mem_cfgLocs`, `hcr_mem_tc`, `sctlr1_mem_tc`, `sctlr2_mem_tc`,
`el_mem_tc`.
NOT covered here (separate OPEN items): `BttNotReset` (R2, from S3's end facts), and
`DataMemoryBacked`'s walk/page/table clauses (R3, memory).
-/
@[expose] public noncomputable section
open CertiFFI.Card.Rules.Release.Export.CycleKeepsUser
open CertiFFI.Card.Rules.Release.Export.CycleKeepsUserOk
open CertiFFI.Card.Rules.Release.Export.CycleKeepsUserSplitPL
open CertiFFI.Card.Rules.Release.Export.CycleKeepsUserSplitPLWitness
open CertiFFI.Card.Rules.Release.Export.CycleKeepsUserSplitPT
open CertiFFI.Card.Rules.Release.Export.ExcCallOk
namespace CertiFFI.Card.Rules.Release.Export.S3RebuildCfg
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.ModelIface.Model
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.UserView
open IsaWitness.Std.Regime IsaWitness.Std.Cycle.InstrFrame IsaWitness.Release
open CertiFFI.Card.Rules.Release.Export.CycleKeepsUser CertiFFI.Card.Rules.Release.Export.CycleKeepsUserOk
open CertiFFI.Card.Rules.Release.Export.CycleKeepsUserSplitPL CertiFFI.Card.Rules.Release.Export.CycleKeepsUserSplitPT
open IsaWitness.ModelIface.Step.S3ExecChain (userMidFp)
set_option autoImplicit false

/-- The configuration list of M1a's cycle frame. -/
def rLocs : List Loc := cfgLocs ++ midLocs ++ [.pstate .EL]

/-- The locations the rebuild adds: translation control, `CPTR_EL3`, `PSTATE.SS`, `PSTATE.IL`. -/
def extraLocs : List Loc :=
  ArchFacts.translationControlLocs ++ [.bBitVec_64 .CPTR_EL3, .pstate .SS, .pstate .IL]

/-- The rebuild's cycle frame list. -/
def rebuildLocs : List Loc := rLocs ++ extraLocs

/-- The rebuild's program frame list (the card's `FormAvoidsOkPL` list). -/
def rebuildAvoid : List Loc := avoidLocs ++ extraLocs

theorem forall_append {P : Loc → Prop} {a b : List Loc} (ha : ∀ l ∈ a, P l)
    (hb : ∀ l ∈ b, P l) : ∀ l ∈ a ++ b, P l := by
  intro l hl
  rcases List.mem_append.1 hl with h | h
  · exact ha l h
  · exact hb l h

theorem disjoint_of_check {ls fp : List Loc}
    (h : (fp.all fun x => ls.all fun l => !x.overlaps l) = true) :
    ∀ l ∈ ls, ∀ x ∈ fp, x.overlaps l = false := by
  intro l hl x hx
  simpa only [Bool.not_eq_true'] using List.all_eq_true.mp (List.all_eq_true.mp h x hx) l hl

theorem rLocs_reach : ∀ l ∈ rLocs, ∀ x ∈ prefixFp ++ fetchFp ++ userMidFp,
    x.overlaps l = false :=
  disjoint_of_check (by decide +kernel)

theorem rLocs_end : ∀ l ∈ rLocs, ∀ x ∈ endFp, x.overlaps l = false :=
  disjoint_of_check (by decide +kernel)

theorem extraLocs_reach : ∀ l ∈ extraLocs, ∀ x ∈ prefixFp ++ fetchFp ++ userMidFp,
    x.overlaps l = false :=
  disjoint_of_check (by decide +kernel)

theorem extraLocs_end : ∀ l ∈ extraLocs, ∀ x ∈ endFp, x.overlaps l = false :=
  disjoint_of_check (by decide +kernel)

theorem rebuildLocs_reach : ∀ l ∈ rebuildLocs, ∀ x ∈ prefixFp ++ fetchFp ++ userMidFp,
    x.overlaps l = false :=
  forall_append rLocs_reach extraLocs_reach

theorem rebuildLocs_end : ∀ l ∈ rebuildLocs, ∀ x ∈ endFp, x.overlaps l = false :=
  forall_append rLocs_end extraLocs_end

theorem rLocs_avoid : ∀ l ∈ rLocs, l ∈ avoidLocs := by decide +kernel

theorem avoidLocs_sub : ∀ l ∈ avoidLocs, l ∈ rebuildAvoid :=
  fun _ hl => List.mem_append_left _ hl

theorem rebuildLocs_sub : ∀ l ∈ rebuildLocs, l ∈ rebuildAvoid :=
  forall_append (fun l hl => avoidLocs_sub l (rLocs_avoid l hl))
    (fun _ hl => List.mem_append_right _ hl)

theorem rLocs_sub : ∀ l ∈ rLocs, l ∈ rebuildLocs := fun _ hl => List.mem_append_left _ hl

theorem extra_sub : ∀ l ∈ extraLocs, l ∈ rebuildLocs := fun _ hl => List.mem_append_right _ hl

theorem tc_sub : ∀ l ∈ ArchFacts.translationControlLocs, l ∈ rebuildLocs :=
  fun _ hl => extra_sub _ (List.mem_append_left _ hl)

/-- `FormAvoidsOkPL` is antitone in the location list: the card discharges it once, at
`rebuildAvoid`, for both M1a and the rebuild. -/
theorem formAvoidsOkPL_locs_anti {S : ∀ {α : Type}, State → Call α → Prop}
    {P : State → Prop} {inv : InventoryWitnesses} {ls ls' : List Loc} {w : BitVec 32}
    (hsub : ∀ l ∈ ls, l ∈ ls')
    (h : FormAvoidsOkPL S P inv ls' w) : FormAvoidsOkPL S P inv ls w := by
  intro d hd
  obtain ⟨hw, hc⟩ := h d hd
  refine ⟨fun cs hcs real _ _ x =>
    IsaWitness.Cycle.Proof.S3V2.CensusFp.ProgSetsSat.imp' ?_ (hw cs hcs real x), fun k hk => ?_⟩
  · exact fun _ _ h y hy l hl => h y hy l (hsub l hl)
  · obtain ⟨ws, hf, hws⟩ := hc k hk
    exact ⟨ws, hf, fun y hy l hl => hws y hy l (hsub l hl)⟩

/-- The `S3HypG` configuration fields that `rLocs` determines (with `CPTR_EL3` for `esm`). -/
structure CfgCarry (s : State) : Prop where
  syncCfg : CycleSynchronousEntryConfig s.regs
  intCfg : CycleInterruptEntryConfig s.regs
  nonSecure : NonSecureCycle s.regs
  gcsEnRes0 : featureAt s.regs .FEAT_GCS = false →
    _get_SCR_EL3_Type_GCSEn (Register.SCR_EL3.get s.regs) = 0#1
  ls64Dep : featureAt s.regs .FEAT_LS64_V = true ∨ featureAt s.regs .FEAT_LS64_ACCDATA = true →
    featureAt s.regs .FEAT_LS64 = true
  noMteStoreOnly : featureAt s.regs .FEAT_MTE_STORE_ONLY = false
  mte4PAuth2 : featureAt s.regs .FEAT_MTE4 = true → featureAt s.regs .FEAT_PAuth2 = true
  pien : featureAt s.regs .FEAT_S1PIE = false → featureAt s.regs .FEAT_S1POE = false →
    _get_SCR_EL3_Type_PIEn (Register.SCR_EL3.get s.regs) = 0#1
  esm : featureAt s.regs .FEAT_SME = false →
    _get_CPTR_EL3_Type_ESM (Register.CPTR_EL3.get s.regs) = 0#1
  pmuUserOff : PerfUserAccessOff s
  lse2 : featureAt s.regs .FEAT_LSE2 = true
  noMTE2 : featureAt s.regs .FEAT_MTE2 = false

theorem cfgCarry_of_agree {a b : State} (h' : Agree rebuildLocs a.regs b.regs)
    (hc : CfgCarry a) : CfgCarry b := by
  have h : Agree rLocs a.regs b.regs := agree_sub rLocs_sub h'
  have eC : Register.CPTR_EL3.get a.regs = Register.CPTR_EL3.get b.regs :=
    agree_b64' h' .CPTR_EL3 (extra_sub (.bBitVec_64 .CPTR_EL3) (by simp [extraLocs]))
  have eF := featureAt_of_agree h (by decide)
  have hM : Agree midLocs a.regs b.regs := agree_sub (by decide) h
  have eS : Register.SCR_EL3.get a.regs = Register.SCR_EL3.get b.regs :=
    agree_b64' h .SCR_EL3 (by decide)
  have eP : Register.PMUSERENR_EL0.get a.regs = Register.PMUSERENR_EL0.get b.regs :=
    agree_b64' h .PMUSERENR_EL0 (by decide)
  obtain ⟨hsync, ⟨⟨l1, l2, l3, l4, l5, l6, l7, l8, l9⟩, n1, n2, n3⟩, hNS, hg, hl, hm, hm4,
    hp, hesm, hpmu, hlse, hmte⟩ := hc
  refine ⟨syncCfg_of_agree h (by decide) (by decide) (by decide) hsync,
    ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      params_of_agree h (by decide) (by decide) (by decide) l9⟩,
      ?_, ?_, ?_⟩, nonSecure_of_agree hM hNS, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first
    | (rw [← eF]; assumption)
    | (unfold noAArch32Above at *; simp only [← eF]; assumption)
    | (intro x; rw [← eS]; exact hg (by rw [eF]; exact x))
    | (intro x; rw [← eF]; exact hl (by simpa only [eF] using x))
    | (intro x; rw [← eF]; exact hm4 (by rw [eF]; exact x))
    | (intro x y; rw [← eS]; exact hp (by rw [eF]; exact x) (by rw [eF]; exact y))
    | (unfold PerfUserAccessOff at *; rw [← eP]; exact hpmu)
    | (intro x; rw [← eC]; exact hesm (by rw [eF]; exact x))

theorem cfgCarry_of_hyp {canon inv : InventoryWitnesses} {s : State} {c : Translate.Cfg}
    {acc : AccessDescriptor} (H : S3HypFullG canon inv s c acc) : CfgCarry s :=
  ⟨H.syncCfg, H.intCfg, H.nonSecure, H.gcsEnRes0, H.ls64Dep, H.noMteStoreOnly, H.mte4PAuth2,
    H.el3SysTrapRes0.2, H.el3SysTrapRes0.1, H.pmuUserOff, H.memCfg.lse2, H.memCfg.noMTE2⟩

theorem pstate_SS_of_agree {r r' : Regs} (h : Agree rebuildLocs r r') :
    r.PSTATE.SS = r'.PSTATE.SS := by
  have := congrArg (fun q : Regs => q.PSTATE.SS)
    (h _ (extra_sub (.pstate .SS) (by simp [extraLocs])))
  simpa [Loc.copy, PField.set, PField.get] using this

theorem pstate_IL_of_agree {r r' : Regs} (h : Agree rebuildLocs r r') :
    r.PSTATE.IL = r'.PSTATE.IL := by
  have := congrArg (fun q : Regs => q.PSTATE.IL)
    (h _ (extra_sub (.pstate .IL) (by simp [extraLocs])))
  simpa [Loc.copy, PField.set, PField.get] using this

theorem pstate_EL_of_agree {r r' : Regs} (h : Agree rebuildLocs r r') :
    r.PSTATE.EL = r'.PSTATE.EL := by
  have := congrArg (fun q : Regs => q.PSTATE.EL) (h _ (rLocs_sub (.pstate .EL) (by simp [rLocs])))
  simpa [Loc.copy, PField.set, PField.get] using this

/-- C2a: the translation configuration at every `va` moves with `rebuildLocs`. -/
theorem cfgAt_of_agree [IsaWitness.ModelIface.Step.StepFacts] {a b : State}
    (h : Agree rebuildLocs a.regs b.regs) (va : BitVec 64) :
    Translate.cfgAt b va = Translate.cfgAt a va :=
  IsaWitness.Export.C2.cfgAtControlLocal a b va (agree_sub tc_sub h)

/-- `AlignmentEnforced` moves with `rebuildLocs` at EL0 (the regime of the common configuration
at any `va` with a configuration, e.g. the PC from `InScope`, and `SCTLR_EL1`/`SCTLR_EL2` in
`translationControlLocs`). -/
theorem noAlignCheck_of_agree
    [hTF : IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.Facts.Facts]
    [hMH : IsaWitness.ModelIface.Step.S3MemHelpers.Facts] [IsaWitness.ModelIface.Step.StepFacts]
    {a b : State}
    (h : Agree rebuildLocs a.regs b.regs) (hEL : a.regs.PSTATE.EL = 0#2)
    (h32 : noAArch32Above a.regs) (hcfg : ∃ va, (Translate.cfgAt a va).isSome)
    (hal : Translate.runVal (AlignmentEnforced ()) a = some false) :
    Translate.runVal (AlignmentEnforced ()) b = some false := by
  obtain ⟨va, hva⟩ := hcfg
  obtain ⟨c, hc⟩ := Option.isSome_iff_exists.1 hva
  have hcb : Translate.cfgAt b va = some c := (cfgAt_of_agree h _).trans hc
  obtain ⟨_, fa⟩ := hTF.cfgAt_facts hc
  obtain ⟨_, fb⟩ := hTF.cfgAt_facts hcb
  have eF := featureAt_of_agree h (rLocs_sub (.field .FeatureImpl) (by simp [rLocs, cfgLocs]))
  have hELb : b.regs.PSTATE.EL = 0#2 := (pstate_EL_of_agree h).symm.trans hEL
  have h32b : noAArch32Above b.regs := by
    unfold noAArch32Above at h32 ⊢; simp only [← eF]; exact h32
  have e1 : Register.SCTLR_EL1.get a.regs = Register.SCTLR_EL1.get b.regs :=
    agree_b64' h .SCTLR_EL1 (tc_sub _ (by decide +kernel))
  have e2 : Register.SCTLR_EL2.get a.regs = Register.SCTLR_EL2.get b.regs :=
    agree_b64' h .SCTLR_EL2 (tc_sub _ (by decide +kernel))
  rw [hMH.alignmentEnforced_of_regime hELb h32b fb.v1 fb.regime, ← e1, ← e2,
    ← hMH.alignmentEnforced_of_regime hEL h32 fa.v1 fa.regime]
  exact hal

section Main
variable [IsaWitness.ModelIface.ModelFacts.Model.LocFrame.Restore.Facts]

/-- **R1.** The rebuild frame across a user cycle, from the card's `FormAvoidsOkPL` at
`rebuildAvoid`. Card authors: `PSTATE.EL ∈ translationControlLocs` (`el_mem_tc`) and data forms'
declared writes over-approximate with `PSTATE.EL`, so discharge per word with
`formAvoidsOkPL_rebuild_of_check`, which covers EL by the census per step (the E1 route). -/
theorem rebuild_agree {canon : InventoryWitnesses}
    [hF : IsaWitness.Cycle.Proof.S3V2Top.Facts canon]
    [IsaWitness.Cycle.Proof.S3V2Top.Leaves] [IsaWitness.ModelIface.ModelFacts.ForArch]
    [IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.RestoreAlg.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.RestoreCompose.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.RestoreComposeMono.Facts]
    [IsaWitness.ModelIface.ModelFacts.Model.EndOfDecode.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Debug.Internal.Off.Pmu.Facts]
    [IsaWitness.ModelIface.Step.UserEndFrame.Facts]
    [IsaWitness.ModelIface.ModelFacts.Base.Draw.Facts]
    [IsaWitness.ModelIface.Arch.S3Fetch.Facts]
    [IsaWitness.ModelIface.ModelFacts.Kit.Memory.Internal.Security.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.Facts.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.PropsWalk.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchWord.Facts]
    [IsaWitness.ModelIface.Step.S3ExecSet.Facts]
    [IsaWitness.ModelIface.Step.S3ExecChain.Facts]
    [IsaWitness.ModelIface.Step.S3MemHelpers.Facts] [IsaWitness.ModelIface.Step.StepFacts]
    (hS4 : IsaWitness.Std.Cycle.s4_fetchInstr_stmt)
    {real : Type} [SailReal real] [SailReal.Laws real] {inv : InventoryWitnesses} {s : State}
    {c : Translate.Cfg} {acc : AccessDescriptor} {t : State} {w : BitVec 32} {sF : State}
    (H : S3HypFullG canon inv s c acc) (hcs : CfgScope s) (hWR : WitnessedRetry inv s c acc)
    (hRS : S3RunScope real @LandScopeQ357S inv s) (hRSc : S3RunScope real @scallPT inv s)
    (hRTc : S3RetryScope real @scallPT inv s)
    (hfetch : __FetchInstr s.regs._PC s = .ok (.__A64, w) sF)
    (hav : FormAvoidsOkPL @scallPT userPcall inv rebuildAvoid w) (hK : CycleReadyKept s)
    (hP : userP s) (hcyc : InstrCycle real inv s t) : Agree rebuildLocs s.regs t.regs :=
  cycle_agree_splitPL rebuildLocs_reach rebuildLocs_end rebuildLocs_sub
    (fun a b h => userPcall_det a b (agree_sub avoidLocs_sub h)) hS4 H hcs hWR hRS hRSc hRTc
    (userPcall_at_exec hS4 H hK hP) hfetch hav hcyc

end Main

/-! ### Citable membership facts (the read-set evidence) -/

theorem mdscr_mem_cfgLocs : Loc.bBitVec_64 .MDSCR_EL1 ∈ cfgLocs := by simp [cfgLocs]
theorem hcr_mem_tc : Loc.bBitVec_64 .HCR_EL2 ∈ ArchFacts.translationControlLocs := by
  simp [ArchFacts.translationControlLocs]
theorem sctlr1_mem_tc : Loc.bBitVec_64 .SCTLR_EL1 ∈ ArchFacts.translationControlLocs := by
  simp [ArchFacts.translationControlLocs]
theorem sctlr2_mem_tc : Loc.bBitVec_64 .SCTLR_EL2 ∈ ArchFacts.translationControlLocs := by
  simp [ArchFacts.translationControlLocs]
/-- `PSTATE.EL` is translation control, so data forms' declared writes (which over-approximate
with `PSTATE.EL`) meet `rebuildAvoid` only there; the census covers it (E1). -/
theorem el_mem_tc : Loc.pstate .EL ∈ ArchFacts.translationControlLocs := by
  simp [ArchFacts.translationControlLocs]

/-! ### Discharging the rebuild obligation per word -/

/-- The per-word Bool check: every matching form's declared writes avoid `rebuildAvoid`, except
at `PSTATE.EL` (which the census covers). -/
def writesOkR (w : BitVec 32) : Bool :=
  (allForms.filter (matchesForm · w)).all fun f =>
    match IsaWitness.Release.Export.FormInventory.fullInventory f with
    | none => true
    | some W => W.effects.writes.all fun x =>
        rebuildAvoid.all fun l => l == .pstate .EL || !x.overlaps l

/-- The rebuild obligation from the per-word writes check (`decide +kernel` at a concrete word)
and the calls half (per call kind: `bti` by `callOkUnder_scallPT`, `gcsPop`/`gcsPush` with
`ws = []`, memory calls OPEN (b)). -/
theorem formAvoidsOkPL_rebuild_of_check {w : BitVec 32} (hw : writesOkR w = true)
    (hcalls : ∀ d : DecodedForm IsaWitness.Release.Export.FormInventory.fullInventory,
      (classify IsaWitness.Release.Export.FormInventory.fullInventory w = some d ∨
        ∃ see, classifyAbove IsaWitness.Release.Export.FormInventory.fullInventory see w = some d) →
      ∀ k ∈ d.witness.effects.calls, ∃ ws, (CallFrames k ws ∨ CallOkUnder @scallPT userPcall k ws)
        ∧ ∀ y ∈ ws, ∀ l ∈ rebuildAvoid, y.overlaps l = false) :
    FormAvoidsOkPL @scallPT userPcall IsaWitness.Release.Export.FormInventory.fullInventory
      rebuildAvoid w := by
  intro d hd
  have hf : d.form ∈ allForms.filter (matchesForm · w) := by
    rcases hd with hd | ⟨see, hd⟩
    · have h := IsaWitness.Cycle.Proof.User.classify_form hd
      exact List.mem_filter.2 ⟨List.mem_of_find?_eq_some h, by simpa using List.find?_some h⟩
    · have h := IsaWitness.Cycle.Proof.User.classifyAbove_form hd
      have hm := List.find?_some h
      simp only [Bool.and_eq_true] at hm
      exact List.mem_filter.2 ⟨List.mem_of_find?_eq_some h, hm.2⟩
  have hc := List.all_eq_true.1 hw d.form hf
  rw [d.inInv] at hc
  simp only [List.all_eq_true, Bool.or_eq_true, beq_iff_eq, Bool.not_eq_true'] at hc
  refine ⟨fun cs hcs real _ _ x => ?_, hcalls d hd⟩
  refine IsaWitness.Cycle.Proof.S3V2.CensusFp.ProgSetsSat.imp' ?_
    (IsaWitness.Cycle.Proof.S3V2.CensusFp.ProgSetsSat.and
      (IsaWitness.Cycle.Proof.S3V2.CensusFp.progSetsSat_of_writes
        (d.witness.effects.writes_ok cs hcs real x))
      (CertiFFI.Card.Rules.Release.Export.CycleKeepsUserSplitPLWitness.census_steps d.inInv real cs hcs x))
  rintro _ fp ⟨hw, hcen⟩ y hy l hl
  rcases hc y (hw y hy) l hl with e | e
  · subst e; exact CertiFFI.Card.Rules.Release.Export.CycleKeepsUserSplitPLWitness.census_EL hcen y hy
  · exact e

/-- The calls half when every call is `branchTargetException`. -/
theorem calls_of_bti {w : BitVec 32}
    (hb : ((allForms.filter (matchesForm · w)).all fun f =>
      match IsaWitness.Release.Export.FormInventory.fullInventory f with
      | none => true
      | some W => W.effects.calls.all fun k => decide (k = .branchTargetException)) = true) :
    ∀ d : DecodedForm IsaWitness.Release.Export.FormInventory.fullInventory,
      (classify IsaWitness.Release.Export.FormInventory.fullInventory w = some d ∨
        ∃ see, classifyAbove IsaWitness.Release.Export.FormInventory.fullInventory see w = some d) →
      ∀ k ∈ d.witness.effects.calls, ∃ ws, (CallFrames k ws ∨ CallOkUnder @scallPT userPcall k ws)
        ∧ ∀ y ∈ ws, ∀ l ∈ rebuildAvoid, y.overlaps l = false := by
  intro d hd k hk
  have hf : d.form ∈ allForms.filter (matchesForm · w) := by
    rcases hd with hd | ⟨see, hd⟩
    · have h := IsaWitness.Cycle.Proof.User.classify_form hd
      exact List.mem_filter.2 ⟨List.mem_of_find?_eq_some h, by simpa using List.find?_some h⟩
    · have h := IsaWitness.Cycle.Proof.User.classifyAbove_form hd
      have hm := List.find?_some h
      simp only [Bool.and_eq_true] at hm
      exact List.mem_filter.2 ⟨List.mem_of_find?_eq_some h, hm.2⟩
  have hc := List.all_eq_true.1 hb d.form hf
  rw [d.inInv] at hc
  simp only [List.all_eq_true, decide_eq_true_eq] at hc
  rw [hc k hk]
  exact ⟨[], .inr (callOkUnder_scallPT (hk_exc rfl)
    (CertiFFI.Card.Rules.Release.Export.ExcCallOk.excCallOk_bti _ _
      fun _ h => CertiFFI.Card.Rules.Release.Export.ExcCallOk.excCtx_of h.2.2.1 h.2.2.2.1 h.2.2.2.2.1)),
    by simp⟩

/-- **Non-vacuity**: the W11 word (`ADD X0, X0, #0`) meets the rebuild obligation. -/
theorem formAvoidsOkPL_rebuild_W11 :
    FormAvoidsOkPL @scallPT userPcall IsaWitness.Release.Export.FormInventory.fullInventory
      rebuildAvoid 0x91000000#32 :=
  formAvoidsOkPL_rebuild_of_check (by decide +kernel) (calls_of_bti (by decide +kernel))

end CertiFFI.Card.Rules.Release.Export.S3RebuildCfg
