module
public import CertiFFI.Card.Rules.Release.Export.CensusSteps
public import CertiFFI.Card.Rules.Release.Export.S3Rebuild
public import IsaWitness.Cycle.Export.InstrFrameCycleSplitPL
public import CertiFFI.Card.Rules.Release.Export.UserMidThisInstr

/-!
# The next cycle's `PSTATE.BTYPE` (card v2, BTI sites)

`EndOfInstructionPost.btypeUpdate` sets `BTYPE` to `BTypeNext` at the end of every non-ERET word.
A word whose program avoids `btLocs` (`BTypeNext`, `__ThisInstr`) leaves `BTypeNext` as at the
cycle start (the prefix does not write it), so the next cycle's `BTYPE` is the start's
`BTypeNext` (`btype_end_splitPL`; at a rebuild `Start`: `next_btype`). With `btypeNextZero` of the
previous cycle end this gives `BTYPE = 0`, hence no BTI fault (`SvebSiteMem.site_bti`).
-/

@[expose] public section
open CertiFFI.Card.Rules.Release.Export.CycleKeepsUserSplitPL
open CertiFFI.Card.Rules.Release.Export.CycleKeepsUserSplitPLWitness
open CertiFFI.Card.Rules.Release.Export.CycleKeepsUserSplitPT
open CertiFFI.Card.Rules.Release.Export.ExcCallOk
open CertiFFI.Card.Rules.Release.Export.S3Rebuild.Start
open CertiFFI.Card.Rules.Release.Export.S3RebuildCfg
open CertiFFI.Card.Rules.Release.Export.UserMidThisInstr
namespace CertiFFI.Card.Rules.Release.Export.SvebM1b
open Sail ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.UserView
open IsaWitness.Std.Cycle.InstrFrame IsaWitness.ModelIface.Model
open CertiFFI.Card.Rules.Release.Export.CycleKeepsUserOk CertiFFI.Card.Rules.Release.Export.CycleKeepsUserSplitPL
open CertiFFI.Card.Rules.Release.Export.CycleKeepsUserSplitPT CertiFFI.Card.Rules.Release.Export.S3RebuildCfg
open CertiFFI.Card.Rules.Release.Export.S3Rebuild
set_option autoImplicit false

/-- What the program must leave alone for the BTYPE carry: the next branch type and the word. -/
def btLocs : List Loc := [.field .BTypeNext, .bBitVec_32 .__ThisInstr]

/-- The top 20 bits that `btypeUpdate` excludes (the ERET family). -/
def eretTop : BitVec 20 := 0b11010110100111110000#20

section Frame
variable {canon : InventoryWitnesses} [hF : IsaWitness.Cycle.Proof.S3V2Top.Facts canon]
  [IsaWitness.Cycle.Proof.S3V2Top.Leaves] [IsaWitness.ModelIface.ModelFacts.ForArch]
  [IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.RestoreAlg.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.RestoreCompose.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.RestoreComposeMono.Facts]
  [IsaWitness.ModelIface.ModelFacts.Model.EndOfDecode.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Debug.Internal.Off.Pmu.Facts]
  [IsaWitness.ModelIface.Step.UserEndFrame.Facts]
  [lr : IsaWitness.ModelIface.ModelFacts.Model.LocFrame.Restore.Facts]
  [hD : IsaWitness.ModelIface.ModelFacts.Base.Draw.Facts]
  [IsaWitness.ModelIface.Arch.S3Fetch.Facts]
  [IsaWitness.ModelIface.ModelFacts.Kit.Memory.Internal.Security.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.Facts.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.PropsWalk.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchWord.Facts]
  [IsaWitness.ModelIface.Step.S3ExecSet.Facts]
  [IsaWitness.ModelIface.Step.S3ExecChain.Facts]
  [IsaWitness.ModelIface.Step.S3MemHelpers.Facts]
  {real : Type} [SailReal real] [SailReal.Laws real] {inv : InventoryWitnesses}
  {s : State} {c : Translate.Cfg} {acc : AccessDescriptor}

/-- **The BTYPE carry.** An in-scope `.instr` cycle whose word is not ERET-family and whose forms
avoid `btLocs` (within `als`) ends with `BTYPE` = the start's `BTypeNext`. -/
theorem btype_end_splitPL {Scall : ∀ {α : Type}, State → Call α → Prop} {Pcall : State → Prop}
    {als : List Loc} (hsub : ∀ l ∈ btLocs, l ∈ als) (hP : PDetermined Pcall als)
    (hS4 : IsaWitness.Std.Cycle.s4_fetchInstr_stmt)
    (H : S3HypFullG canon inv s c acc) (hcs : CfgScope s) (hWR : WitnessedRetry inv s c acc)
    (hRS : S3RunScope real @LandScopeQ357S inv s) (hRSc : S3RunScope real Scall inv s)
    (hRTc : S3RetryScope real Scall inv s)
    (hPX : ∀ sF sX drawn w, ReachExec s sF sX drawn w → Pcall sX)
    {w : BitVec 32} {sF t : State}
    (hfetch : __FetchInstr s.regs._PC s = .ok (.__A64, w) sF)
    (hav : FormAvoidsOkPL Scall Pcall inv als w)
    (hti : ∀ sF sX drawn, ReachExec s sF sX drawn w → Register.__ThisInstr.get sX.regs = w)
    (hw : w.extractLsb' 12 20 ≠ eretTop)
    (hcyc : InstrCycle real inv s t) :
    t.regs.PSTATE.BTYPE = Register.BTypeNext.get s.regs := by
  obtain ⟨hrun, hout, hnoexc, _⟩ := hcyc
  cases hout with
  | exc cls h => exact absurd h (hnoexc cls)
  | instr w' sFetch sX sExec sMid d cs hform hfetch' hexec hmid hend _ =>
    obtain ⟨sF', drawn, hreach⟩ := hexec
    have ew : w' = w := by
      rw [hfetch] at hfetch'
      cases hfetch'
      rfl
    subst ew
    have a1 : Agree [.field .BTypeNext] s.regs sX.regs :=
      reachExec_agree (by decide) hS4 (fetchHyp_of_s3 H) hreach
    have hPX' : Pcall sX := hPX sF' sX drawn w' hreach
    have hti' := hti sF' sX drawn hreach
    obtain ⟨hcsIn, hctx, harm⟩ := hform
    have a2 : Agree als sX.regs sExec.regs := by
      rcases harm with ⟨_, rfl⟩ | ⟨d0, c0, e, hd0, hc0, hctx0, hrun0, hsee, _, _⟩
      · exact agreeL_refl
      · have := formProg_agree_PS (real := real) hP H hc0 (hav d0 (.inl hd0))
          (hRTc sF' sX drawn w' d0 c0 hreach hd0 hc0 hctx0) sX hPX'
          (by rw [hrun0]; exact .inr ⟨e, rfl, hsee⟩)
        rwa [hrun0] at this
    have hdc : classify inv w' = some d ∨ ∃ see, classifyAbove inv see w' = some d := by
      rcases harm with ⟨hd, _⟩ | ⟨_, _, _, _, _, _, _, _, hab, _⟩
      · exact .inl hd
      · exact .inr ⟨_, hab⟩
    have hPx : Pcall sExec := hP sX sExec a2 hPX'
    have hAx := hRSc sF' sX sExec drawn w' d cs hreach ⟨hcsIn, hctx, harm⟩
    have a3 : Agree als sExec.regs sMid.regs := by
      rcases hmid with h | ⟨h, hel⟩
      · have := formProg_agree_PS (real := real) hP H hcsIn (hav d hdc) hAx sExec hPx
          (by rw [h]; trivial)
        rwa [h] at this
      · have := formProg_agree_PS (real := real) hP H hcsIn (hav d hdc) hAx sExec hPx
          (by rw [h]; exact .inl ⟨rfl, hel⟩)
        rwa [h] at this
    have a23 : Agree btLocs sX.regs sMid.regs :=
      agreeL_trans (agree_sub hsub a2) (agree_sub hsub a3)
    have bn1 := congrArg (fun q : Regs => Register.BTypeNext.get q)
      (a1 _ (List.mem_singleton.mpr rfl))
    have bn2 := congrArg (fun q : Regs => Register.BTypeNext.get q)
      (a23 (.field .BTypeNext) (by simp [btLocs]))
    have ti := congrArg (fun q : Regs => Register.__ThisInstr.get q)
      (a23 (.bBitVec_32 .__ThisInstr) (by simp [btLocs]))
    simp [Loc.copy, Register.BTypeNext, Register.__ThisInstr] at bn1 bn2 ti
    have tiM : Register.__ThisInstr.get sMid.regs = w' := by
      have e : Register.__ThisInstr.get sMid.regs = Register.__ThisInstr.get sX.regs := by
        simp only [Register.__ThisInstr, Regs.ref_BitVec_32]
        exact ti.symm
      rw [e]; exact hti'
    rw [hend.btypeUpdate (by rw [tiM]; exact hw)]
    simp only [Register.BTypeNext]
    exact (bn1.trans bn2).symm
end Frame

section Start
variable {real : Type} [SailReal real] [SailReal.Laws real] {inv : InventoryWitnesses}
  {s t : State} {c : Translate.Cfg} {acc : AccessDescriptor} {w : BitVec 32} {sF : State}

/-- Every user cycle ends with `BTypeNext = 0` (`EndOfInstructionPost.btypeNextZero`). -/
theorem next_btypeNext (hcyc : UserCycle real inv s t) :
    Register.BTypeNext.get (seeReset t).regs = 0#2 := by
  obtain ⟨_, hout, hnoexc, _⟩ := hcyc
  cases hout with
  | exc cls h => exact absurd h (hnoexc cls)
  | instr _ _ _ _ sMid _ _ _ _ _ _ hend _ => exact hend.btypeNextZero

/-- **The BTYPE carry at a rebuild `Start`.** One user cycle of a non-ERET word whose forms avoid
`rebuildAvoid ++ btLocs` ends with the next `BTYPE` = the start's `BTypeNext`. -/
theorem next_btype (B : Start real inv s c acc w sF)
    (hav : FormAvoidsOkPL @scallPT userPcall inv (rebuildAvoid ++ btLocs) w)
    (hti : ∀ sF sX drawn, ReachExec (seeReset s) sF sX drawn w →
      Register.__ThisInstr.get sX.regs = w)
    (hw : w.extractLsb' 12 20 ≠ eretTop) (hcyc : UserCycle real inv s t) :
    (seeReset t).regs.PSTATE.BTYPE = Register.BTypeNext.get (seeReset s).regs := by
  haveI := IsaWitness.Std.SveV1.stepSupplier
  haveI := IsaWitness.Release.s3V2Leaves_of_remaining
  haveI : IsaWitness.Cycle.Proof.S3V2Top.Facts IsaWitness.Release.Export.FormInventory.fullInventory :=
    IsaWitness.Release.s3V2Facts_of_remaining IsaWitness.Release.Export.FormInventory.fullInstance rfl
  have h := btype_end_splitPL (t := t) (fun l hl => List.mem_append_right _ hl)
    (fun a b h => userPcall_det a b
      (agree_sub (fun l hl => List.mem_append_left _ (avoidLocs_sub l hl)) h))
    IsaWitness.Export.S4.s4_fetchInstr B.H B.hcs B.hWR B.hRS (runScopePT B.H B.hRS)
    (retryScopePT B.H B.hRT) (userPcall_at_exec IsaWitness.Export.S4.s4_fetchInstr B.H B.hK B.hP)
    B.hfetch hav hti hw hcyc
  exact h

end Start

/-! ### The per-word obligation over any list (generalizes `formAvoidsOkPL_rebuild_of_check`) -/

/-- The declared-writes check of word `w` against `ls` (`PSTATE.EL` excepted: the census covers
it). -/
noncomputable def writesOkL (ls : List Loc) (w : BitVec 32) : Bool :=
  (allForms.filter (matchesForm · w)).all fun f =>
    match IsaWitness.Release.Export.FormInventory.fullInventory f with
    | none => true
    | some W => W.effects.writes.all fun x => ls.all fun l => l == .pstate .EL || !x.overlaps l

theorem form_mem_filter {w : BitVec 32}
    {d : DecodedForm IsaWitness.Release.Export.FormInventory.fullInventory}
    (hd : classify IsaWitness.Release.Export.FormInventory.fullInventory w = some d ∨
      ∃ see, classifyAbove IsaWitness.Release.Export.FormInventory.fullInventory see w = some d) :
    d.form ∈ allForms.filter (matchesForm · w) := by
  rcases hd with hd | ⟨see, hd⟩
  · have h := IsaWitness.Cycle.Proof.User.classify_form hd
    exact List.mem_filter.2 ⟨List.mem_of_find?_eq_some h, by simpa using List.find?_some h⟩
  · have h := IsaWitness.Cycle.Proof.User.classifyAbove_form hd
    have hm := List.find?_some h
    simp only [Bool.and_eq_true] at hm
    exact List.mem_filter.2 ⟨List.mem_of_find?_eq_some h, hm.2⟩

/-- `formAvoidsOkPL_rebuild_of_check` over any list `ls`. -/
theorem formAvoidsOkPL_of_checkL {ls : List Loc} {w : BitVec 32} (hw : writesOkL ls w = true)
    (hcalls : ∀ d : DecodedForm IsaWitness.Release.Export.FormInventory.fullInventory,
      (classify IsaWitness.Release.Export.FormInventory.fullInventory w = some d ∨
        ∃ see, classifyAbove IsaWitness.Release.Export.FormInventory.fullInventory see w = some d) →
      ∀ k ∈ d.witness.effects.calls, ∃ ws, (CallFrames k ws ∨ CallOkUnder @scallPT userPcall k ws)
        ∧ ∀ y ∈ ws, ∀ l ∈ ls, y.overlaps l = false) :
    FormAvoidsOkPL @scallPT userPcall IsaWitness.Release.Export.FormInventory.fullInventory ls w := by
  intro d hd
  have hc := List.all_eq_true.1 hw d.form (form_mem_filter hd)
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

/-- `calls_of_bti` over any list (the BTI call frames nothing: `ws = []`). -/
theorem calls_of_btiL {ls : List Loc} {w : BitVec 32}
    (hb : ((allForms.filter (matchesForm · w)).all fun f =>
      match IsaWitness.Release.Export.FormInventory.fullInventory f with
      | none => true
      | some W => W.effects.calls.all fun k => decide (k = .branchTargetException)) = true) :
    ∀ d : DecodedForm IsaWitness.Release.Export.FormInventory.fullInventory,
      (classify IsaWitness.Release.Export.FormInventory.fullInventory w = some d ∨
        ∃ see, classifyAbove IsaWitness.Release.Export.FormInventory.fullInventory see w = some d) →
      ∀ k ∈ d.witness.effects.calls, ∃ ws, (CallFrames k ws ∨ CallOkUnder @scallPT userPcall k ws)
        ∧ ∀ y ∈ ws, ∀ l ∈ ls, y.overlaps l = false := by
  intro d hd k hk
  have hc := List.all_eq_true.1 hb d.form (form_mem_filter hd)
  rw [d.inInv] at hc
  simp only [List.all_eq_true, decide_eq_true_eq] at hc
  rw [hc k hk]
  exact ⟨[], .inr (callOkUnder_scallPT (hk_exc rfl)
    (CertiFFI.Card.Rules.Release.Export.ExcCallOk.excCallOk_bti _ _
      fun _ h => CertiFFI.Card.Rules.Release.Export.ExcCallOk.excCtx_of h.2.2.1 h.2.2.2.1 h.2.2.2.2.1)),
    by simp⟩

/-- The obligation over `ls ++ ls'` gives it over `ls`. -/
theorem formAvoidsOkPL_append_left {S : ∀ {α : Type}, State → Call α → Prop} {P : State → Prop}
    {inv : InventoryWitnesses} {ls ls' : List Loc} {w : BitVec 32}
    (h : FormAvoidsOkPL S P inv (ls ++ ls') w) : FormAvoidsOkPL S P inv ls w := by
  intro d hd
  obtain ⟨h1, h2⟩ := h d hd
  refine ⟨fun cs hcs real _ _ x => IsaWitness.Cycle.Proof.S3V2.CensusFp.ProgSetsSat.imp'
    (fun _ fp hfp y hy l hl => hfp y hy l (List.mem_append_left _ hl)) (h1 cs hcs real x),
    fun k hk => ?_⟩
  obtain ⟨ws, hws, hav⟩ := h2 k hk
  exact ⟨ws, hws, fun y hy l hl => hav y hy l (List.mem_append_left _ hl)⟩

/-- **Non-vacuity**: the card's ALU word `ORN X12, X8, X9` (`0xaa29010c`) meets the BTYPE
carry's obligation. -/
theorem formAvoidsOkPL_bt_orn :
    FormAvoidsOkPL @scallPT userPcall IsaWitness.Release.Export.FormInventory.fullInventory
      (rebuildAvoid ++ btLocs) 0xaa29010c#32 :=
  formAvoidsOkPL_of_checkL (by decide +kernel) (calls_of_btiL (by decide +kernel))

/-- **`hti` discharged**: under the S3 bundle, every reach state has the fetched word in
`__ThisInstr` (the fetch leaves `CycleExecReady`; `userMid_thisInstr`). -/
theorem hti_of_s3 [IsaWitness.ModelIface.Step.StepFacts] [IsaWitness.ModelIface.ModelFacts.ForArch]
    [IsaWitness.ModelIface.Arch.S3Fetch.Facts]
    [IsaWitness.ModelIface.ModelFacts.Kit.Memory.Internal.Security.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.Facts.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.PropsWalk.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchWord.Facts]
    [IsaWitness.ModelIface.Step.S3ExecSet.Facts] [IsaWitness.ModelIface.Step.S3ExecChain.Facts]
    [IsaWitness.ModelIface.Step.S3MemHelpers.Facts]
    (hS4 : IsaWitness.Std.Cycle.s4_fetchInstr_stmt) {canon inv : InventoryWitnesses} {s : State}
    {c : Translate.Cfg} {acc : AccessDescriptor} (H : S3HypFullG canon inv s c acc)
    (w : BitVec 32) :
    ∀ sF sX drawn, ReachExec s sF sX drawn w → Register.__ThisInstr.get sX.regs = w := by
  rintro f x dr ⟨z, rf, fetch, mid⟩
  have F : IsaWitness.ModelIface.Arch.S3Fetch.Facts := inferInstance
  obtain ⟨-, cf, -⟩ := IsaWitness.Std.Cycle.Proof.S3V2.fetchInstr_ok_facts_v2
    IsaWitness.Export.C2.cfgAtControlLocal F.singleAlt hS4 H rf fetch
  exact CertiFFI.Card.Rules.Release.Export.UserMidThisInstr.userMid_thisInstr f .__A64 w cf mid

section StartS3
variable {real : Type} [SailReal real] [SailReal.Laws real] {inv : InventoryWitnesses}
  {s t : State} {c : Translate.Cfg} {acc : AccessDescriptor} {w : BitVec 32} {sF : State}

/-- `next_btype` with `hti` discharged (`hti_of_s3`). -/
theorem next_btype_s3 (B : Start real inv s c acc w sF)
    (hav : FormAvoidsOkPL @scallPT userPcall inv (rebuildAvoid ++ btLocs) w)
    (hw : w.extractLsb' 12 20 ≠ eretTop) (hcyc : UserCycle real inv s t) :
    (seeReset t).regs.PSTATE.BTYPE = Register.BTypeNext.get (seeReset s).regs := by
  haveI := IsaWitness.Std.SveV1.stepSupplier
  exact next_btype B hav (hti_of_s3 IsaWitness.Export.S4.s4_fetchInstr B.H w) hw hcyc

end StartS3


end CertiFFI.Card.Rules.Release.Export.SvebM1b
