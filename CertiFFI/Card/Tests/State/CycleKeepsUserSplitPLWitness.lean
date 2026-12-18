/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Rules.Release.Export.CensusSteps
public import IsaWitness.Release.Export.FormInventory
public import CertiFFI.Card.Execution.Assumptions.Premises
public import CertiFFI.Card.Rules.Release.Export.CycleKeepsUserSplitPL
public import CertiFFI.Card.Rules.Release.Export.ExcCallOk
public import CertiFFI.Card.Rules.Release.Export.RetryScope357
public import CertiFFI.Card.Tests.State.W11.ReadableStart
public import CertiFFI.Card.Execution.Cycle.Export.Core
public import IsaWitness.Cycle.Export.S3Census
public import IsaWitness.ModelIface.Arch.Export.S3Fetch
/-!
# Non-vacuity of `CycleKeepsUserSplitPL` at the W11 start (M1a P5-6b, Doug D1746, D1772.1 E1)

`witness : CycleKeepsUserSplitPLWitness real fullInventory @LandScopeQ357S @LandScopeQ357S userP
userPcall avoidLocs`, with no hypothesis.

The state is `W11.st`, the readable User start (`readable_start_sat`), with `SEE = -1`, so
`seeReset st = st`. Its code word is `0x91000000` (`ADD X0, X0, #0`). Every form matching it
declares writes outside `avoidLocs` except `PSTATE.EL` (the generic `userLocs`), and calls only
`branchTargetException` (checked by kernel evaluation over the inventory). Each register update
writes within the declared list (`writes_ok`) and is a census update (`fullData_censusFpOK`): in
`s3DataLocs` or avoiding `readyEqLocs ∋ PSTATE.EL`. So no update writes `PSTATE.EL`. The call
kind's frame is sve-c's `excCallOk_bti`, since `userPcall` gives its `ExcCtx` (`excCtx_of`).
- S3 bundle: `readable_start_sat` gives `L1CycleStartPremises357S` and `CfgScope`.
- Scopes: `runScope_of_word357S`, and `retryScope_of_word357S` for the SEE-retry arm.
- Fetch: S4's mapped fetch (`s4_fetchInstr_mapped`), as in `UserActualFetch`.
-/
@[expose] public noncomputable section
open IsaWitness.Release
open IsaWitness.Release.Export.FormInventory
open CertiFFI.Card.Execution.Assumptions
open CertiFFI.Card.Execution.Assumptions.L1CycleStartPremises357S
open CertiFFI.Card.Execution.Assumptions.WordPremises357S
open CertiFFI.Card.Execution.Memory.Translation.Scope357
open CertiFFI.Card.Rules.Release.Export.CycleKeepsUserOk
open CertiFFI.Card.Rules.Release.Export.ExcCallOk
open CertiFFI.Card.Rules.Release.Instruction.Translation.Scope357
open CertiFFI.Card.Rules.Std.Cycle
namespace CertiFFI.Card.Rules.Release.Export.CycleKeepsUserSplitPLWitness
open Sail ArmFull
open IsaWitness.ModelIface.Model
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.UserView
open IsaWitness.Std.Translate IsaWitness.Std.Release
open IsaWitness.Std.Cycle.InstrFrame CertiFFI.Card.Rules.Release.Export.CycleKeepsUserOk
open CertiFFI.Card.Rules.Release.Export.CycleKeepsUserSplitPL
open CertiFFI.Card.Tests.State.W11
open IsaWitness.ModelIface.Arch.S3Fetch
set_option autoImplicit false

local instance : IsaWitness.ModelIface.Step.StepFacts := IsaWitness.Std.SveV1.stepSupplier
local instance : IsaWitness.Cycle.Proof.S3V2Top.Leaves := s3V2Leaves_of_remaining
local instance :
    IsaWitness.Cycle.Proof.S3V2Top.Facts IsaWitness.Release.Export.FormInventory.fullInventory :=
  s3V2Facts_of_remaining IsaWitness.Release.Export.FormInventory.fullInstance rfl

theorem seeReset_st : seeReset st = st := by
  have h : st.regs.bank_Int .SEE = -1 := by decide +kernel
  have e : Register.SEE.set (-1) st.regs = st.regs := by
    simp only [Register.SEE, Regs.ref_Int_set]
    rw [← h, IsaWitness.Std.UserView.LocAlg.regmap_set_self]
  unfold seeReset
  rw [e]

/-- The per-form check at the W11 word: the declared writes avoid `avoidLocs` except
`PSTATE.EL`, and the calls are `branchTargetException` only. -/
def okForm {f : Form} (W : FormWitness f) : Bool :=
  (W.effects.writes.all fun x => avoidLocs.all fun l => l == .pstate .EL || !x.overlaps l) &&
    W.effects.calls.all fun k => decide (k = .branchTargetException)

theorem matching_ok :
    ((allForms.filter (matchesForm · 0x91000000#32)).all fun f =>
      match IsaWitness.Release.Export.FormInventory.fullInventory f with
      | none => true
      | some W => okForm W) = true := by
  decide +kernel

theorem formAvoidsOkPL :
    FormAvoidsOkPL @LandScopeQ357S userPcall IsaWitness.Release.Export.FormInventory.fullInventory
      avoidLocs 0x91000000#32 := by
  intro d hd
  have hf : d.form ∈ allForms.filter (matchesForm · 0x91000000#32) := by
    rcases hd with hd | ⟨see, hd⟩
    · have h := IsaWitness.Cycle.Proof.User.classify_form hd
      exact List.mem_filter.2 ⟨List.mem_of_find?_eq_some h, by simpa using List.find?_some h⟩
    · have h := IsaWitness.Cycle.Proof.User.classifyAbove_form hd
      have hm := List.find?_some h
      simp only [Bool.and_eq_true] at hm
      exact List.mem_filter.2 ⟨List.mem_of_find?_eq_some h, hm.2⟩
  have hc := List.all_eq_true.1 matching_ok d.form hf
  rw [d.inInv] at hc
  simp only [okForm, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, beq_iff_eq,
    Bool.not_eq_true', decide_eq_true_eq] at hc
  refine ⟨fun cs hcs real _ _ x => ?_, fun k hk => ⟨[], .inr ?_, by simp⟩⟩
  · refine IsaWitness.Cycle.Proof.S3V2.CensusFp.ProgSetsSat.imp' ?_
      (IsaWitness.Cycle.Proof.S3V2.CensusFp.ProgSetsSat.and
        (IsaWitness.Cycle.Proof.S3V2.CensusFp.progSetsSat_of_writes
          (d.witness.effects.writes_ok cs hcs real x))
        (census_steps d.inInv real cs hcs x))
    rintro _ fp ⟨hw, hcen⟩ y hy l hl
    rcases hc.1 y (hw y hy) l hl with e | e
    · subst e; exact census_EL hcen y hy
    · exact e
  · rw [hc.2 k hk]
    exact CertiFFI.Card.Rules.Release.Export.ExcCallOk.excCallOk_bti _ _
      fun _ h => CertiFFI.Card.Rules.Release.Export.ExcCallOk.excCtx_of h.2.2.1 h.2.2.2.1 h.2.2.2.2.1

theorem retry_ok :
    ((allForms.filter (matchesForm · 0x91000000#32)).all fun f =>
      (IsaWitness.Release.Export.FormInventory.fullInventory f).isSome) = true := by
  decide +kernel

/-- Every word an S3 run from a structural start reaches meets the word exclusions (as
`UserClassCycle.scope357`). -/
theorem word_of_start {s : State} {c : Translate.Cfg} {acc : AccessDescriptor}
    (start : L1CycleStartPremises357S IsaWitness.Release.Export.FormInventory.fullInventory
      IsaWitness.Release.Export.FormInventory.fullInventory s c acc) :
    ∀ sF sX drawn w, ReachExec s sF sX drawn w → WordOK357S w := by
  have H := CertiFFI.Card.Execution.Proof.l1CycleStart357S_toS3HypFullG start
  rintro f x dr w ⟨b, reach, fetch, -⟩
  have facts : IsaWitness.Cycle.Proof.S3V2Top.Facts
      IsaWitness.Release.Export.FormInventory.fullInventory := inferInstance
  obtain ⟨alts, _⟩ := facts.s3_partFetch _ s c acc H b dr reach
  rcases alts with ⟨alt, mem, pa, a, g, p, f', _, ok, eq, _⟩ | ⟨_, _, _, eq, _⟩
  · rw [eq] at fetch
    cases fetch
    exact start.word.word357 alt mem pa a g p ok
  · rw [eq] at fetch
    contradiction

/-- **M1a non-vacuity.** -/
theorem witness (real : Type) [SailReal real] :
    CycleKeepsUserSplitPLWitness real IsaWitness.Release.Export.FormInventory.fullInventory
      @LandScopeQ357S @LandScopeQ357S userP userPcall avoidLocs := by
  obtain ⟨c, acc, run, good, ls⟩ := fetch
  have start : L1CycleStartPremises357S IsaWitness.Release.Export.FormInventory.fullInventory
      IsaWitness.Release.Export.FormInventory.fullInventory st c acc :=
    ⟨chip, maintained, code good ls, run⟩
  have H := CertiFFI.Card.Execution.Proof.l1CycleStart357S_toS3HypFullG start
  have word (alt : Alt)
      (halt : alt ∈ (translate c (memOf st) (accessOf acc true) st.regs._PC).alts)
      (pa a g p) (hok : alt.outcome = .ok pa a g p) :
      readWordLE (applyUpdate c.ee st.mem alt.update) pa = 0x91000000#32 := by
    obtain ⟨upd, _, _, _, out⟩ := good alt halt
    cases out.symm.trans hok
    rw [upd]; exact readCode
  have wr : WitnessedRetry IsaWitness.Release.Export.FormInventory.fullInventory st c acc := by
    intro alt halt pa a g p hok f0 f _ hab
    rw [word alt halt pa a g p hok] at hab
    have hm := List.find?_some hab
    simp only [Bool.and_eq_true] at hm
    exact List.all_eq_true.1 retry_ok f
      (List.mem_filter.2 ⟨List.mem_of_find?_eq_some hab, hm.2⟩)
  have hword := word_of_start start
  have rs := CertiFFI.Card.Execution.Memory.Translation.Scope357.runScope_of_word357S real _ st H.invCanon hword
  have rt := CertiFFI.Card.Rules.Release.Instruction.Translation.Scope357.retryScope_of_word357S real _ st H.invCanon hword
  haveI := IsaWitness.Export.S3Fetch.facts
  have hal : st.regs._PC.toNat % 4 = 0 := by decide +kernel
  have hIn : InScope st st.regs._PC acc c := by cases H.tr <;> assumption
  have scope0 : FetchScopeF st :=
    ⟨H.ready.el0, H.ready.aarch64, H.hnoIllegal, hal, H.ready.cfg.debugOff.mdscr.1,
      ⟨acc, c, H.hacc, hIn⟩⟩
  have hfa : accessOf acc true = fetchAccess := Facts.ifetchAcc_access H.hacc
  have hlen := Facts.singleAlt c (memOf st) (accessOf acc true) st.regs._PC H.noResidual
  obtain ⟨alt, halt⟩ :
      ∃ alt, (translate c (memOf st) (accessOf acc true) st.regs._PC).alts = [alt] := by
    cases hx : (translate c (memOf st) (accessOf acc true) st.regs._PC).alts with
    | nil => rw [hx] at hlen; cases hlen
    | cons x l =>
      cases l with
      | nil => exact ⟨x, rfl⟩
      | cons y l => rw [hx] at hlen; simp at hlen
  have hmem' : alt ∈ (translate c (memOf st) (accessOf acc true) st.regs._PC).alts := by
    rw [halt]; simp
  obtain ⟨sF, hrun⟩ : ∃ sF, (__FetchInstr st.regs._PC : SailM (__InstrEnc × BitVec 32)) st =
      .ok (.__A64, 0x91000000#32) sF := by
    cases H.tr with
    | mapped inScope mp allOk =>
      obtain ⟨pa, a, g, p, hok, hmmio, -, hbacked⟩ := allOk alt hmem'
      have hokRes : okResult (translate c (memOf st) fetchAccess st.regs._PC) =
          some (pa, alt.update) := by
        rw [← hfa]; unfold okResult; rw [halt]
        rcases alt with ⟨o, u⟩; simp only at hok; subst hok; rfl
      have hw : fetchWord? st st.regs._PC = some (altWord st c alt pa) :=
        Facts.fetchWord_readWordLE st _ c pa alt.update hIn.cfg hal hokRes hmmio hbacked
      obtain ⟨sF, hrun⟩ := Facts.s4_fetchInstr_mapped st scope0 _ hw
      exact ⟨sF, by rw [hrun]; unfold altWord; rw [word alt hmem' pa a g p hok]⟩
    | fault k lvl inScope mp allFault =>
      obtain ⟨-, a', g', p', out⟩ := good alt hmem'
      cases (allFault alt hmem').symm.trans out
  refine ⟨IsaWitness.Release.Export.FormInventory.fullInventory, st, c, acc, 0x91000000#32, sF, ?_⟩
  rw [seeReset_st]
  exact ⟨H, cfgScope, wr, rs, rt, hrun, formAvoidsOkPL,
    ⟨H.ready, cfgScope, by unfold ModelEmulatorOff; decide +kernel⟩,
    by unfold userP; decide +kernel⟩

end CertiFFI.Card.Rules.Release.Export.CycleKeepsUserSplitPLWitness
