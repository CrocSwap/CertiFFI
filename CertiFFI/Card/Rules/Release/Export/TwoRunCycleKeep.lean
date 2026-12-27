/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Rules.Release.Export.TwoRunCycleKeepDefs
public import CertiFFI.Card.Rules.Release.Export.S3Rebuild
public import CertiFFI.Card.Rules.Release.Export.CardJoinKit
public import IsaWitness.ModelIface.Step.Export.InterruptView
public import IsaWitness.ModelIface.Step.Export.S3ExecChain
/-!
# CertiFFI.Card.Rules.Release.Export.TwoRunCycleKeep

Generic frame facts across one S3 user cycle (`Start … w`, `UserCycle`), for card proofs that keep a
state invariant across a card word (D2122, CT0 thin interface X1-X3). No card notions: the card
supplies the location list, the form-avoid hypothesis (its census) and the footprint check by
`decide`.
- `cycle_keeps_outside` (X1): locations off the bookkeeping footprint `cycleFp` and the end
  footprint, inside the word's avoid set, are kept from `seeReset s` to `t`.
- `regime_keep`, `feat_keep`, `enc_a64` (X2): the EL0 translation regime, every feature, and the
  latched `A64` encoding.
- `agree_pstate` (X3): agreement on a PSTATE field's location gives the field.
-/

open IsaWitness.Release.Export.CycleKeepsUserSplitPL (avoidLocs userPcall userPcall_at_exec userPcall_det)
open IsaWitness.Release.Export.CycleKeepsUserSplitPT (retryScopePT runScopePT scallPT)
open IsaWitness.Release.Export.S3Rebuild (Start)
@[expose] public section
namespace CertiFFI.Card.Rules.Release.Export.TwoRunCycleKeep
open CertiFFI.Card.Rules.Std.Cycle
open Sail ArmFull IsaWitness.Std IsaWitness.ModelIface.Model
open IsaWitness.Std.Cycle.InstrFrame
open Sail.ConcurrencyInterfaceV1 ArmFull.Functions
open IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.UserView
open IsaWitness.Std.Regime IsaWitness.Release
open CertiFFI.Card.Rules.Release.Export.CycleKeepsUser CertiFFI.Card.Rules.Release.Export.CycleKeepsUserOk
open CertiFFI.Card.Rules.Release.Export.CycleKeepsUserSplitPL CertiFFI.Card.Rules.Release.Export.CycleKeepsUserSplitPT
open CertiFFI.Card.Rules.Release.Export.S3RebuildCfg CertiFFI.Card.Rules.Release.Export.S3Rebuild
open IsaWitness.Std.Release CertiFFI.Card.Rules.Release.Export.CodeFetchView
set_option autoImplicit false

/-- **X3**: agreement on a PSTATE field's location gives the field. -/
theorem agree_pstate {ls : List Loc} {r r' : Regs} (h : Agree ls r r') (f : PField)
    (hm : Loc.pstate f ∈ ls) : f.get r.PSTATE = f.get r'.PSTATE := by
  have hread := congrArg (fun rs : Regs => f.get rs.PSTATE) (h _ hm)
  cases f <;> exact hread

/-- **X1: a frame across a user cycle.** For a location list `ls` outside the cycle's bookkeeping
footprint `cycleFp` and its end footprint, a word avoiding an `avoidLocs`-superset `als ⊇ ls` keeps
every location of `ls` from `seeReset s` to `t`. -/
theorem cycle_keeps_outside {real : Type} [SailReal real] [SailReal.Laws real]
    {inv : InventoryWitnesses} {s t : State} {c : Translate.Cfg} {acc : AccessDescriptor}
    {w : BitVec 32} {sF : State} {ls als : List Loc}
    (hreach : ∀ l ∈ ls, ∀ x ∈ cycleFp, x.overlaps l = false)
    (hend : ∀ l ∈ ls, ∀ x ∈ endFp, x.overlaps l = false) (B : Start real inv s c acc w sF)
    (hsubA : ∀ l ∈ avoidLocs, l ∈ als) (hsubW : ∀ l ∈ ls, l ∈ als)
    (hav : FormAvoidsOkPL @scallPT userPcall inv als w) (hcyc : UserCycle real inv s t) :
    Agree ls (seeReset s).regs t.regs := by
  haveI := IsaWitness.Std.SveV1.stepSupplier
  haveI := s3V2Leaves_of_remaining
  haveI : IsaWitness.Cycle.Proof.S3V2Top.Facts IsaWitness.Release.Export.FormInventory.fullInventory :=
    s3V2Facts_of_remaining IsaWitness.Release.Export.FormInventory.fullInstance rfl
  exact cycle_agree_splitPL hreach hend hsubW
    (fun a b h => userPcall_det a b (agree_sub hsubA h)) IsaWitness.Export.S4.s4_fetchInstr B.H
    B.hcs B.hWR B.hRS (runScopePT B.H B.hRS) (retryScopePT B.H B.hRT)
    (userPcall_at_exec IsaWitness.Export.S4.s4_fetchInstr B.H B.hK B.hP) B.hfetch hav hcyc

section EncSplit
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

set_option linter.unusedSectionVars false in
/-- **The last-decoded encoding at a cycle's end** (as `cycle_agree_splitPL`, from the
post-`userMid` state on): `userMid` latches `A64`, and a form avoiding `als ∋ __ThisInstrEnc`
and the end frame keep it. -/
private theorem cycle_enc_a64PL [IsaWitness.ModelIface.Step.StepFacts]
    {Scall : ∀ {α : Type}, State → Call α → Prop} {Pcall : State → Prop}
    {als : List Loc}
    (hendD : ∀ x ∈ endFp, x.overlaps (.field .«__ThisInstrEnc») = false)
    (hin : Loc.field .«__ThisInstrEnc» ∈ als) (hP : PDetermined Pcall als)
    (H : S3HypFullG canon inv s c acc) (hcs : CfgScope s) (hWR : WitnessedRetry inv s c acc)
    (hRS : S3RunScope real @LandScopeQ357S inv s) (hRSc : S3RunScope real Scall inv s)
    (hRTc : S3RetryScope real Scall inv s)
    (hPX : ∀ sF sX drawn w, ReachExec s sF sX drawn w → Pcall sX)
    {w : BitVec 32} {sF t : State}
    (hfetch : __FetchInstr s.regs._PC s = .ok (.__A64, w) sF)
    (hav : FormAvoidsOkPL Scall Pcall inv als w)
    (hcyc : InstrCycle real inv s t) : t.regs.«__ThisInstrEnc» = .__A64 := by
  obtain ⟨hrun, hout, hnoexc, _⟩ := hcyc
  cases hout with
  | exc cls h => exact absurd h (hnoexc cls)
  | instr w' sFetch sX sExec sMid d cs hform hfetch' hexec hmid _ _ =>
    obtain ⟨sF', drawn, hreach⟩ := hexec
    have ew : w' = w := by
      rw [hfetch] at hfetch'
      cases hfetch'
      rfl
    subst ew
    have hX : sX.regs.«__ThisInstrEnc» = .__A64 := by
      obtain ⟨_, _, _, hm⟩ := hreach
      exact IsaWitness.Std.UserView.StepInt.thisInstrA64_iff.1
        (IsaWitness.Std.UserView.userMid_a64_of_ok w' hm)
    have hsub : ∀ l ∈ [Loc.field .«__ThisInstrEnc»], l ∈ als := by
      intro l hl; simp at hl; subst hl; exact hin
    have hPX' : Pcall sX := hPX sF' sX drawn w' hreach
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
    have hform : ExecForm real inv w' sX sExec d cs := ⟨hcsIn, hctx, harm⟩
    have a4 : Agree [Loc.field .«__ThisInstrEnc»] sMid.regs t.regs := agree_of_singletons
      fun l hl => by
        simp at hl; subst hl
        rcases hmid with h | ⟨h, hel⟩
        · exact endAgree H hcs hWR hRS hrun hreach hform h _ hendD
        · exact endAgree_taken H hcs hWR hRS hrun hreach hform h hel _
            (fun x hx => hendD x (List.mem_append_right _ hx))
    have hag := agreeL_trans (agreeL_trans (agree_sub hsub a2) (agree_sub hsub a3)) a4
    have e := congrArg (fun q : Regs => q.«__ThisInstrEnc»)
      (hag (.field .«__ThisInstrEnc») (by simp))
    simp [Loc.copy] at e
    rw [← e]; exact hX

end EncSplit

/-- **X2c: the cycle latches `A64`.** -/
theorem enc_a64 {real : Type} [SailReal real] [SailReal.Laws real] {inv : InventoryWitnesses}
    {s t : State} {c : Translate.Cfg} {acc : AccessDescriptor} {w : BitVec 32} {sF : State}
    (B : Start real inv s c acc w sF)
    (hav : FormAvoidsOkPL @scallPT userPcall inv rebuildAvoid w) (hcyc : UserCycle real inv s t) :
    t.regs.«__ThisInstrEnc» = .__A64 := by
  haveI := IsaWitness.Std.SveV1.stepSupplier
  haveI := s3V2Leaves_of_remaining
  haveI : IsaWitness.Cycle.Proof.S3V2Top.Facts IsaWitness.Release.Export.FormInventory.fullInventory :=
    s3V2Facts_of_remaining IsaWitness.Release.Export.FormInventory.fullInstance rfl
  exact cycle_enc_a64PL (by decide +kernel) (by decide +kernel)
    (fun a b h => userPcall_det a b (agree_sub avoidLocs_sub h)) B.H
    B.hcs B.hWR B.hRS (runScopePT B.H B.hRS) (retryScopePT B.H B.hRT)
    (userPcall_at_exec IsaWitness.Export.S4.s4_fetchInstr B.H B.hK B.hP) B.hfetch hav hcyc

/-- **X2b: every feature is kept.** -/
theorem feat_keep {real : Type} [SailReal real] [SailReal.Laws real]
    {inv : InventoryWitnesses} {s t : State} {c : Translate.Cfg} {acc : AccessDescriptor}
    {w : BitVec 32} {sF : State} (B : Start real inv s c acc w sF)
    (hav : FormAvoidsOkPL @scallPT userPcall inv rebuildAvoid w) (hcyc : UserCycle real inv s t)
    (f : Feature) : featureAt t.regs f = featureAt s.regs f :=
  (IsaWitness.Std.Cycle.InstrFrame.featureAt_of_agree (next_agree B hav hcyc)
    (rLocs_sub (.field .FeatureImpl) (by decide +kernel)) f).symm

/-- **X2a: the EL0 translation regime is kept**, given that the end state translates its PC. -/
theorem regime_keep {real : Type} [SailReal real] [SailReal.Laws real]
    {inv : InventoryWitnesses} {s t : State} {c : Translate.Cfg} {acc : AccessDescriptor}
    {w : BitVec 32} {sF : State} (B : Start real inv s c acc w sF)
    (hav : FormAvoidsOkPL @scallPT userPcall inv rebuildAvoid w) (hcyc : UserCycle real inv s t)
    (hct : ∃ c2, Translate.cfgAt (seeReset t) (seeReset t).regs._PC = some c2) :
    Translate.runVal (TranslationRegime EL0) t = Translate.runVal (TranslationRegime EL0) s := by
  haveI := IsaWitness.Std.SveV1.stepSupplier
  have hagR := next_agree B hav hcyc
  have hSEE : ∀ l ∈ rebuildLocs, (Loc.bInt .SEE).overlaps l = false := by
    have h : (rebuildLocs.all fun l => !(Loc.bInt .SEE).overlaps l) = true := by decide +kernel
    intro l hl; simpa using List.all_eq_true.1 h l hl
  have hc1 : ∃ c1, Translate.cfgAt (seeReset s) (seeReset s).regs._PC = some c1 := by
    rcases B.H.tr with ⟨hs⟩ | ⟨_, _, hs⟩ <;> exact ⟨c, hs.cfg⟩
  obtain ⟨c1, hc1⟩ := hc1
  obtain ⟨c2, hc2⟩ := hct
  have e1 := (CertiFFI.Card.Rules.Release.Export.CardJoinKit.host_of_rebuildAgree hc1 hagR).1
  have hc1' : Translate.cfgAt s (seeReset s).regs._PC = some c1 := by
    rw [← IsaWitness.Std.Leak.AtEL.Irq.cfgAt_seeReset s]; exact hc1
  have hc2' : Translate.cfgAt t (seeReset t).regs._PC = some c2 := by
    rw [← IsaWitness.Std.Leak.AtEL.Irq.cfgAt_seeReset t]; exact hc2
  have e0 := (CertiFFI.Card.Rules.Release.Export.CardJoinKit.host_of_rebuildAgree (s' := seeReset s) hc1'
    (IsaWitness.Release.Export.CycleKeepsUser.agree_seeReset hSEE s)).1
  have e2 := (CertiFFI.Card.Rules.Release.Export.CardJoinKit.host_of_rebuildAgree (s' := seeReset t) hc2'
    (IsaWitness.Release.Export.CycleKeepsUser.agree_seeReset hSEE t)).1
  rw [← e2, e1, e0]

end CertiFFI.Card.Rules.Release.Export.TwoRunCycleKeep
