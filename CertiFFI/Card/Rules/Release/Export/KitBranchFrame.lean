/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Rules.Release.Export.KitBranchStep
public import CertiFFI.Card.Rules.Release.Export.SvebUserFrameV1

/-!
# `Release.Export.KitBranchFrame`: the card frame across the direct branches (kit L2 P4)

Doug D1999, CardFrame yes (21:05Z). The `UserKeptV1` twins of `KitBranchStep`'s lemmas (as
`ret_userV1_K` for `ret`): under the same hypotheses, a `B`, `B.cond`, `CBZ` or `BL` cycle keeps
`SP_EL0`, EL, NZCV, the low 128 bits of every `Z` register, `FPCR`, `PSTATE.DIT`, `PSTATE.SSBS`,
`TPIDR_EL0` and `TPIDRRO_EL0`. The executing state has the start's user projection and `PSTATE`
(`reach_regs`); the branch writes (`SEE`, `Branchtypetaken`, `X30`, `PC`, `__BranchTaken`) touch
none of them; profiling's quiet calls write only `CycleAmbient`; the cycle end writes only `endFp`.
Memory (the card's own writes): no branch writes memory; `KitBranchStep` gives `t.mem` as the
executing state's (`ReachExec`-named, for `cycle_el0ReadByte`).
-/

open IsaWitness.Release.Export.SvebM1b (BtiShape)
open IsaWitness.Release.Export.SvebM1b (reachFetchHyp reach_regs site_mem)
@[expose] public noncomputable section
open CertiFFI.Card.Rules.Release.Export.ExcCallOk
namespace CertiFFI.Card.Rules.Release.Export.KitBranch
open IsaWitness.Std IsaWitness.ModelIface.Model IsaWitness.Forms IsaWitness.Forms.Impl
open IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.UserView
open IsaWitness.Cycle.Proof.User IsaWitness.Cycle.Proof.S3V2.SeeRetryInv
open CertiFFI.Card.Rules.Release.Export.SvebM1b
set_option autoImplicit false

/-- Writes outside the frame registers keep `UserKeptV1` (field by field, definitionally). -/
local macro "uk_rfl" : tactic =>
  `(tactic| exact
    ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, fun _ => rfl⟩, ⟨rfl, rfl, rfl, rfl, rfl⟩⟩)

/-- A cycle from `s` (EL0) whose executing state `sE` has `s`'s user projection and `PSTATE`,
whose instruction keeps `UserKeptV1` from `sE` to `sM`, and whose end agrees with `t` outside
`endFp`, keeps `UserKeptV1` from `s` to `t`. -/
theorem userKeptV1_cycle {s sE sM t : State} (hp : projRegs sE = projRegs s)
    (hP : sE.regs.PSTATE = s.regs.PSTATE) (hs0 : s.regs.PSTATE.EL = 0#2)
    (hmid : UserKeptV1 sE.regs sM.regs)
    (hend : ∀ l : Loc, (∀ y ∈ InstrFrame.endFp, y.overlaps l = false) →
      Agree [l] sM.regs t.regs) :
    UserKeptV1 s.regs t.regs :=
  userKeptV1_trans
    ⟨userKept_of_proj hp hs0 (by rw [hP]; exact hs0), extraKept_of_prefix hp hP⟩
    (userKeptV1_trans hmid ⟨userKept_of_endAgree hend, extraKept_of_endAgree hend⟩)

/-- **`B imm26` keeps the card frame** (`UserKeptV1`; twin of `b_gpr_K`). -/
theorem b_userV1_K {Q : ∀ {α : Type}, State → Call α → Prop} {V : Prog → Prop}
    (I : IsaWitness.Forms.Api.Instance Q V) (hI : I.data = IsaWitness.Forms.Export.data)
    [IsaWitness.Forms.Export.Inventory.MissingSysValid Q V]
    [IsaWitness.ModelIface.ModelFacts.ForArch]
    [IsaWitness.ModelIface.Arch.S3Fetch.Facts]
    [IsaWitness.ModelIface.ModelFacts.Kit.Memory.Internal.Security.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.Facts.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.PropsWalk.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchWord.Facts]
    [IsaWitness.ModelIface.Step.S3ExecSet.Facts]
    [IsaWitness.ModelIface.Step.S3ExecChain.Facts]
    [IsaWitness.ModelIface.Step.S3MemHelpers.Facts]
    [IsaWitness.ModelIface.ModelFacts.Add.PairReads.Facts]
    [IsaWitness.ModelIface.Step.S3Undef.Facts]
    [IsaWitness.ModelIface.Arch.S3ProfileOff.Facts]
    [IsaWitness.ModelIface.Step.StepFacts]
    [IsaWitness.ModelIface.ModelFacts.Model.LocFrame.Restore.Facts]
    {real : Type} [SailReal real] [SailReal.Laws real]
    {inv : InventoryWitnesses} {s t : State} {c0 : Translate.Cfg} {acc : AccessDescriptor}
    (hCL : IsaWitness.Std.ArchFacts.CfgAtControlLocal)
    (hS4 : IsaWitness.Std.Cycle.s4_fetchInstr_stmt)
    (hP : PrimNoSee) (hClean : CanonSeeClean (IsaWitness.Forms.Export.Inventory.canon I hI))
    (hDraws : ∀ (f : Form) (W : FormWitness f), (IsaWitness.Forms.Export.Inventory.canon I hI) f =
        some W →
      ∀ (cs : Case W.spec.Fields), cs ∈ W.spec.cases → ∀ x, (cs.prog real x).DrawsSafe)
    (H : S3HypFullG (IsaWitness.Forms.Export.Inventory.canon I hI) inv s c0 acc)
    (hcyc : InstrCycle real inv s t) (hs0 : s.regs.PSTATE.EL = 0#2)
    (w : BitVec 32)
    (hfw : ∀ w' sF, __FetchInstr s.regs._PC s = .ok (.__A64, w') sF → w' = w)
    (hcf : classifyForm w = some Impl.Forms.Branch.B.form)
    (x : BitVec 26) (hx : Impl.Forms.Branch.B.encode x = w)
    (hbti : ∀ s0 : State, (∃ sF drawn, ReachExec s sF s0 drawn w) →
      ∀ s' : State, s'.regs = Register.SEE.set Impl.Forms.Branch.B.form.seeIndex s0.regs →
        btiFault s' = false)
    (hend : ∀ (sX sExec sMid : State) (d : DecodedForm inv) (cs : Case d.witness.spec.Fields),
      ExecForm real inv w sX sExec d cs → (∃ sF drawn, ReachExec s sF sX drawn w) →
      (cs.prog real d.fields).run sExec = .ok () sMid →
      ∀ l : Loc, (∀ y ∈ InstrFrame.endFp, y.overlaps l = false) →
        Agree [l] sMid.regs t.regs) :
    UserKeptV1 s.regs t.regs := by
  obtain ⟨_, hout, hnexc, _⟩ := hcyc
  cases hout with
  | exc cls h => exact absurd h (hnexc cls)
  | instr w' sFetch sX sExec sMid d cs hform hfetch hexec hmid hendp _ =>
    have hw : w' = w := hfw w' sFetch hfetch
    subst hw
    have hreach0 := hexec
    obtain ⟨sF, drawn, hre⟩ := hexec
    have hproj : projRegs sExec = projRegs s :=
      IsaWitness.Release.Export.Proof.projRegs_of_execForm hCL hS4 hP hClean hDraws H hre hform
    have hend' := hend sX sExec sMid d cs hform hreach0
    have hshape := fun (d' : DecodedForm inv) (hd' : classify inv w' = some d')
        (c' : Case d'.witness.spec.Fields) (hc' : c' ∈ d'.witness.spec.cases) =>
      case_transfer I hI (real := real) H.invCanon _ Impl.Forms.Branch.B.data rfl w' hcf x hx
        (BtiShape Impl.Forms.Branch.B.form.seeIndex [] (Impl.Forms.Branch.B.program x))
        (btiCases_shapeG Impl.Forms.Branch.B.exec Impl.Forms.Branch.B.form.seeIndex [] x _
          rfl real) d' hd' c' hc'
    have hb0 := hbti sX hreach0
    have hR0 : StepReady sX :=
      (IsaWitness.Std.SveV1.sveFetchFrame (reachFetchHyp H) hre H.memCfg).1.1
    have hPS : sX.regs.PSTATE = s.regs.PSTATE := (reach_regs hS4 H hre).2.2
    have hWK := IsaWitness.Export.BranchWriteKeep.stepReady_dir sX
      Impl.Forms.Branch.B.form.seeIndex .BranchType_DIR (fun h => by cases h) hR0
    have runK : ∀ (d' : DecodedForm inv) (hd' : classify inv w' = some d')
        (c' : Case d'.witness.spec.Fields) (hc' : c' ∈ d'.witness.spec.cases),
        ∃ t1, (c'.prog real d'.fields).run sX = .ok () t1 ∧ UserKeptV1 sX.regs t1.regs := by
      intro d' hd' c' hc'
      obtain ⟨s', hrun, e', m'⟩ := btiShape_run _ _ _ _ (hshape d' hd' c' hc') sX hb0
      obtain ⟨t1, hok, u', ⟨-, uk⟩, ht, -⟩ := b_prog_run_K x s'
        (fun st => StepReady st ∧ UserKeptV1 sX.regs st.regs)
        (fun st h1 _ => ⟨IsaWitness.Std.UserView.CycleReads.stepReady_same_regs
          (s := { sX with regs := (Register.Branchtypetaken.set .BranchType_DIR
            (Register.SEE.set Impl.Forms.Branch.B.form.seeIndex sX.regs)) }) (by rw [h1, e']) hWK,
          by rw [h1, e']; uk_rfl⟩)
        (fun st op ⟨hs, hu⟩ => by
          obtain ⟨t2, run, mem, tags, ev, -, rest⟩ :=
            IsaWitness.ModelIface.Arch.S3ProfileOff.Facts.profileOff st op hs.off hs.user
          have dbg :=
            IsaWitness.ModelIface.Arch.S3ProfileOff.Facts.call_profile_readinessDebug_of_off
              hs.off op run
          exact ⟨t2, run, IsaWitness.Std.UserView.CycleExecuteFrames.stepReady_of_quiet hs mem
            tags ev rest dbg,
            userKeptV1_trans hu ⟨userKept_of_ambient rest, extraKept_of_ambient rest⟩⟩)
      exact ⟨t1, hrun.trans hok, by rw [ht]; exact userKeptV1_trans uk (by uk_rfl)⟩
    obtain ⟨hcs, _, harm⟩ := hform
    rcases harm with ⟨hd, rfl⟩ | ⟨d0, c0', e, hd0, hc0', _, herr, _⟩
    · obtain ⟨t1, hok, hk1⟩ := runK d hd cs hcs
      have hmid' : (cs.prog real d.fields).run sExec = .ok () sMid := by
        rcases hmid with h | ⟨h, _⟩
        · exact h
        · rw [hok] at h; cases h
      rw [hok] at hmid'
      cases hmid'
      exact userKeptV1_cycle hproj hPS hs0 hk1 (hend' hok)
    · obtain ⟨_, hok, _⟩ := runK d0 hd0 c0' hc0'
      rw [hok] at herr
      cases herr

/-- **`B.cond` keeps the card frame** (`UserKeptV1`; twin of `bcond_gpr_K`). -/
theorem bcond_userV1_K {Q : ∀ {α : Type}, State → Call α → Prop} {V : Prog → Prop}
    (I : IsaWitness.Forms.Api.Instance Q V) (hI : I.data = IsaWitness.Forms.Export.data)
    [IsaWitness.Forms.Export.Inventory.MissingSysValid Q V]
    [IsaWitness.ModelIface.ModelFacts.ForArch]
    [IsaWitness.ModelIface.Arch.S3Fetch.Facts]
    [IsaWitness.ModelIface.ModelFacts.Kit.Memory.Internal.Security.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.Facts.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.PropsWalk.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchWord.Facts]
    [IsaWitness.ModelIface.Step.S3ExecSet.Facts]
    [IsaWitness.ModelIface.Step.S3ExecChain.Facts]
    [IsaWitness.ModelIface.Step.S3MemHelpers.Facts]
    [IsaWitness.ModelIface.ModelFacts.Add.PairReads.Facts]
    [IsaWitness.ModelIface.Step.S3Undef.Facts]
    [IsaWitness.ModelIface.Arch.S3ProfileOff.Facts]
    [IsaWitness.ModelIface.Step.StepFacts]
    [IsaWitness.ModelIface.ModelFacts.Model.LocFrame.Restore.Facts]
    {real : Type} [SailReal real] [SailReal.Laws real]
    {inv : InventoryWitnesses} {s t : State} {c0 : Translate.Cfg} {acc : AccessDescriptor}
    (hCL : IsaWitness.Std.ArchFacts.CfgAtControlLocal)
    (hS4 : IsaWitness.Std.Cycle.s4_fetchInstr_stmt)
    (hP : PrimNoSee) (hClean : CanonSeeClean (IsaWitness.Forms.Export.Inventory.canon I hI))
    (hDraws : ∀ (f : Form) (W : FormWitness f), (IsaWitness.Forms.Export.Inventory.canon I hI) f =
        some W →
      ∀ (cs : Case W.spec.Fields), cs ∈ W.spec.cases → ∀ x, (cs.prog real x).DrawsSafe)
    (H : S3HypFullG (IsaWitness.Forms.Export.Inventory.canon I hI) inv s c0 acc)
    (hcyc : InstrCycle real inv s t) (hs0 : s.regs.PSTATE.EL = 0#2)
    (w : BitVec 32)
    (hfw : ∀ w' sF, __FetchInstr s.regs._PC s = .ok (.__A64, w') sF → w' = w)
    (hcf : classifyForm w = some Impl.Forms.Branch.BCond.form)
    (x : Impl.Forms.Branch.BCond.Fields) (hx : Impl.Forms.Branch.BCond.encode x = w)
    (hbti : ∀ s0 : State, (∃ sF drawn, ReachExec s sF s0 drawn w) →
      ∀ s' : State, s'.regs = Register.SEE.set Impl.Forms.Branch.BCond.form.seeIndex s0.regs →
        btiFault s' = false)
    (hend : ∀ (sX sExec sMid : State) (d : DecodedForm inv) (cs : Case d.witness.spec.Fields),
      ExecForm real inv w sX sExec d cs → (∃ sF drawn, ReachExec s sF sX drawn w) →
      (cs.prog real d.fields).run sExec = .ok () sMid →
      ∀ l : Loc, (∀ y ∈ InstrFrame.endFp, y.overlaps l = false) →
        Agree [l] sMid.regs t.regs) :
    UserKeptV1 s.regs t.regs := by
  obtain ⟨_, hout, hnexc, _⟩ := hcyc
  cases hout with
  | exc cls h => exact absurd h (hnexc cls)
  | instr w' sFetch sX sExec sMid d cs hform hfetch hexec hmid hendp _ =>
    have hw : w' = w := hfw w' sFetch hfetch
    subst hw
    have hreach0 := hexec
    obtain ⟨sF, drawn, hre⟩ := hexec
    have hproj : projRegs sExec = projRegs s :=
      IsaWitness.Release.Export.Proof.projRegs_of_execForm hCL hS4 hP hClean hDraws H hre hform
    have hend' := hend sX sExec sMid d cs hform hreach0
    have hshape := fun (d' : DecodedForm inv) (hd' : classify inv w' = some d')
        (c' : Case d'.witness.spec.Fields) (hc' : c' ∈ d'.witness.spec.cases) =>
      case_transfer I hI (real := real) H.invCanon _ Impl.Forms.Branch.BCond.data rfl w' hcf x hx
        (BtiShape Impl.Forms.Branch.BCond.form.seeIndex []
          (Impl.Forms.Branch.Cond.program x.cond x.imm19))
        (btiCases_shapeG Impl.Forms.Branch.BCond.exec Impl.Forms.Branch.BCond.form.seeIndex [] x _
          rfl real) d' hd' c' hc'
    have hb0 := hbti sX hreach0
    have hR0 : StepReady sX :=
      (IsaWitness.Std.SveV1.sveFetchFrame (reachFetchHyp H) hre H.memCfg).1.1
    have hPS : sX.regs.PSTATE = s.regs.PSTATE := (reach_regs hS4 H hre).2.2
    obtain ⟨-, -, eu, -, -⟩ := site_mem Impl.Forms.Branch.BCond.form.seeIndex H hre
    have hSR : StepReady
        { sX with regs := Register.SEE.set Impl.Forms.Branch.BCond.form.seeIndex sX.regs } :=
      eu.1.1.1.1
    have hWK := IsaWitness.Export.BranchWriteKeep.stepReady_dir sX
      Impl.Forms.Branch.BCond.form.seeIndex .BranchType_DIR (fun h => by cases h) hR0
    have runK : ∀ (d' : DecodedForm inv) (hd' : classify inv w' = some d')
        (c' : Case d'.witness.spec.Fields) (hc' : c' ∈ d'.witness.spec.cases),
        ∃ t1, (c'.prog real d'.fields).run sX = .ok () t1 ∧ UserKeptV1 sX.regs t1.regs := by
      intro d' hd' c' hc'
      obtain ⟨s', hrun, e', m'⟩ := btiShape_run _ _ _ _ (hshape d' hd' c' hc') sX hb0
      obtain ⟨t1, hok, u', ⟨-, uk⟩, -, htk, hnt⟩ :=
        cond_prog_run_K x.cond x.imm19 s'
        (fun st => StepReady st ∧ UserKeptV1 sX.regs st.regs)
        (fun st h1 _ => ⟨IsaWitness.Std.UserView.CycleReads.stepReady_same_regs
          (s := { sX with regs := (Register.SEE.set Impl.Forms.Branch.BCond.form.seeIndex
            sX.regs) }) (by rw [h1, e']) hSR, by rw [h1, e']; uk_rfl⟩)
        (fun st h1 _ => ⟨IsaWitness.Std.UserView.CycleReads.stepReady_same_regs
          (s := { sX with regs := (Register.Branchtypetaken.set .BranchType_DIR
            (Register.SEE.set Impl.Forms.Branch.BCond.form.seeIndex sX.regs)) })
            (by rw [h1, e']) hWK, by rw [h1, e']; uk_rfl⟩)
        (fun st op ⟨hs, hu⟩ => by
          obtain ⟨t2, run, mem, tags, ev, -, rest⟩ :=
            IsaWitness.ModelIface.Arch.S3ProfileOff.Facts.profileOff st op hs.off hs.user
          have dbg :=
            IsaWitness.ModelIface.Arch.S3ProfileOff.Facts.call_profile_readinessDebug_of_off
              hs.off op run
          exact ⟨t2, run, IsaWitness.Std.UserView.CycleExecuteFrames.stepReady_of_quiet hs mem
            tags ev rest dbg,
            userKeptV1_trans hu ⟨userKept_of_ambient rest, extraKept_of_ambient rest⟩⟩)
      refine ⟨t1, hrun.trans hok, ?_⟩
      cases hc : Impl.Forms.Conditional.holds x.cond s'.regs.PSTATE
      · rw [hnt hc]; exact uk
      · rw [htk hc]; exact userKeptV1_trans uk (by uk_rfl)
    obtain ⟨hcs, _, harm⟩ := hform
    rcases harm with ⟨hd, rfl⟩ | ⟨d0, c0', e, hd0, hc0', _, herr, _⟩
    · obtain ⟨t1, hok, hk1⟩ := runK d hd cs hcs
      have hmid' : (cs.prog real d.fields).run sExec = .ok () sMid := by
        rcases hmid with h | ⟨h, _⟩
        · exact h
        · rw [hok] at h; cases h
      rw [hok] at hmid'
      cases hmid'
      exact userKeptV1_cycle hproj hPS hs0 hk1 (hend' hok)
    · obtain ⟨_, hok, _⟩ := runK d0 hd0 c0' hc0'
      rw [hok] at herr
      cases herr

/-- **`CBZ` keeps the card frame** (`UserKeptV1`; twin of `cbz_gpr_K`). -/
theorem cbz_userV1_K {Q : ∀ {α : Type}, State → Call α → Prop} {V : Prog → Prop}
    (I : IsaWitness.Forms.Api.Instance Q V) (hI : I.data = IsaWitness.Forms.Export.data)
    [IsaWitness.Forms.Export.Inventory.MissingSysValid Q V]
    [IsaWitness.ModelIface.ModelFacts.ForArch]
    [IsaWitness.ModelIface.Arch.S3Fetch.Facts]
    [IsaWitness.ModelIface.ModelFacts.Kit.Memory.Internal.Security.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.Facts.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.PropsWalk.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchWord.Facts]
    [IsaWitness.ModelIface.Step.S3ExecSet.Facts]
    [IsaWitness.ModelIface.Step.S3ExecChain.Facts]
    [IsaWitness.ModelIface.Step.S3MemHelpers.Facts]
    [IsaWitness.ModelIface.ModelFacts.Add.PairReads.Facts]
    [IsaWitness.ModelIface.Step.S3Undef.Facts]
    [IsaWitness.ModelIface.Arch.S3ProfileOff.Facts]
    [IsaWitness.ModelIface.Step.StepFacts]
    [IsaWitness.ModelIface.ModelFacts.Model.LocFrame.Restore.Facts]
    {real : Type} [SailReal real] [SailReal.Laws real]
    {inv : InventoryWitnesses} {s t : State} {c0 : Translate.Cfg} {acc : AccessDescriptor}
    (hCL : IsaWitness.Std.ArchFacts.CfgAtControlLocal)
    (hS4 : IsaWitness.Std.Cycle.s4_fetchInstr_stmt)
    (hP : PrimNoSee) (hClean : CanonSeeClean (IsaWitness.Forms.Export.Inventory.canon I hI))
    (hDraws : ∀ (f : Form) (W : FormWitness f), (IsaWitness.Forms.Export.Inventory.canon I hI) f =
        some W →
      ∀ (cs : Case W.spec.Fields), cs ∈ W.spec.cases → ∀ x, (cs.prog real x).DrawsSafe)
    (H : S3HypFullG (IsaWitness.Forms.Export.Inventory.canon I hI) inv s c0 acc)
    (hcyc : InstrCycle real inv s t) (hs0 : s.regs.PSTATE.EL = 0#2)
    (w : BitVec 32)
    (hfw : ∀ w' sF, __FetchInstr s.regs._PC s = .ok (.__A64, w') sF → w' = w)
    (hcf : classifyForm w = some Impl.Forms.Branch.CBZ.form)
    (x : Impl.Forms.Branch.CBZ.Fields) (hx : Impl.Forms.Branch.CBZ.encode x = w)
    (hbti : ∀ s0 : State, (∃ sF drawn, ReachExec s sF s0 drawn w) →
      ∀ s' : State, s'.regs = Register.SEE.set Impl.Forms.Branch.CBZ.form.seeIndex s0.regs →
        btiFault s' = false)
    (hend : ∀ (sX sExec sMid : State) (d : DecodedForm inv) (cs : Case d.witness.spec.Fields),
      ExecForm real inv w sX sExec d cs → (∃ sF drawn, ReachExec s sF sX drawn w) →
      (cs.prog real d.fields).run sExec = .ok () sMid →
      ∀ l : Loc, (∀ y ∈ InstrFrame.endFp, y.overlaps l = false) →
        Agree [l] sMid.regs t.regs) :
    UserKeptV1 s.regs t.regs := by
  obtain ⟨_, hout, hnexc, _⟩ := hcyc
  cases hout with
  | exc cls h => exact absurd h (hnexc cls)
  | instr w' sFetch sX sExec sMid d cs hform hfetch hexec hmid hendp _ =>
    have hw : w' = w := hfw w' sFetch hfetch
    subst hw
    have hreach0 := hexec
    obtain ⟨sF, drawn, hre⟩ := hexec
    have hproj : projRegs sExec = projRegs s :=
      IsaWitness.Release.Export.Proof.projRegs_of_execForm hCL hS4 hP hClean hDraws H hre hform
    have hend' := hend sX sExec sMid d cs hform hreach0
    have hshape := fun (d' : DecodedForm inv) (hd' : classify inv w' = some d')
        (c' : Case d'.witness.spec.Fields) (hc' : c' ∈ d'.witness.spec.cases) =>
      case_transfer I hI (real := real) H.invCanon _ Impl.Forms.Branch.CBZ.data rfl w' hcf x hx
        (BtiShape Impl.Forms.Branch.CBZ.form.seeIndex []
          (Impl.Forms.Branch.Compare.program true x.sf x.Rt x.imm19))
        (btiCases_shapeG Impl.Forms.Branch.CBZ.exec Impl.Forms.Branch.CBZ.form.seeIndex [] x _
          rfl real) d' hd' c' hc'
    have hb0 := hbti sX hreach0
    have hR0 : StepReady sX :=
      (IsaWitness.Std.SveV1.sveFetchFrame (reachFetchHyp H) hre H.memCfg).1.1
    have hPS : sX.regs.PSTATE = s.regs.PSTATE := (reach_regs hS4 H hre).2.2
    obtain ⟨-, -, eu, -, -⟩ := site_mem Impl.Forms.Branch.CBZ.form.seeIndex H hre
    have hSR : StepReady
        { sX with regs := Register.SEE.set Impl.Forms.Branch.CBZ.form.seeIndex sX.regs } :=
      eu.1.1.1.1
    have hWK := IsaWitness.Export.BranchWriteKeep.stepReady_dir sX
      Impl.Forms.Branch.CBZ.form.seeIndex .BranchType_DIR (fun h => by cases h) hR0
    have runK : ∀ (d' : DecodedForm inv) (hd' : classify inv w' = some d')
        (c' : Case d'.witness.spec.Fields) (hc' : c' ∈ d'.witness.spec.cases),
        ∃ t1, (c'.prog real d'.fields).run sX = .ok () t1 ∧ UserKeptV1 sX.regs t1.regs := by
      intro d' hd' c' hc'
      obtain ⟨s', hrun, e', m'⟩ := btiShape_run _ _ _ _ (hshape d' hd' c' hc') sX hb0
      obtain ⟨t1, hok, u', ⟨-, uk⟩, -, htk, hnt⟩ :=
        compare_prog_run_K true x.sf x.Rt x.imm19 s'
        (fun st => StepReady st ∧ UserKeptV1 sX.regs st.regs)
        (fun st h1 _ => ⟨IsaWitness.Std.UserView.CycleReads.stepReady_same_regs
          (s := { sX with regs := (Register.SEE.set Impl.Forms.Branch.CBZ.form.seeIndex
            sX.regs) }) (by rw [h1, e']) hSR, by rw [h1, e']; uk_rfl⟩)
        (fun st h1 _ => ⟨IsaWitness.Std.UserView.CycleReads.stepReady_same_regs
          (s := { sX with regs := (Register.Branchtypetaken.set .BranchType_DIR
            (Register.SEE.set Impl.Forms.Branch.CBZ.form.seeIndex sX.regs)) })
            (by rw [h1, e']) hWK, by rw [h1, e']; uk_rfl⟩)
        (fun st op ⟨hs, hu⟩ => by
          obtain ⟨t2, run, mem, tags, ev, -, rest⟩ :=
            IsaWitness.ModelIface.Arch.S3ProfileOff.Facts.profileOff st op hs.off hs.user
          have dbg :=
            IsaWitness.ModelIface.Arch.S3ProfileOff.Facts.call_profile_readinessDebug_of_off
              hs.off op run
          exact ⟨t2, run, IsaWitness.Std.UserView.CycleExecuteFrames.stepReady_of_quiet hs mem
            tags ev rest dbg,
            userKeptV1_trans hu ⟨userKept_of_ambient rest, extraKept_of_ambient rest⟩⟩)
      refine ⟨t1, hrun.trans hok, ?_⟩
      cases hc : (IsZero (Impl.Forms.Branch.Compare.operand x.sf x.Rt.toNat s'.regs) == true)
      · rw [hnt hc]; exact uk
      · rw [htk hc]; exact userKeptV1_trans uk (by uk_rfl)
    obtain ⟨hcs, _, harm⟩ := hform
    rcases harm with ⟨hd, rfl⟩ | ⟨d0, c0', e, hd0, hc0', _, herr, _⟩
    · obtain ⟨t1, hok, hk1⟩ := runK d hd cs hcs
      have hmid' : (cs.prog real d.fields).run sExec = .ok () sMid := by
        rcases hmid with h | ⟨h, _⟩
        · exact h
        · rw [hok] at h; cases h
      rw [hok] at hmid'
      cases hmid'
      exact userKeptV1_cycle hproj hPS hs0 hk1 (hend' hok)
    · obtain ⟨_, hok, _⟩ := runK d0 hd0 c0' hc0'
      rw [hok] at herr
      cases herr

/-- **`BL imm26` keeps the card frame** (`UserKeptV1`; twin of `bl_gpr_K`: `X30` is not in it). -/
theorem bl_userV1_K {Q : ∀ {α : Type}, State → Call α → Prop} {V : Prog → Prop}
    (I : IsaWitness.Forms.Api.Instance Q V) (hI : I.data = IsaWitness.Forms.Export.data)
    [IsaWitness.Forms.Export.Inventory.MissingSysValid Q V]
    [IsaWitness.ModelIface.ModelFacts.ForArch]
    [IsaWitness.ModelIface.Arch.S3Fetch.Facts]
    [IsaWitness.ModelIface.ModelFacts.Kit.Memory.Internal.Security.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.Facts.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.PropsWalk.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchWord.Facts]
    [IsaWitness.ModelIface.Step.S3ExecSet.Facts]
    [IsaWitness.ModelIface.Step.S3ExecChain.Facts]
    [IsaWitness.ModelIface.Step.S3MemHelpers.Facts]
    [IsaWitness.ModelIface.ModelFacts.Add.PairReads.Facts]
    [IsaWitness.ModelIface.Step.S3Undef.Facts]
    [IsaWitness.ModelIface.Arch.S3ProfileOff.Facts]
    [IsaWitness.ModelIface.Step.StepFacts]
    [IsaWitness.ModelIface.ModelFacts.Model.LocFrame.Restore.Facts]
    {real : Type} [SailReal real] [SailReal.Laws real]
    {inv : InventoryWitnesses} {s t : State} {c0 : Translate.Cfg} {acc : AccessDescriptor}
    (hCL : IsaWitness.Std.ArchFacts.CfgAtControlLocal)
    (hS4 : IsaWitness.Std.Cycle.s4_fetchInstr_stmt)
    (hP : PrimNoSee) (hClean : CanonSeeClean (IsaWitness.Forms.Export.Inventory.canon I hI))
    (hDraws : ∀ (f : Form) (W : FormWitness f), (IsaWitness.Forms.Export.Inventory.canon I hI) f =
        some W →
      ∀ (cs : Case W.spec.Fields), cs ∈ W.spec.cases → ∀ x, (cs.prog real x).DrawsSafe)
    (H : S3HypFullG (IsaWitness.Forms.Export.Inventory.canon I hI) inv s c0 acc)
    (hcyc : InstrCycle real inv s t) (hs0 : s.regs.PSTATE.EL = 0#2)
    (w : BitVec 32)
    (hfw : ∀ w' sF, __FetchInstr s.regs._PC s = .ok (.__A64, w') sF → w' = w)
    (hcf : classifyForm w = some Impl.Forms.Branch.BL.form)
    (x : BitVec 26) (hx : Impl.Forms.Branch.BL.encode x = w)
    (hbti : ∀ s0 : State, (∃ sF drawn, ReachExec s sF s0 drawn w) →
      ∀ s' : State, s'.regs = Register.SEE.set Impl.Forms.Branch.BL.form.seeIndex s0.regs →
        btiFault s' = false)
    (hend : ∀ (sX sExec sMid : State) (d : DecodedForm inv) (cs : Case d.witness.spec.Fields),
      ExecForm real inv w sX sExec d cs → (∃ sF drawn, ReachExec s sF sX drawn w) →
      (cs.prog real d.fields).run sExec = .ok () sMid →
      ∀ l : Loc, (∀ y ∈ InstrFrame.endFp, y.overlaps l = false) →
        Agree [l] sMid.regs t.regs) :
    UserKeptV1 s.regs t.regs := by
  obtain ⟨_, hout, hnexc, _⟩ := hcyc
  cases hout with
  | exc cls h => exact absurd h (hnexc cls)
  | instr w' sFetch sX sExec sMid d cs hform hfetch hexec hmid hendp _ =>
    have hw : w' = w := hfw w' sFetch hfetch
    subst hw
    have hreach0 := hexec
    obtain ⟨sF, drawn, hre⟩ := hexec
    have hproj : projRegs sExec = projRegs s :=
      IsaWitness.Release.Export.Proof.projRegs_of_execForm hCL hS4 hP hClean hDraws H hre hform
    have hend' := hend sX sExec sMid d cs hform hreach0
    have hshape := fun (d' : DecodedForm inv) (hd' : classify inv w' = some d')
        (c' : Case d'.witness.spec.Fields) (hc' : c' ∈ d'.witness.spec.cases) =>
      case_transfer I hI (real := real) H.invCanon _ Impl.Forms.Branch.BL.data rfl w' hcf x hx
        (BtiShape Impl.Forms.Branch.BL.form.seeIndex [] (Impl.Forms.Branch.BL.program x))
        (btiCases_shapeG Impl.Forms.Branch.BL.exec Impl.Forms.Branch.BL.form.seeIndex [] x _
          rfl real) d' hd' c' hc'
    have hb0 := hbti sX hreach0
    have hR0 : StepReady sX :=
      (IsaWitness.Std.SveV1.sveFetchFrame (reachFetchHyp H) hre H.memCfg).1.1
    have hPS : sX.regs.PSTATE = s.regs.PSTATE := (reach_regs hS4 H hre).2.2
    obtain ⟨-, -, eu, -, -⟩ := site_mem Impl.Forms.Branch.BL.form.seeIndex H hre
    have hSR : StepReady
        { sX with regs := Register.SEE.set Impl.Forms.Branch.BL.form.seeIndex sX.regs } :=
      eu.1.1.1.1
    have hFr : ExecFrame (Register.SEE.set Impl.Forms.Branch.BL.form.seeIndex sX.regs) :=
      eu.1.1.2.1
    have hgcs0 : featureAt (Register.SEE.set Impl.Forms.Branch.BL.form.seeIndex sX.regs)
        .FEAT_GCS = false := IsaWitness.Release.Export.ExcCallOk.gcsOff
      (s := { sX with regs := Register.SEE.set Impl.Forms.Branch.BL.form.seeIndex sX.regs })
      (IsaWitness.Release.Export.ExcCallOk.excCtx_of hSR.off hSR.user hFr)
    have hWK := IsaWitness.Export.BranchWriteKeep.stepReady_link sX
      Impl.Forms.Branch.BL.form.seeIndex (Impl.Forms.Branch.BL.returnAddress sX.regs) hR0
    have runK : ∀ (d' : DecodedForm inv) (hd' : classify inv w' = some d')
        (c' : Case d'.witness.spec.Fields) (hc' : c' ∈ d'.witness.spec.cases),
        ∃ t1, (c'.prog real d'.fields).run sX = .ok () t1 ∧ UserKeptV1 sX.regs t1.regs := by
      intro d' hd' c' hc'
      obtain ⟨s', hrun, e', m'⟩ := btiShape_run _ _ _ _ (hshape d' hd' c' hc') sX hb0
      have hgcs : Impl.Forms.Branch.gcsPushAt s'.regs = false := by
        rw [e']; exact IsaWitness.Release.Export.ExcCallOk.gcsPushAtOff hgcs0
      obtain ⟨t1, hok, u', ⟨-, uk⟩, ht, -⟩ := bl_prog_run_K x s' hgcs
        (fun st => StepReady st ∧ UserKeptV1 sX.regs st.regs)
        (fun st h1 _ => ⟨IsaWitness.Std.UserView.CycleReads.stepReady_same_regs
          (s := { sX with regs := (Register.Branchtypetaken.set .BranchType_DIRCALL
            (Register.R30.set (Impl.Forms.Branch.BL.returnAddress sX.regs)
              (Register.SEE.set Impl.Forms.Branch.BL.form.seeIndex sX.regs))) })
          (by rw [h1, e']; rfl) hWK, by rw [h1, e']; uk_rfl⟩)
        (fun st op ⟨hs, hu⟩ => by
          obtain ⟨t2, run, mem, tags, ev, -, rest⟩ :=
            IsaWitness.ModelIface.Arch.S3ProfileOff.Facts.profileOff st op hs.off hs.user
          have dbg :=
            IsaWitness.ModelIface.Arch.S3ProfileOff.Facts.call_profile_readinessDebug_of_off
              hs.off op run
          exact ⟨t2, run, IsaWitness.Std.UserView.CycleExecuteFrames.stepReady_of_quiet hs mem
            tags ev rest dbg,
            userKeptV1_trans hu ⟨userKept_of_ambient rest, extraKept_of_ambient rest⟩⟩)
      exact ⟨t1, hrun.trans hok, by rw [ht]; exact userKeptV1_trans uk (by uk_rfl)⟩
    obtain ⟨hcs, _, harm⟩ := hform
    rcases harm with ⟨hd, rfl⟩ | ⟨d0, c0', e, hd0, hc0', _, herr, _⟩
    · obtain ⟨t1, hok, hk1⟩ := runK d hd cs hcs
      have hmid' : (cs.prog real d.fields).run sExec = .ok () sMid := by
        rcases hmid with h | ⟨h, _⟩
        · exact h
        · rw [hok] at h; cases h
      rw [hok] at hmid'
      cases hmid'
      exact userKeptV1_cycle hproj hPS hs0 hk1 (hend' hok)
    · obtain ⟨_, hok, _⟩ := runK d0 hd0 c0' hc0'
      rw [hok] at herr
      cases herr

/-- **`CBNZ` keeps the card frame** (`UserKeptV1`; twin of `cbnz_gpr_K`). -/
theorem cbnz_userV1_K {Q : ∀ {α : Type}, State → Call α → Prop} {V : Prog → Prop}
    (I : IsaWitness.Forms.Api.Instance Q V) (hI : I.data = IsaWitness.Forms.Export.data)
    [IsaWitness.Forms.Export.Inventory.MissingSysValid Q V]
    [IsaWitness.ModelIface.ModelFacts.ForArch]
    [IsaWitness.ModelIface.Arch.S3Fetch.Facts]
    [IsaWitness.ModelIface.ModelFacts.Kit.Memory.Internal.Security.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.Facts.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.PropsWalk.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchWord.Facts]
    [IsaWitness.ModelIface.Step.S3ExecSet.Facts]
    [IsaWitness.ModelIface.Step.S3ExecChain.Facts]
    [IsaWitness.ModelIface.Step.S3MemHelpers.Facts]
    [IsaWitness.ModelIface.ModelFacts.Add.PairReads.Facts]
    [IsaWitness.ModelIface.Step.S3Undef.Facts]
    [IsaWitness.ModelIface.Arch.S3ProfileOff.Facts]
    [IsaWitness.ModelIface.Step.StepFacts]
    [IsaWitness.ModelIface.ModelFacts.Model.LocFrame.Restore.Facts]
    {real : Type} [SailReal real] [SailReal.Laws real]
    {inv : InventoryWitnesses} {s t : State} {c0 : Translate.Cfg} {acc : AccessDescriptor}
    (hCL : IsaWitness.Std.ArchFacts.CfgAtControlLocal)
    (hS4 : IsaWitness.Std.Cycle.s4_fetchInstr_stmt)
    (hP : PrimNoSee) (hClean : CanonSeeClean (IsaWitness.Forms.Export.Inventory.canon I hI))
    (hDraws : ∀ (f : Form) (W : FormWitness f), (IsaWitness.Forms.Export.Inventory.canon I hI) f =
        some W →
      ∀ (cs : Case W.spec.Fields), cs ∈ W.spec.cases → ∀ x, (cs.prog real x).DrawsSafe)
    (H : S3HypFullG (IsaWitness.Forms.Export.Inventory.canon I hI) inv s c0 acc)
    (hcyc : InstrCycle real inv s t) (hs0 : s.regs.PSTATE.EL = 0#2)
    (w : BitVec 32)
    (hfw : ∀ w' sF, __FetchInstr s.regs._PC s = .ok (.__A64, w') sF → w' = w)
    (hcf : classifyForm w = some Impl.Forms.Branch.CBNZ.form)
    (x : Impl.Forms.Branch.CBNZ.Fields) (hx : Impl.Forms.Branch.CBNZ.encode x = w)
    (hbti : ∀ s0 : State, (∃ sF drawn, ReachExec s sF s0 drawn w) →
      ∀ s' : State, s'.regs = Register.SEE.set Impl.Forms.Branch.CBNZ.form.seeIndex s0.regs →
        btiFault s' = false)
    (hend : ∀ (sX sExec sMid : State) (d : DecodedForm inv) (cs : Case d.witness.spec.Fields),
      ExecForm real inv w sX sExec d cs → (∃ sF drawn, ReachExec s sF sX drawn w) →
      (cs.prog real d.fields).run sExec = .ok () sMid →
      ∀ l : Loc, (∀ y ∈ InstrFrame.endFp, y.overlaps l = false) →
        Agree [l] sMid.regs t.regs) :
    UserKeptV1 s.regs t.regs := by
  obtain ⟨_, hout, hnexc, _⟩ := hcyc
  cases hout with
  | exc cls h => exact absurd h (hnexc cls)
  | instr w' sFetch sX sExec sMid d cs hform hfetch hexec hmid hendp _ =>
    have hw : w' = w := hfw w' sFetch hfetch
    subst hw
    have hreach0 := hexec
    obtain ⟨sF, drawn, hre⟩ := hexec
    have hproj : projRegs sExec = projRegs s :=
      IsaWitness.Release.Export.Proof.projRegs_of_execForm hCL hS4 hP hClean hDraws H hre hform
    have hend' := hend sX sExec sMid d cs hform hreach0
    have hshape := fun (d' : DecodedForm inv) (hd' : classify inv w' = some d')
        (c' : Case d'.witness.spec.Fields) (hc' : c' ∈ d'.witness.spec.cases) =>
      case_transfer I hI (real := real) H.invCanon _ Impl.Forms.Branch.CBNZ.data rfl w' hcf x hx
        (BtiShape Impl.Forms.Branch.CBNZ.form.seeIndex []
          (Impl.Forms.Branch.Compare.program false x.sf x.Rt x.imm19))
        (btiCases_shapeG Impl.Forms.Branch.CBNZ.exec Impl.Forms.Branch.CBNZ.form.seeIndex [] x _
          rfl real) d' hd' c' hc'
    have hb0 := hbti sX hreach0
    have hR0 : StepReady sX :=
      (IsaWitness.Std.SveV1.sveFetchFrame (reachFetchHyp H) hre H.memCfg).1.1
    have hPS : sX.regs.PSTATE = s.regs.PSTATE := (reach_regs hS4 H hre).2.2
    obtain ⟨-, -, eu, -, -⟩ := site_mem Impl.Forms.Branch.CBNZ.form.seeIndex H hre
    have hSR : StepReady
        { sX with regs := Register.SEE.set Impl.Forms.Branch.CBNZ.form.seeIndex sX.regs } :=
      eu.1.1.1.1
    have hWK := IsaWitness.Export.BranchWriteKeep.stepReady_dir sX
      Impl.Forms.Branch.CBNZ.form.seeIndex .BranchType_DIR (fun h => by cases h) hR0
    have runK : ∀ (d' : DecodedForm inv) (hd' : classify inv w' = some d')
        (c' : Case d'.witness.spec.Fields) (hc' : c' ∈ d'.witness.spec.cases),
        ∃ t1, (c'.prog real d'.fields).run sX = .ok () t1 ∧ UserKeptV1 sX.regs t1.regs := by
      intro d' hd' c' hc'
      obtain ⟨s', hrun, e', m'⟩ := btiShape_run _ _ _ _ (hshape d' hd' c' hc') sX hb0
      obtain ⟨t1, hok, u', ⟨-, uk⟩, -, htk, hnt⟩ :=
        compare_prog_run_K false x.sf x.Rt x.imm19 s'
        (fun st => StepReady st ∧ UserKeptV1 sX.regs st.regs)
        (fun st h1 _ => ⟨IsaWitness.Std.UserView.CycleReads.stepReady_same_regs
          (s := { sX with regs := (Register.SEE.set Impl.Forms.Branch.CBNZ.form.seeIndex
            sX.regs) }) (by rw [h1, e']) hSR, by rw [h1, e']; uk_rfl⟩)
        (fun st h1 _ => ⟨IsaWitness.Std.UserView.CycleReads.stepReady_same_regs
          (s := { sX with regs := (Register.Branchtypetaken.set .BranchType_DIR
            (Register.SEE.set Impl.Forms.Branch.CBNZ.form.seeIndex sX.regs)) })
            (by rw [h1, e']) hWK, by rw [h1, e']; uk_rfl⟩)
        (fun st op ⟨hs, hu⟩ => by
          obtain ⟨t2, run, mem, tags, ev, -, rest⟩ :=
            IsaWitness.ModelIface.Arch.S3ProfileOff.Facts.profileOff st op hs.off hs.user
          have dbg :=
            IsaWitness.ModelIface.Arch.S3ProfileOff.Facts.call_profile_readinessDebug_of_off
              hs.off op run
          exact ⟨t2, run, IsaWitness.Std.UserView.CycleExecuteFrames.stepReady_of_quiet hs mem
            tags ev rest dbg,
            userKeptV1_trans hu ⟨userKept_of_ambient rest, extraKept_of_ambient rest⟩⟩)
      refine ⟨t1, hrun.trans hok, ?_⟩
      cases hc : (IsZero (Impl.Forms.Branch.Compare.operand x.sf x.Rt.toNat s'.regs) == false)
      · rw [hnt hc]; exact uk
      · rw [htk hc]; exact userKeptV1_trans uk (by uk_rfl)
    obtain ⟨hcs, _, harm⟩ := hform
    rcases harm with ⟨hd, rfl⟩ | ⟨d0, c0', e, hd0, hc0', _, herr, _⟩
    · obtain ⟨t1, hok, hk1⟩ := runK d hd cs hcs
      have hmid' : (cs.prog real d.fields).run sExec = .ok () sMid := by
        rcases hmid with h | ⟨h, _⟩
        · exact h
        · rw [hok] at h; cases h
      rw [hok] at hmid'
      cases hmid'
      exact userKeptV1_cycle hproj hPS hs0 hk1 (hend' hok)
    · obtain ⟨_, hok, _⟩ := runK d0 hd0 c0' hc0'
      rw [hok] at herr
      cases herr

end CertiFFI.Card.Rules.Release.Export.KitBranch
