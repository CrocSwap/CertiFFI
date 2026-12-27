/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Rules.Release.Export.KitBranchFrame
public import CertiFFI.Card.Rules.Release.Export.CardCycle

/-!
# `Release.Export.CardBranchArm`: progress arms for `B`, `B.cond`, `CBZ` (Cards 2 gap 5)

Doug D2034, Cards 2 Plan 1. The `FormRunOkAt` arms for the direct branches, as `CardRegArm.regArm`
for register forms: from any reachable executing state of the word, the classified form's case
runs normally (taken or not) and keeps `UserKeptV1`, so `PSTATE.EL` stays the start's EL0; the
SEE-retry route cannot happen, since the first classified case never raises. The runs are
`KitBranchFrame`'s (`b_prog_run_K`, `cond_prog_run_K`, `compare_prog_run_K`).
-/

open IsaWitness.Release.Export.SvebM1b (BtiShape)
open IsaWitness.Release.Export.SvebM1b (reachFetchHyp reach_regs site_mem)
@[expose] public noncomputable section
open CertiFFI.Card.Rules.Release.Export.CardCycle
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

/-- **`B imm26` progress arm** (Cards 2 gap 5): every reachable execution of the word's case runs
normally and stays at EL0 (`FormRunOkAt`). The case keeps `UserKeptV1` from the executing state,
whose `PSTATE` is the start's (EL0). -/
theorem bArm {Q : ∀ {α : Type}, State → Call α → Prop} {V : Prog → Prop}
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
    {inv : InventoryWitnesses} {s : State} {canon : InventoryWitnesses} {c0 : Translate.Cfg}
    {acc : AccessDescriptor}
    (hcanon : ∀ f W, inv f = some W → (IsaWitness.Forms.Export.Inventory.canon I hI) f = some W)
    (hS4 : IsaWitness.Std.Cycle.s4_fetchInstr_stmt)
    (H : S3HypFullG canon inv s c0 acc)
    (w : BitVec 32)
    (hcf : classifyForm w = some Impl.Forms.Branch.B.form)
    (x : BitVec 26) (hx : Impl.Forms.Branch.B.encode x = w)
    (hbti : ∀ sF sX drawn, ReachExec s sF sX drawn w →
      ∀ s' : State, s'.regs = Register.SEE.set Impl.Forms.Branch.B.form.seeIndex sX.regs →
        btiFault s' = false) :
    CertiFFI.Card.Rules.Release.Export.CardCycle.FormRunOkAt real inv s w := by
  intro sF sX sExec drawn d cs hre hform
  have hshape := fun (d' : DecodedForm inv) (hd' : classify inv w = some d')
      (c' : Case d'.witness.spec.Fields) (hc' : c' ∈ d'.witness.spec.cases) =>
    case_transfer I hI (real := real) hcanon _ Impl.Forms.Branch.B.data rfl w hcf x hx
      (BtiShape Impl.Forms.Branch.B.form.seeIndex [] (Impl.Forms.Branch.B.program x))
      (btiCases_shapeG Impl.Forms.Branch.B.exec Impl.Forms.Branch.B.form.seeIndex [] x _
        rfl real) d' hd' c' hc'
  have hb0 := hbti sF sX drawn hre
  have hR0 : StepReady sX :=
    (IsaWitness.Std.SveV1.sveFetchFrame (reachFetchHyp H) hre H.memCfg).1.1
  have hWK := IsaWitness.Export.BranchWriteKeep.stepReady_dir sX
    Impl.Forms.Branch.B.form.seeIndex .BranchType_DIR (fun h => by cases h) hR0
  have runK : ∀ (d' : DecodedForm inv) (hd' : classify inv w = some d')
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
  have hEL : ∀ t1 : State, UserKeptV1 sX.regs t1.regs → t1.regs.PSTATE.EL = 0#2 :=
    fun t1 hk => hk.1.2.1.trans ((congrArg (·.EL) (reach_regs hS4 H hre).2.2).trans H.ready.el0)
  obtain ⟨hcs, _, harm⟩ := hform
  rcases harm with ⟨hd, rfl⟩ | ⟨d0, c0', e, hd0, hc0', _, herr, _⟩
  · obtain ⟨t1, hok, hk1⟩ := runK d hd cs hcs
    exact ⟨t1, hok, hEL t1 hk1⟩
  · obtain ⟨_, hok, _⟩ := runK d0 hd0 c0' hc0'
    rw [hok] at herr
    cases herr

/-- **`B.cond` progress arm** (Cards 2 gap 5): every reachable execution of the word's case runs
normally and stays at EL0 (`FormRunOkAt`). The case keeps `UserKeptV1` from the executing state,
whose `PSTATE` is the start's (EL0). -/
theorem bcondArm {Q : ∀ {α : Type}, State → Call α → Prop} {V : Prog → Prop}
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
    {inv : InventoryWitnesses} {s : State} {canon : InventoryWitnesses} {c0 : Translate.Cfg}
    {acc : AccessDescriptor}
    (hcanon : ∀ f W, inv f = some W → (IsaWitness.Forms.Export.Inventory.canon I hI) f = some W)
    (hS4 : IsaWitness.Std.Cycle.s4_fetchInstr_stmt)
    (H : S3HypFullG canon inv s c0 acc)
    (w : BitVec 32)
    (hcf : classifyForm w = some Impl.Forms.Branch.BCond.form)
    (x : Impl.Forms.Branch.BCond.Fields) (hx : Impl.Forms.Branch.BCond.encode x = w)
    (hbti : ∀ sF sX drawn, ReachExec s sF sX drawn w →
      ∀ s' : State, s'.regs = Register.SEE.set Impl.Forms.Branch.BCond.form.seeIndex sX.regs →
        btiFault s' = false) :
    CertiFFI.Card.Rules.Release.Export.CardCycle.FormRunOkAt real inv s w := by
  intro sF sX sExec drawn d cs hre hform
  have hshape := fun (d' : DecodedForm inv) (hd' : classify inv w = some d')
      (c' : Case d'.witness.spec.Fields) (hc' : c' ∈ d'.witness.spec.cases) =>
    case_transfer I hI (real := real) hcanon _ Impl.Forms.Branch.BCond.data rfl w hcf x hx
      (BtiShape Impl.Forms.Branch.BCond.form.seeIndex []
        (Impl.Forms.Branch.Cond.program x.cond x.imm19))
      (btiCases_shapeG Impl.Forms.Branch.BCond.exec Impl.Forms.Branch.BCond.form.seeIndex [] x _
        rfl real) d' hd' c' hc'
  have hb0 := hbti sF sX drawn hre
  have hR0 : StepReady sX :=
    (IsaWitness.Std.SveV1.sveFetchFrame (reachFetchHyp H) hre H.memCfg).1.1
  obtain ⟨-, -, eu, -, -⟩ := site_mem Impl.Forms.Branch.BCond.form.seeIndex H hre
  have hSR : StepReady
      { sX with regs := Register.SEE.set Impl.Forms.Branch.BCond.form.seeIndex sX.regs } :=
    eu.1.1.1.1
  have hWK := IsaWitness.Export.BranchWriteKeep.stepReady_dir sX
    Impl.Forms.Branch.BCond.form.seeIndex .BranchType_DIR (fun h => by cases h) hR0
  have runK : ∀ (d' : DecodedForm inv) (hd' : classify inv w = some d')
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
  have hEL : ∀ t1 : State, UserKeptV1 sX.regs t1.regs → t1.regs.PSTATE.EL = 0#2 :=
    fun t1 hk => hk.1.2.1.trans ((congrArg (·.EL) (reach_regs hS4 H hre).2.2).trans H.ready.el0)
  obtain ⟨hcs, _, harm⟩ := hform
  rcases harm with ⟨hd, rfl⟩ | ⟨d0, c0', e, hd0, hc0', _, herr, _⟩
  · obtain ⟨t1, hok, hk1⟩ := runK d hd cs hcs
    exact ⟨t1, hok, hEL t1 hk1⟩
  · obtain ⟨_, hok, _⟩ := runK d0 hd0 c0' hc0'
    rw [hok] at herr
    cases herr

/-- **`CBZ` progress arm** (Cards 2 gap 5): every reachable execution of the word's case runs
normally and stays at EL0 (`FormRunOkAt`). The case keeps `UserKeptV1` from the executing state,
whose `PSTATE` is the start's (EL0). -/
theorem cbzArm {Q : ∀ {α : Type}, State → Call α → Prop} {V : Prog → Prop}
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
    {inv : InventoryWitnesses} {s : State} {canon : InventoryWitnesses} {c0 : Translate.Cfg}
    {acc : AccessDescriptor}
    (hcanon : ∀ f W, inv f = some W → (IsaWitness.Forms.Export.Inventory.canon I hI) f = some W)
    (hS4 : IsaWitness.Std.Cycle.s4_fetchInstr_stmt)
    (H : S3HypFullG canon inv s c0 acc)
    (w : BitVec 32)
    (hcf : classifyForm w = some Impl.Forms.Branch.CBZ.form)
    (x : Impl.Forms.Branch.CBZ.Fields) (hx : Impl.Forms.Branch.CBZ.encode x = w)
    (hbti : ∀ sF sX drawn, ReachExec s sF sX drawn w →
      ∀ s' : State, s'.regs = Register.SEE.set Impl.Forms.Branch.CBZ.form.seeIndex sX.regs →
        btiFault s' = false) :
    CertiFFI.Card.Rules.Release.Export.CardCycle.FormRunOkAt real inv s w := by
  intro sF sX sExec drawn d cs hre hform
  have hshape := fun (d' : DecodedForm inv) (hd' : classify inv w = some d')
      (c' : Case d'.witness.spec.Fields) (hc' : c' ∈ d'.witness.spec.cases) =>
    case_transfer I hI (real := real) hcanon _ Impl.Forms.Branch.CBZ.data rfl w hcf x hx
      (BtiShape Impl.Forms.Branch.CBZ.form.seeIndex []
        (Impl.Forms.Branch.Compare.program true x.sf x.Rt x.imm19))
      (btiCases_shapeG Impl.Forms.Branch.CBZ.exec Impl.Forms.Branch.CBZ.form.seeIndex [] x _
        rfl real) d' hd' c' hc'
  have hb0 := hbti sF sX drawn hre
  have hR0 : StepReady sX :=
    (IsaWitness.Std.SveV1.sveFetchFrame (reachFetchHyp H) hre H.memCfg).1.1
  obtain ⟨-, -, eu, -, -⟩ := site_mem Impl.Forms.Branch.CBZ.form.seeIndex H hre
  have hSR : StepReady
      { sX with regs := Register.SEE.set Impl.Forms.Branch.CBZ.form.seeIndex sX.regs } :=
    eu.1.1.1.1
  have hWK := IsaWitness.Export.BranchWriteKeep.stepReady_dir sX
    Impl.Forms.Branch.CBZ.form.seeIndex .BranchType_DIR (fun h => by cases h) hR0
  have runK : ∀ (d' : DecodedForm inv) (hd' : classify inv w = some d')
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
  have hEL : ∀ t1 : State, UserKeptV1 sX.regs t1.regs → t1.regs.PSTATE.EL = 0#2 :=
    fun t1 hk => hk.1.2.1.trans ((congrArg (·.EL) (reach_regs hS4 H hre).2.2).trans H.ready.el0)
  obtain ⟨hcs, _, harm⟩ := hform
  rcases harm with ⟨hd, rfl⟩ | ⟨d0, c0', e, hd0, hc0', _, herr, _⟩
  · obtain ⟨t1, hok, hk1⟩ := runK d hd cs hcs
    exact ⟨t1, hok, hEL t1 hk1⟩
  · obtain ⟨_, hok, _⟩ := runK d0 hd0 c0' hc0'
    rw [hok] at herr
    cases herr

/-- **`CBNZ` progress arm** (Cards 2 gap 5): every reachable execution of the word's case runs
normally and stays at EL0 (`FormRunOkAt`). The case keeps `UserKeptV1` from the executing state,
whose `PSTATE` is the start's (EL0). -/
theorem cbnzArm {Q : ∀ {α : Type}, State → Call α → Prop} {V : Prog → Prop}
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
    {inv : InventoryWitnesses} {s : State} {canon : InventoryWitnesses} {c0 : Translate.Cfg}
    {acc : AccessDescriptor}
    (hcanon : ∀ f W, inv f = some W → (IsaWitness.Forms.Export.Inventory.canon I hI) f = some W)
    (hS4 : IsaWitness.Std.Cycle.s4_fetchInstr_stmt)
    (H : S3HypFullG canon inv s c0 acc)
    (w : BitVec 32)
    (hcf : classifyForm w = some Impl.Forms.Branch.CBNZ.form)
    (x : Impl.Forms.Branch.CBNZ.Fields) (hx : Impl.Forms.Branch.CBNZ.encode x = w)
    (hbti : ∀ sF sX drawn, ReachExec s sF sX drawn w →
      ∀ s' : State, s'.regs = Register.SEE.set Impl.Forms.Branch.CBNZ.form.seeIndex sX.regs →
        btiFault s' = false) :
    CertiFFI.Card.Rules.Release.Export.CardCycle.FormRunOkAt real inv s w := by
  intro sF sX sExec drawn d cs hre hform
  have hshape := fun (d' : DecodedForm inv) (hd' : classify inv w = some d')
      (c' : Case d'.witness.spec.Fields) (hc' : c' ∈ d'.witness.spec.cases) =>
    case_transfer I hI (real := real) hcanon _ Impl.Forms.Branch.CBNZ.data rfl w hcf x hx
      (BtiShape Impl.Forms.Branch.CBNZ.form.seeIndex []
        (Impl.Forms.Branch.Compare.program false x.sf x.Rt x.imm19))
      (btiCases_shapeG Impl.Forms.Branch.CBNZ.exec Impl.Forms.Branch.CBNZ.form.seeIndex [] x _
        rfl real) d' hd' c' hc'
  have hb0 := hbti sF sX drawn hre
  have hR0 : StepReady sX :=
    (IsaWitness.Std.SveV1.sveFetchFrame (reachFetchHyp H) hre H.memCfg).1.1
  obtain ⟨-, -, eu, -, -⟩ := site_mem Impl.Forms.Branch.CBNZ.form.seeIndex H hre
  have hSR : StepReady
      { sX with regs := Register.SEE.set Impl.Forms.Branch.CBNZ.form.seeIndex sX.regs } :=
    eu.1.1.1.1
  have hWK := IsaWitness.Export.BranchWriteKeep.stepReady_dir sX
    Impl.Forms.Branch.CBNZ.form.seeIndex .BranchType_DIR (fun h => by cases h) hR0
  have runK : ∀ (d' : DecodedForm inv) (hd' : classify inv w = some d')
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
  have hEL : ∀ t1 : State, UserKeptV1 sX.regs t1.regs → t1.regs.PSTATE.EL = 0#2 :=
    fun t1 hk => hk.1.2.1.trans ((congrArg (·.EL) (reach_regs hS4 H hre).2.2).trans H.ready.el0)
  obtain ⟨hcs, _, harm⟩ := hform
  rcases harm with ⟨hd, rfl⟩ | ⟨d0, c0', e, hd0, hc0', _, herr, _⟩
  · obtain ⟨t1, hok, hk1⟩ := runK d hd cs hcs
    exact ⟨t1, hok, hEL t1 hk1⟩
  · obtain ⟨_, hok, _⟩ := runK d0 hd0 c0' hc0'
    rw [hok] at herr
    cases herr

end CertiFFI.Card.Rules.Release.Export.KitBranch
