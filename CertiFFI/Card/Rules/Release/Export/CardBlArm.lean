/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Rules.Release.Export.CardBranchArm

/-!
# `Release.Export.CardBlArm`: the progress arm for `BL` (Cards 2 Plan 2)

Doug D2034, Cards 2 Plan 2 (the example’s `BL` call sites). The `FormRunOkAt` arm for
`BL imm26`, as `CardBranchArm.bArm` for `B`: from any reachable executing state of the word, the
classified form's case runs normally and keeps `UserKeptV1` (so `PSTATE.EL` stays the start's EL0).
The link write touches only `X30` (outside the card frame); GCS is off at EL0 (`ExcCallOk.gcsOff`),
so the push branch is not taken. The run is `KitBranchRun.bl_prog_run_K`, as in
`KitBranchFrame.bl_userV1_K`. The call itself (what the callee does) is `CallRule.callRule`'s.
-/

open IsaWitness.Release.Export.SvebM1b (BtiShape)
open IsaWitness.Release.Export.SvebM1b (reachFetchHyp reach_regs site_mem)
@[expose] public noncomputable section
open CertiFFI.Card.Rules.Release.Export.CardCycle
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

/-- **`BL imm26` progress arm** (Cards 2 Plan 2): every reachable execution of the word's case runs
normally and stays at EL0 (`FormRunOkAt`). The case keeps `UserKeptV1` from the executing state,
whose `PSTATE` is the start's (EL0). -/
theorem blArm {Q : ∀ {α : Type}, State → Call α → Prop} {V : Prog → Prop}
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
    (hcf : classifyForm w = some Impl.Forms.Branch.BL.form)
    (x : BitVec 26) (hx : Impl.Forms.Branch.BL.encode x = w)
    (hbti : ∀ sF sX drawn, ReachExec s sF sX drawn w →
      ∀ s' : State, s'.regs = Register.SEE.set Impl.Forms.Branch.BL.form.seeIndex sX.regs →
        btiFault s' = false) :
    CertiFFI.Card.Rules.Release.Export.CardCycle.FormRunOkAt real inv s w := by
  intro sF sX sExec drawn d cs hre hform
  have hshape := fun (d' : DecodedForm inv) (hd' : classify inv w = some d')
      (c' : Case d'.witness.spec.Fields) (hc' : c' ∈ d'.witness.spec.cases) =>
    case_transfer I hI (real := real) hcanon _ Impl.Forms.Branch.BL.data rfl w hcf x hx
      (BtiShape Impl.Forms.Branch.BL.form.seeIndex [] (Impl.Forms.Branch.BL.program x))
      (btiCases_shapeG Impl.Forms.Branch.BL.exec Impl.Forms.Branch.BL.form.seeIndex [] x _
        rfl real) d' hd' c' hc'
  have hb0 := hbti sF sX drawn hre
  have hR0 : StepReady sX :=
    (IsaWitness.Std.SveV1.sveFetchFrame (reachFetchHyp H) hre H.memCfg).1.1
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
  have runK : ∀ (d' : DecodedForm inv) (hd' : classify inv w = some d')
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
