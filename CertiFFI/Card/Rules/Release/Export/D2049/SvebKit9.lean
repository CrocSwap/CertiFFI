/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.FormInventory
public import CertiFFI.Card.Tests.State.CardW11
public import CertiFFI.Card.Rules.Release.Export.SvebStepHyps
public import CertiFFI.Card.Rules.Release.Export.SvebCardKit
public import CertiFFI.Card.Rules.Release.Export.SvebBtypeEnd
public import CertiFFI.Card.Rules.Release.Export.CanonDraws
/-!
# IsaWitness.Release.Export.D2049.SvebKit9: D2049 joint witnesses (Doug D2189), batch 9

`hend_of` / `kit_hend_of` at the concrete readable start `W11.st` (word `0x91000000`, `ADD X0,
X0, #0`), generic in the real carrier under the `Laws` allowlist. The S3 bundle is
`start_of_entry_W11`'s `Start`; the cycle is `CardW11.userCycle_w11` (its `__TopLevel` run and
its `.instr` outcome, the exception outcome being excluded by the cycle itself); the executed
word is the code word (`fetch_ok_of_reach`); the program run is `ok` by the ADD arm
(`CardRegArm.regArm`, as in `CardW11`).
-/
@[expose] public noncomputable section
open IsaWitness.Release.Export.FormInventory
open CertiFFI.Card.Rules.Release.Export.CanonDraws
open CertiFFI.Card.Rules.Release.Export.CardCycle
open CertiFFI.Card.Rules.Release.Export.CardRegArm
open CertiFFI.Card.Rules.Release.Export.CardW11
open CertiFFI.Card.Rules.Release.Export.CodeFetchView
open CertiFFI.Card.Rules.Release.Export.CycleKeepsUserSplitPL
open CertiFFI.Card.Rules.Release.Export.CycleKeepsUserSplitPLWitness
open CertiFFI.Card.Rules.Release.Export.CycleKeepsUserSplitPT
open CertiFFI.Card.Rules.Release.Export.S3Rebuild.Start
open CertiFFI.Card.Rules.Release.Export.S3RebuildCfg
open CertiFFI.Card.Rules.Release.Export.SvebM1b
open CertiFFI.Card.Tests.State.W11
namespace CertiFFI.Card.Rules.Release.Export.D2049.SvebKit9
open CertiFFI.Card.Tests.State
open IsaWitness.Release.Export.CodeFetchView (codeWord)
set_option autoImplicit false
set_option linter.unusedVariables false
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.UserView
open IsaWitness.ModelIface.Model IsaWitness.Std.Translate IsaWitness.Std.Release
open ArmFull ArmFull.Functions
open CertiFFI.Card.Tests.State.W11 CertiFFI.Card.Rules.Release.Export.CodeFetchView
open IsaWitness.Std.Cycle.InstrFrame CertiFFI.Card.Rules.Release.Export.CycleKeepsUserOk
open CertiFFI.Card.Rules.Release.Export.CycleKeepsUserSplitPL CertiFFI.Card.Rules.Release.Export.CycleKeepsUserSplitPT
open CertiFFI.Card.Rules.Release.Export.S3RebuildCfg CertiFFI.Card.Rules.Release.Export.S3Rebuild
open CertiFFI.Card.Rules.Release.Export.S3RebuildStartW11
open CertiFFI.Card.Rules.Release.Export.CardCycle CertiFFI.Card.Rules.Release.Export.CardCore
open IsaWitness.Release.Export.FormInventory (fullInventory)

local instance : IsaWitness.ModelIface.Step.StepFacts := IsaWitness.Std.SveV1.stepSupplier
local instance : IsaWitness.Cycle.Proof.S3V2Top.Leaves := IsaWitness.Release.s3V2Leaves_of_remaining
local instance : IsaWitness.Cycle.Proof.S3V2Top.Facts fullInventory :=
  IsaWitness.Release.s3V2Facts_of_remaining IsaWitness.Release.Export.FormInventory.fullInstance rfl

/-- The joint `hend_of` hypotheses at `W11.st`. -/
theorem w_hend_of : ∀ {real : Type} [SailReal real] [SailReal.Laws real],
    ∃ (canon : InventoryWitnesses), IsaWitness.Cycle.Proof.S3V2Top.Facts canon ∧
    IsaWitness.Cycle.Proof.S3V2Top.Leaves ∧
    ∃ (_ : IsaWitness.ModelIface.ModelFacts.ForArch),
    IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.RestoreAlg.Facts ∧
    IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.RestoreCompose.Facts ∧
    IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.RestoreComposeMono.Facts ∧
    IsaWitness.ModelIface.ModelFacts.Model.EndOfDecode.Facts ∧
    IsaWitness.ModelIface.Arch.ArchFacts.Debug.Internal.Off.Pmu.Facts ∧
    IsaWitness.ModelIface.Step.UserEndFrame.Facts ∧
    IsaWitness.ModelIface.ModelFacts.Model.LocFrame.Restore.Facts ∧
    ∃ (inv : InventoryWitnesses) (s t : State) (c : Translate.Cfg) (acc : AccessDescriptor)
      (w : BitVec 32),
      S3HypFullG canon inv s c acc ∧ CfgScope s ∧ WitnessedRetry inv s c acc ∧
      S3RunScope real @LandScopeQ357S inv s ∧
      (__TopLevel (real := real) () : SailM Unit) s = .ok () t ∧
      ∃ (sX sExec sMid : State) (d : DecodedForm inv) (cs : Case d.witness.spec.Fields),
        ExecForm real inv w sX sExec d cs ∧ (∃ sF drawn, ReachExec s sF sX drawn w) ∧
        (cs.prog real d.fields).run sExec = .ok () sMid ∧
        ∃ l : Loc, ∀ y ∈ InstrFrame.endFp, y.overlaps l = false := by
  intro real _ _
  haveI := IsaWitness.Export.S3Fetch.facts
  obtain ⟨c, acc, sF0, B⟩ := CertiFFI.Card.Rules.Release.Export.S3RebuildStartW11.start_of_entry_W11 real
  obtain ⟨t, hcyc⟩ := CertiFFI.Card.Rules.Release.Export.CardW11.userCycle_w11 real
  have hst := CertiFFI.Card.Rules.Release.Export.CycleKeepsUserSplitPLWitness.seeReset_st
  have H := B.H
  have hcs := B.hcs
  have hWR := B.hWR
  have hRS := B.hRS
  have hc : InstrCycle real fullInventory (seeReset st) t := hcyc
  rw [hst] at H hcs hWR hRS hc
  obtain ⟨htop, hout, hnoexc, -⟩ := hc
  have hpc : st.regs._PC = 0#64 := by decide +kernel
  have hIn : InScope st st.regs._PC acc c := by cases H.tr <;> assumption
  have sc : IsaWitness.ModelIface.Arch.S3Fetch.FetchScopeF st :=
    ⟨H.ready.el0, H.ready.aarch64, H.hnoIllegal, by rw [hpc]; decide,
      H.ready.cfg.debugOff.mdscr.1, ⟨acc, c, H.hacc, hIn⟩⟩
  have hw : codeWord 0x00#8 0x00#8 0x00#8 0x91#8 = 0x91000000#32 := by decide
  have hfw : fetchWord? st st.regs._PC = some 0x91000000#32 := by
    rw [← hw]; exact fetchWord_of_code code_st
  have runOk : FormRunOkAt real fullInventory st 0x91000000#32 := by
    haveI := IsaWitness.Export.S3Fetch.facts
    haveI := IsaWitness.Release.Export.FormInventory.formsOpen
    haveI := IsaWitness.Release.missingSysStep_inst
    have hS4 := IsaWitness.Export.S4.s4_fetchInstr
    have hbt : st.regs.PSTATE.BTYPE = 0#2 := by decide +kernel
    exact CertiFFI.Card.Rules.Release.Export.CardRegArm.regArm
        (IsaWitness.Forms.Export.instance (Q := @CensusEncQV2)
          (V := IsaWitness.Release.Export.FormInventory.quiet)) rfl
        (fun _ _ h => h) _ IsaWitness.Forms.Impl.Forms.AddSubImm.Add.data rfl st 0x91000000#32
        (by decide +kernel) _ _ [3921, 3922, 3923]
        (IsaWitness.Forms.Impl.Forms.AddSubImm.writeResult false false
          CertiFFI.Card.Rules.Release.Export.CardW11.addX)
        (IsaWitness.Forms.Impl.Forms.AddSubImm.resultFootprint false
          CertiFFI.Card.Rules.Release.Export.CardW11.addX)
        CertiFFI.Card.Rules.Release.Export.CardW11.addX CertiFFI.Card.Rules.Release.Export.CardW11.encode_addX
        (CertiFFI.Card.Rules.Release.Export.SvebM1b.btiCases_shape _ _ _
          CertiFFI.Card.Rules.Release.Export.CardW11.addX _ _ _
          (CertiFFI.Card.Rules.Release.Export.KitL1.addSubImm_prog false false CertiFFI.Card.Rules.Release.Export.CardW11.addX)
          real)
        (CertiFFI.Card.Rules.Release.Export.CardW11.addImm_el CertiFFI.Card.Rules.Release.Export.CardW11.addX)
        (fun _ _ _ reach s' hs' => by
          have h := CertiFFI.Card.Rules.Release.Export.SvebM1b.site_bti hS4
            IsaWitness.Forms.Impl.Forms.AddSubImm.Add.form.seeIndex H reach hbt
          unfold btiFault at h ⊢; rw [hs']; exact h)
        hS4 H
  cases hout with
  | exc cls h => exact absurd h (hnoexc cls)
  | instr w sFetch sX sExec sMid d cs hform hfetch hexec hmid hend hfin =>
    obtain ⟨sF, drawn, s4, hRF, hF, hmidR⟩ := hexec
    obtain ⟨sF', h4⟩ := IsaWitness.Cycle.Proof.S3V2.PartFetch.fetch_ok_of_reach H hRF hfw sc
    rw [h4] at hF
    cases hF
    obtain ⟨sMid', hrun, -⟩ := runOk sF sX sExec drawn d cs ⟨s4, hRF, h4, hmidR⟩ hform
    exact ⟨fullInventory, inferInstance, inferInstance, inferInstance, inferInstance,
      inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
      fullInventory, st, t, c, acc, _, H, hcs, hWR, hRS, htop, sX, sExec, sMid', d, cs, hform,
      ⟨sF, drawn, s4, hRF, h4, hmidR⟩, hrun, .gpr ⟨5, by decide⟩, by decide⟩

theorem hw : codeWord 0x00#8 0x00#8 0x00#8 0x91#8 = 0x91000000#32 := by decide

theorem av_bt : FormAvoidsOkPL @CertiFFI.Card.Rules.Release.Export.CycleKeepsUserSplitPT.scallPT
    CertiFFI.Card.Rules.Release.Export.CycleKeepsUserSplitPL.userPcall fullInventory
    (CertiFFI.Card.Rules.Release.Export.S3RebuildCfg.rebuildAvoid ++
      CertiFFI.Card.Rules.Release.Export.SvebM1b.btLocs)
    (codeWord 0x00#8 0x00#8 0x00#8 0x91#8) := by
  rw [hw]
  exact CertiFFI.Card.Rules.Release.Export.SvebM1b.formAvoidsOkPL_of_checkL (by decide +kernel)
    (CertiFFI.Card.Rules.Release.Export.SvebM1b.calls_of_btiL (by decide +kernel))

theorem eret : (codeWord 0x00#8 0x00#8 0x00#8 0x91#8).extractLsb' 12 20 ≠
    CertiFFI.Card.Rules.Release.Export.SvebM1b.eretTop := by
  rw [hw]; decide

/-- The joint `btype_end_splitPL` hypotheses at `W11.st` (the arguments of `next_btype`). -/
theorem w_btype_end_splitPL : ∀ {real : Type} [SailReal real] [SailReal.Laws real],
    ∃ (canon : InventoryWitnesses), IsaWitness.Cycle.Proof.S3V2Top.Facts canon ∧
    IsaWitness.Cycle.Proof.S3V2Top.Leaves ∧
    ∃ (_ : IsaWitness.ModelIface.ModelFacts.ForArch),
    IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.RestoreAlg.Facts ∧
    IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.RestoreCompose.Facts ∧
    IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.RestoreComposeMono.Facts ∧
    IsaWitness.ModelIface.ModelFacts.Model.EndOfDecode.Facts ∧
    IsaWitness.ModelIface.Arch.ArchFacts.Debug.Internal.Off.Pmu.Facts ∧
    IsaWitness.ModelIface.Step.UserEndFrame.Facts ∧
    IsaWitness.ModelIface.ModelFacts.Model.LocFrame.Restore.Facts ∧
    IsaWitness.ModelIface.ModelFacts.Base.Draw.Facts ∧
    IsaWitness.ModelIface.Arch.S3Fetch.Facts ∧
    IsaWitness.ModelIface.ModelFacts.Kit.Memory.Internal.Security.Facts ∧
    IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.Facts.Facts ∧
    IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.PropsWalk.Facts ∧
    IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchWord.Facts ∧
    IsaWitness.ModelIface.Step.S3ExecSet.Facts ∧ IsaWitness.ModelIface.Step.S3ExecChain.Facts ∧
    IsaWitness.ModelIface.Step.S3MemHelpers.Facts ∧
    ∃ (inv : InventoryWitnesses) (s : State) (c : Translate.Cfg) (acc : AccessDescriptor)
      (Scall : ∀ {α : Type}, State → Call α → Prop) (Pcall : State → Prop) (als : List Loc),
      (∀ l ∈ CertiFFI.Card.Rules.Release.Export.SvebM1b.btLocs, l ∈ als) ∧ PDetermined Pcall als ∧
      s4_fetchInstr_stmt ∧ S3HypFullG canon inv s c acc ∧ CfgScope s ∧
      WitnessedRetry inv s c acc ∧ S3RunScope real @LandScopeQ357S inv s ∧
      S3RunScope real Scall inv s ∧ S3RetryScope real Scall inv s ∧
      (∀ sF sX drawn w, ReachExec s sF sX drawn w → Pcall sX) ∧
      ∃ (w : BitVec 32) (sF t : State), __FetchInstr s.regs._PC s = .ok (.__A64, w) sF ∧
        FormAvoidsOkPL Scall Pcall inv als w ∧
        (∀ sF sX drawn, ReachExec s sF sX drawn w → Register.__ThisInstr.get sX.regs = w) ∧
        w.extractLsb' 12 20 ≠ CertiFFI.Card.Rules.Release.Export.SvebM1b.eretTop ∧
        InstrCycle real inv s t := by
  intro real _ _
  haveI := IsaWitness.Export.S3Fetch.facts
  obtain ⟨c, acc, sF0, B⟩ := CertiFFI.Card.Rules.Release.Export.S3RebuildStartW11.start_of_entry_W11 real
  obtain ⟨t, hcyc⟩ := CertiFFI.Card.Rules.Release.Export.CardW11.userCycle_w11 real
  have hS4 := IsaWitness.Export.S4.s4_fetchInstr
  exact ⟨fullInventory, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, fullInventory, seeReset st, c, acc,
    @CertiFFI.Card.Rules.Release.Export.CycleKeepsUserSplitPT.scallPT,
    CertiFFI.Card.Rules.Release.Export.CycleKeepsUserSplitPL.userPcall,
    CertiFFI.Card.Rules.Release.Export.S3RebuildCfg.rebuildAvoid ++
      CertiFFI.Card.Rules.Release.Export.SvebM1b.btLocs,
    fun l hl => List.mem_append_right _ hl,
    fun a b h => CertiFFI.Card.Rules.Release.Export.CycleKeepsUserSplitPL.userPcall_det a b
      (agree_sub (fun l hl => List.mem_append_left _
        (CertiFFI.Card.Rules.Release.Export.S3RebuildCfg.avoidLocs_sub l hl)) h),
    hS4, B.H, B.hcs, B.hWR, B.hRS, runScopePT B.H B.hRS,
    retryScopePT B.H B.hRT,
    userPcall_at_exec hS4 B.H B.hK B.hP,
    _, sF0, t, B.hfetch, CertiFFI.Card.Rules.Release.Export.D2049.SvebKit9.av_bt,
    CertiFFI.Card.Rules.Release.Export.SvebM1b.hti_of_s3 hS4 B.H _,
    CertiFFI.Card.Rules.Release.Export.D2049.SvebKit9.eret, hcyc⟩

noncomputable abbrev addWr := IsaWitness.Forms.Impl.Forms.AddSubImm.writeResult false false
  CertiFFI.Card.Rules.Release.Export.CardW11.addX
/-- The ADD's write as a GPR function: `X0 := AddWithCarry X0 0 0`. -/
noncomputable abbrev addF (g : Vector (BitVec 64) 31) : BitVec 64 :=
  (AddWithCarry g[0] (IsaWitness.Forms.Impl.Forms.AddSubImm.opnd2 false
    (IsaWitness.Forms.Impl.Forms.AddSubImm.immOf 0#12 0#1))
    (IsaWitness.Forms.Impl.Forms.AddSubImm.cin false)).1

theorem addWr_gpr (r : Regs) : (addWr r).gpr = r.gpr.setIfInBounds 0 (addF r.gpr) := by
  simp [addWr, addF, IsaWitness.Forms.Impl.Forms.AddSubImm.writeResult,
    IsaWitness.Forms.Impl.Forms.AddSubImm.writeDst,
    IsaWitness.Forms.Impl.Forms.AddSubImm.result, IsaWitness.Forms.Impl.Forms.AddSubImm.op64,
    CertiFFI.Card.Rules.Release.Export.CardW11.addX, Vector.setIfInBounds, Vector.set,
    Array.setIfInBounds]

/-- The joint `regForm_gpr` / `regForm_gprR` hypotheses at `W11.st` (the ADD arm). -/
theorem w_regForm_gpr : ∀ {real : Type} [SailReal real] [SailReal.Laws real],
    ∃ (Q : ∀ {α : Type}, State → Call α → Prop) (V : Prog → Prop)
      (I : IsaWitness.Forms.Api.Instance Q V) (hI : I.data = IsaWitness.Forms.Export.data)
      (_ : IsaWitness.Forms.Export.Inventory.MissingSysValid Q V)
      (_ : IsaWitness.ModelIface.ModelFacts.ForArch),
    IsaWitness.ModelIface.ModelFacts.Kit.Memory.Internal.Security.Facts ∧
    IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.Facts.Facts ∧
    IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.PropsWalk.Facts ∧
    IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchWord.Facts ∧
    IsaWitness.ModelIface.Step.S3ExecSet.Facts ∧ IsaWitness.ModelIface.Step.S3ExecChain.Facts ∧
    IsaWitness.ModelIface.Step.S3MemHelpers.Facts ∧ IsaWitness.ModelIface.Arch.S3Fetch.Facts ∧
    ∃ (inv : InventoryWitnesses) (s t : State) (c0 : Translate.Cfg) (acc : AccessDescriptor),
    IsaWitness.Std.ArchFacts.CfgAtControlLocal ∧ s4_fetchInstr_stmt ∧
    IsaWitness.Cycle.Proof.S3V2.SeeRetryInv.PrimNoSee ∧
    IsaWitness.Cycle.Proof.S3V2.SeeRetryInv.CanonSeeClean
      (IsaWitness.Forms.Export.Inventory.canon I hI) ∧
    (∀ (f : Form) (W : FormWitness f), (IsaWitness.Forms.Export.Inventory.canon I hI) f =
        some W → ∀ (cs : Case W.spec.Fields), cs ∈ W.spec.cases → ∀ x,
          (cs.prog real x).DrawsSafe) ∧
    S3HypFullG (IsaWitness.Forms.Export.Inventory.canon I hI) inv s c0 acc ∧
    InstrCycle real inv s t ∧ s.regs.PSTATE.EL = 0#2 ∧
    ∃ (w : BitVec 32), (∀ w' sF, __FetchInstr s.regs._PC s = .ok (.__A64, w') sF → w' = w) ∧
    ∃ (f : Form) (D : FormData f), IsaWitness.Forms.Export.Inventory.fullData f = some D ∧
      classifyForm w = some f ∧
    ∃ (see : Int) (ks sites : List Nat) (Wr : Regs → Regs) (fp : Footprint) (x : D.Fields),
      D.encode x = w ∧
      (∀ c ∈ D.cases, CertiFFI.Card.Rules.Release.Export.SvebM1b.RegShape see ks sites Wr fp
        (c.prog real x)) ∧
      (∀ s0 : State, (∃ sF drawn, ReachExec s sF s0 drawn w) →
        ∀ s' : State, s'.regs = Register.SEE.set see s0.regs → btiFault s' = false) ∧
      (∀ r : Regs, (Wr r)._PC = r._PC ∧
        Register.__BranchTaken.get (Wr r) = Register.__BranchTaken.get r ∧
        (Wr r).PSTATE.EL = r.PSTATE.EL) ∧
      ∃ (d : Nat) (F : Vector (BitVec 64) 31 → BitVec 64),
        (∀ r : Regs, (Wr r).gpr = r.gpr.setIfInBounds d (F r.gpr)) ∧
        (∀ (sX sExec sMid : State) (dd : DecodedForm inv) (cs : Case dd.witness.spec.Fields),
          ExecForm real inv w sX sExec dd cs → (∃ sF drawn, ReachExec s sF sX drawn w) →
          (cs.prog real dd.fields).run sExec = .ok () sMid →
          ∀ l : Loc, (∀ y ∈ InstrFrame.endFp, y.overlaps l = false) →
            Agree [l] sMid.regs t.regs) := by
  intro real _ _
  haveI := IsaWitness.Export.S3Fetch.facts
  haveI := IsaWitness.Release.Export.FormInventory.formsOpen
  haveI := IsaWitness.Release.missingSysStep_inst
  obtain ⟨c, acc, sF0, B⟩ := CertiFFI.Card.Rules.Release.Export.S3RebuildStartW11.start_of_entry_W11 real
  obtain ⟨t, hcyc⟩ := CertiFFI.Card.Rules.Release.Export.CardW11.userCycle_w11 real
  have hS4 := IsaWitness.Export.S4.s4_fetchInstr
  have hst := CertiFFI.Card.Rules.Release.Export.CycleKeepsUserSplitPLWitness.seeReset_st
  have hbt : (seeReset st).regs.PSTATE.BTYPE = 0#2 := by rw [hst]; decide +kernel
  have hfw := CertiFFI.Card.Rules.Release.Export.SvebM1b.hfw_of_fetch B.hfetch
  rw [hw] at hfw
  exact ⟨@CensusEncQV2, IsaWitness.Release.Export.FormInventory.quiet,
    IsaWitness.Forms.Export.instance (Q := @CensusEncQV2)
      (V := IsaWitness.Release.Export.FormInventory.quiet), rfl, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, fullInventory, seeReset st, t, c, acc,
    IsaWitness.Export.C2.cfgAtControlLocal, hS4,
    ⟨IsaWitness.Export.CallNoSee.primNoSee_call
      IsaWitness.ModelIface.Step.Export.ModelCallsNoSee.modelCallsNoSee⟩,
    CertiFFI.Card.Rules.Release.Export.CanonDraws.canon_seeClean _ rfl,
    CertiFFI.Card.Rules.Release.Export.CanonDraws.canon_drawsSafe _ rfl real, B.H, hcyc, B.H.ready.el0,
    0x91000000#32, hfw, _, IsaWitness.Forms.Impl.Forms.AddSubImm.Add.data, rfl,
    by decide +kernel, _, _, [3921, 3922, 3923], addWr,
    IsaWitness.Forms.Impl.Forms.AddSubImm.resultFootprint false
      CertiFFI.Card.Rules.Release.Export.CardW11.addX,
    CertiFFI.Card.Rules.Release.Export.CardW11.addX, CertiFFI.Card.Rules.Release.Export.CardW11.encode_addX,
    CertiFFI.Card.Rules.Release.Export.SvebM1b.btiCases_shape _ _ _
      CertiFFI.Card.Rules.Release.Export.CardW11.addX _ _ _
      (CertiFFI.Card.Rules.Release.Export.KitL1.addSubImm_prog false false CertiFFI.Card.Rules.Release.Export.CardW11.addX) real,
    fun s0 ⟨sF, drawn, reach⟩ s' hs' => by
      have h := CertiFFI.Card.Rules.Release.Export.SvebM1b.site_bti hS4
        IsaWitness.Forms.Impl.Forms.AddSubImm.Add.form.seeIndex B.H reach hbt
      unfold btiFault at h ⊢; rw [hs']; exact h,
    fun r => ⟨rfl, rfl, rfl⟩, 0, addF, addWr_gpr,
    CertiFFI.Card.Rules.Release.Export.SvebM1b.hend_of B.H B.hcs B.hWR B.hRS hcyc.1⟩

end CertiFFI.Card.Rules.Release.Export.D2049.SvebKit9
