/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Rules.Release.Export.SvebCycleFrame
/-!
# `Release.TwoRun.CalleeSummary.Step.RetBT`: `ret` ends with `BTYPE = 0` (D2309 C1)

`ret_btype_K`: an `.instr` cycle of a `RET` word ends with `PSTATE.BTYPE = 0`. `RET`'s program
writes `BTypeNext := 0` (`SvebRet.retRegs`); the quiet profiling calls keep `BTypeNext` and
`__ThisInstr` (both outside `CycleAmbient`), and the end of the instruction copies `BTypeNext` into
`BTYPE` (`EndOfInstructionPost.btypeUpdate`, the word not `ERET`). The hypotheses are
`SvebM1b.ret_gpr_KR`'s, with `__ThisInstr` at the executing state (`SvebM1b.hti_of_s3`) in place of
the target bound. `SvebM1b.next_btype` does not apply: `RET` writes `BTypeNext`.
-/
open IsaWitness.Release.Export.SvebM1b (BtiShape)
open IsaWitness.Release.Export.SvebM1b (reachFetchHyp site_mem)
@[expose] public section
open IsaWitness.Std IsaWitness.ModelIface.Model IsaWitness.Std.Cycle IsaWitness.Std.UserView
open IsaWitness.Std.Cycle.Proof CertiFFI.Card.Execution.Proof IsaWitness.Cycle.Proof.S3V2.SeeRetryInv
open CertiFFI.Card.Rules.Release.Export.SvebM1b IsaWitness.Forms.Impl
namespace CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Step
open CertiFFI.Card.Rules.Release.Export
open CertiFFI.Card.Rules.Std.Cycle
open IsaWitness.Release.Export
set_option autoImplicit false

theorem bn_avoids_ambient :
    ∀ y ∈ CycleAmbient, y.overlaps (Loc.field .BTypeNext) = false := by
  decide

theorem ti_avoids_ambient :
    ∀ y ∈ CycleAmbient, y.overlaps (Loc.bBitVec_32 .__ThisInstr) = false := by
  decide

/-- A quiet call keeps `BTypeNext` and `__ThisInstr`. -/
theorem bn_ti_of_ambient [IsaWitness.ModelIface.ModelFacts.Model.LocFrame.Restore.Facts]
    {a b : Regs} (h : Footprint.restore CycleAmbient a b = a) :
    Register.BTypeNext.get b = Register.BTypeNext.get a ∧
      Register.__ThisInstr.get b = Register.__ThisInstr.get a := by
  have e1 := IsaWitness.ModelIface.ModelFacts.Model.LocFrame.Restore.Facts.agree_of_restore h
    bn_avoids_ambient _ (List.mem_singleton.mpr rfl)
  have e2 := IsaWitness.ModelIface.ModelFacts.Model.LocFrame.Restore.Facts.agree_of_restore h
    ti_avoids_ambient _ (List.mem_singleton.mpr rfl)
  exact ⟨by simpa [Loc.copy, Register.BTypeNext] using
      (congrArg (fun q : Regs => q.BTypeNext) e1).symm,
    by simpa [Loc.copy, Register.__ThisInstr, Regs.ref_BitVec_32] using
      (congrArg (fun q : Regs => Register.__ThisInstr.get q) e2).symm⟩

/-- **`ret` ends with `BTYPE = 0`.** -/
theorem ret_btype_K {Q : ∀ {α : Type}, State → Call α → Prop} {V : Prog → Prop}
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
    (hcyc : InstrCycle real inv s t)
    (w : BitVec 32)
    (hfw : ∀ w' sF, __FetchInstr s.regs._PC s = .ok (.__A64, w') sF → w' = w)
    (hcf : classifyForm w = some Forms.Branch.RET.form)
    (x : Forms.Branch.RET.Fields) (hx : Forms.Branch.RET.encode x = w)
    (hbti : ∀ s0 : State, (∃ sF drawn, ReachExec s sF s0 drawn w) →
      ∀ s' : State, s'.regs = Register.SEE.set Forms.Branch.RET.form.seeIndex s0.regs →
        btiFault s' = false)
    (hti : ∀ sF sX drawn, ReachExec s sF sX drawn w → Register.__ThisInstr.get sX.regs = w)
    (hwE : w.extractLsb' 12 20 ≠ 0b11010110100111110000#20)
    (hend : ∀ (sX sExec sMid : State) (d : DecodedForm inv) (cs : Case d.witness.spec.Fields),
      ExecForm real inv w sX sExec d cs → (∃ sF drawn, ReachExec s sF sX drawn w) →
      (cs.prog real d.fields).run sExec = .ok () sMid →
      ∀ l : Loc, (∀ y ∈ InstrFrame.endFp, y.overlaps l = false) →
        Agree [l] sMid.regs t.regs) :
    t.regs.PSTATE.BTYPE = 0#2 := by
  obtain ⟨_, hout, hnexc, _⟩ := hcyc
  cases hout with
  | exc cls h => exact absurd h (hnexc cls)
  | instr w' sFetch sX sExec sMid d cs hform hfetch hexec hmid hendp _ =>
    have hw : w' = w := hfw w' sFetch hfetch
    subst hw
    have hreach0 := hexec
    obtain ⟨sF, drawn, hre⟩ := hexec
    have hshape := fun (d' : DecodedForm inv) (hd' : classify inv w' = some d')
        (c' : Case d'.witness.spec.Fields) (hc' : c' ∈ d'.witness.spec.cases) =>
      case_transfer I hI (real := real) H.invCanon _ Forms.Branch.RET.data rfl w' hcf x hx
        (BtiShape Forms.Branch.RET.form.seeIndex [4009]
            (IsaWitness.Forms.Impl.Forms.Branch.Return.program x.Rn))
        (btiCases_shapeG Forms.Branch.RET.exec Forms.Branch.RET.form.seeIndex [4009] x _ rfl real)
            d' hd' c' hc'
    have hb0 := hbti sX hreach0
    obtain ⟨-, -, eu, -, -⟩ := site_mem Forms.Branch.RET.form.seeIndex H hre
    have hSR : StepReady
        { sX with regs := Register.SEE.set Forms.Branch.RET.form.seeIndex sX.regs } := eu.1.1.1.1
    have hFr : ExecFrame (Register.SEE.set Forms.Branch.RET.form.seeIndex sX.regs) := eu.1.1.2.1
    have hgcs0 : featureAt (Register.SEE.set Forms.Branch.RET.form.seeIndex sX.regs) .FEAT_GCS =
        false := IsaWitness.Release.Export.ExcCallOk.gcsOff
      (s := { sX with regs := Register.SEE.set Forms.Branch.RET.form.seeIndex sX.regs })
      (IsaWitness.Release.Export.ExcCallOk.excCtx_of hSR.off hSR.user hFr)
    have hWK := IsaWitness.Export.RetWriteKeep.stepReady_ret sX Forms.Branch.RET.form.seeIndex
      (IsaWitness.Std.SveV1.sveFetchFrame (reachFetchHyp H) hre H.memCfg).1.1
    have runK : ∀ (d' : DecodedForm inv) (hd' : classify inv w' = some d')
        (c' : Case d'.witness.spec.Fields) (hc' : c' ∈ d'.witness.spec.cases),
        ∃ t1, (c'.prog real d'.fields).run sX = .ok () t1 ∧
          Register.BTypeNext.get t1.regs = 0#2 ∧
          Register.__ThisInstr.get t1.regs = Register.__ThisInstr.get sX.regs := by
      intro d' hd' c' hc'
      obtain ⟨s', hrun, e', m'⟩ := btiShape_run _ _ _ _ (hshape d' hd' c' hc') sX hb0
      have hgcs : IsaWitness.Forms.Impl.Forms.Branch.gcsPushAt s'.regs = false := by
        rw [e']; exact IsaWitness.Release.Export.ExcCallOk.gcsPushAtOff hgcs0
      obtain ⟨t1, hok, u', ⟨-, ub, ut⟩, ht, -⟩ := ret_prog_run_K x.Rn s' hgcs
        (fun st => StepReady st ∧ Register.BTypeNext.get st.regs = 0#2 ∧
          Register.__ThisInstr.get st.regs = Register.__ThisInstr.get sX.regs)
        (fun st h1 _ => ⟨IsaWitness.Std.UserView.CycleReads.stepReady_same_regs
          (s := { sX with regs := retRegs (Register.SEE.set Forms.Branch.RET.form.seeIndex
            sX.regs) }) (by rw [h1, e']) hWK, by rw [h1]; rfl, by rw [h1, e']; rfl⟩)
        (fun st op ⟨hs, hb, hti0⟩ => by
          obtain ⟨t2, run, mem, tags, ev, -, rest⟩ :=
            IsaWitness.ModelIface.Arch.S3ProfileOff.Facts.profileOff st op hs.off hs.user
          have dbg :=
            IsaWitness.ModelIface.Arch.S3ProfileOff.Facts.call_profile_readinessDebug_of_off
              hs.off op run
          obtain ⟨eb, et⟩ := bn_ti_of_ambient rest
          exact ⟨t2, run, IsaWitness.Std.UserView.CycleExecuteFrames.stepReady_of_quiet hs mem
            tags ev rest dbg, eb.trans hb, et.trans hti0⟩)
      refine ⟨t1, hrun.trans hok, ?_, ?_⟩
      · rw [ht]; exact ub
      · rw [ht]; exact ut
    obtain ⟨hcs, _, harm⟩ := hform
    rcases harm with ⟨hd, rfl⟩ | ⟨d0, c0', e, hd0, hc0', _, herr, _⟩
    · obtain ⟨t1, hok, hbn, hti1⟩ := runK d hd cs hcs
      have hmid' : (cs.prog real d.fields).run sExec = .ok () sMid := by
        rcases hmid with h | ⟨h, _⟩
        · exact h
        · rw [hok] at h; cases h
      have hts : t1 = sMid := by rw [hok] at hmid'; cases hmid'; rfl
      subst hts
      have htiM : Register.__ThisInstr.get t1.regs = w' := hti1.trans (hti sF sExec drawn hre)
      rw [hendp.btypeUpdate (by rw [htiM]; exact hwE)]
      exact hbn
    · obtain ⟨_, hok, _⟩ := runK d0 hd0 c0' hc0'
      rw [hok] at herr
      cases herr

end CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Step
