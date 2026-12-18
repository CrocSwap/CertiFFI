module
public import CertiFFI.Card.Rules.Release.Export.CycleKeepsUserSplitPL
public import CertiFFI.Card.Execution.Assumptions.Premises
public import CertiFFI.Card.Rules.Release.Export.SvebRet
public import CertiFFI.Card.Rules.Release.Export.SvebRetStep
public import CertiFFI.Card.Rules.Release.Export.SvebCardKit
public import CertiFFI.Card.Rules.Release.Export.SvebSiteMem
public import CertiFFI.Card.Rules.Release.Export.CardCycle
public import CertiFFI.Card.Rules.Release.Export.ExcCallOk
public import IsaWitness.ModelIface.Arch.Export.S3ProfileOff
public import IsaWitness.ModelIface.Step.Export.HalfA4
public import IsaWitness.ModelIface.Step.Export.RetWriteKeep
@[expose] public noncomputable section
open CertiFFI.Card.Execution.Assumptions
open CertiFFI.Card.Rules.Release.Export.CardCycle
open CertiFFI.Card.Rules.Release.Export.ExcCallOk
namespace CertiFFI.Card.Rules.Release.Export.SvebM1b
open IsaWitness.Std IsaWitness.ModelIface.Model IsaWitness.Forms.Impl
set_option autoImplicit false

/-- The registers `ret` writes over `r` (the target address is fixed from the start registers). -/
def retWrite (addr : BitVec 64) (r : Regs) : Regs :=
  { r with _PC := addr, __BranchTaken := true }

/-- **`ret` under any invariant kept by profiling.** With the control stack off, if `K` holds
after the branch-type writes and every profiling call from a `K` state returns to a `K` state,
the program returns, and its final registers are `retWrite` of a `K` state's (target from the
start registers). No claim that profiling keeps every register. -/
theorem ret_prog_run_K (Rn : BitVec 5) (s : State)
    (hgcs : IsaWitness.Forms.Impl.Forms.Branch.gcsPushAt s.regs = false)
    (K : State → Prop)
    (hK : ∀ st : State, st.regs = retRegs s.regs → st.mem = s.mem → K st)
    (hprof : ∀ (st : State) (op : ProfOp), K st →
      ∃ t, (Call.profile op).run st = .ok () t ∧ K t) :
    ∃ t, (IsaWitness.Forms.Impl.Forms.Branch.Return.program Rn).run s = .ok () t ∧
      ∃ u, K u ∧ t.regs = retWrite (IsaWitness.Forms.Impl.Forms.Branch.normalizedAddress
        (retRegs s.regs) (IsaWitness.Forms.Impl.Forms.Branch.Compare.gprValue Rn.toNat s.regs))
        u.regs ∧ t.mem = u.mem := by
  obtain ⟨s1, h1, r1, m1⟩ := run_bump 4004 s
  unfold IsaWitness.Forms.Impl.Forms.Branch.Return.program
  rw [h1 _, run_peek]
  unfold IsaWitness.Forms.Impl.Forms.Branch.Return.targetCheck
  obtain ⟨s2, h2, r2, m2⟩ := run_skip IsaWitness.Forms.Impl.Forms.Branch.gcsPushSites s1
  rw [h2 _]
  unfold IsaWitness.Forms.Impl.SimdAccess.testRegs
  rw [run_test]
  have hg : IsaWitness.Forms.Impl.Forms.Branch.gcsPushAt s2.regs = false := by
    rw [r2, r1]; exact hgcs
  simp only [hg, Bool.false_eq_true, ↓reduceIte]
  unfold IsaWitness.Forms.Impl.Forms.Branch.Return.tail
  rw [run_setRegs]
  unfold IsaWitness.Forms.Impl.Forms.Branch.branchProg
  rw [run_setRegs]
  obtain ⟨s3, h3, r3, m3⟩ := run_skip IsaWitness.Forms.Impl.Forms.Branch.addressSites
    { { s2 with regs := Register.BTypeNext.set 0#2 s2.regs } with
      regs := Register.Branchtypetaken.set .BranchType_RET
        (Register.BTypeNext.set 0#2 s2.regs) }
  rw [h3 _, run_peek]
  have e3 : s3.regs = retRegs s.regs := by rw [r3, ← r1, ← r2]; rfl
  have f3 : s3.mem = s.mem := by rw [m3, m2, m1]
  have tg : IsaWitness.Forms.Impl.Forms.Branch.Compare.gprValue Rn.toNat s1.regs =
      IsaWitness.Forms.Impl.Forms.Branch.Compare.gprValue Rn.toNat s.regs := by rw [r1]
  rw [tg, e3]
  have k3 : K s3 := hK s3 e3 f3
  have fin : ∀ u : State, K u → ∃ t,
      (IsaWitness.Forms.Impl.Forms.Branch.writeTarget
          (IsaWitness.Forms.Impl.Forms.Branch.normalizedAddress (retRegs s.regs)
        (IsaWitness.Forms.Impl.Forms.Branch.Compare.gprValue Rn.toNat s.regs))).run u = .ok () t ∧
      ∃ u', K u' ∧ t.regs = retWrite (IsaWitness.Forms.Impl.Forms.Branch.normalizedAddress
        (retRegs s.regs) (IsaWitness.Forms.Impl.Forms.Branch.Compare.gprValue Rn.toNat s.regs))
        u'.regs ∧ t.mem = u'.mem := by
    intro u ku
    unfold IsaWitness.Forms.Impl.Forms.Branch.writeTarget
    rw [run_setRegs]
    exact ⟨_, rfl, u, ku, rfl, rfl⟩
  have nxt : ∀ u : State, K u → ∃ t,
      (IsaWitness.Forms.Impl.SimdAccess.testRegs (fun r => featureAt r .FEAT_SPE)
        (.call (fun _ => .profile (.speBranch (IsaWitness.Forms.Impl.Forms.Branch.Compare.gprValue
            Rn.toNat s.regs)
          .BranchType_RET false true)) (fun _ => IsaWitness.Forms.Impl.Forms.Branch.writeTarget
            (IsaWitness.Forms.Impl.Forms.Branch.normalizedAddress (retRegs s.regs)
              (IsaWitness.Forms.Impl.Forms.Branch.Compare.gprValue Rn.toNat s.regs))))
        (IsaWitness.Forms.Impl.Forms.Branch.writeTarget
            (IsaWitness.Forms.Impl.Forms.Branch.normalizedAddress (retRegs s.regs)
          (IsaWitness.Forms.Impl.Forms.Branch.Compare.gprValue Rn.toNat s.regs)))).run u = .ok () t
              ∧
      ∃ u', K u' ∧ t.regs = retWrite (IsaWitness.Forms.Impl.Forms.Branch.normalizedAddress
        (retRegs s.regs) (IsaWitness.Forms.Impl.Forms.Branch.Compare.gprValue Rn.toNat s.regs))
        u'.regs ∧ t.mem = u'.mem := by
    intro u ku
    unfold IsaWitness.Forms.Impl.SimdAccess.testRegs
    rw [run_test]
    split
    · obtain ⟨t1, ht1, kt1⟩ := hprof u _ ku
      rw [run_call _ _ _ () t1 ht1]
      exact fin t1 kt1
    · exact fin u ku
  unfold IsaWitness.Forms.Impl.Forms.Branch.profileTarget
  simp only
  unfold IsaWitness.Forms.Impl.SimdAccess.testRegs
  rw [run_test]
  split
  · obtain ⟨t1, ht1, kt1⟩ := hprof s3 _ k3
    rw [run_call _ _ _ () t1 ht1]
    exact nxt t1 kt1
  · exact nxt s3 k3

open IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.UserView in
/-- **D2 RET arm.** At a cycle start `u` whose word is a `ret`, every decoded case program runs
to an ok state at EL0. The only RET premise is no BTI fault at the SEE-set executing state; the
control stack is off (`ExecFrame`: FEAT_GCS not implemented) and the profiling calls are the
model's quiet ones (`profileOff`), carried by `StepReady` (kept by `ret`'s branch-type writes:
`RetWriteKeep.stepReady_ret`). -/
theorem ret_arm {Q : ∀ {α : Type}, State → Call α → Prop} {V : Prog → Prop}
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
    {real : Type} [SailReal real] {inv : InventoryWitnesses} {u : State}
    {c0 : Translate.Cfg} {acc : AccessDescriptor}
    (H : S3HypFullG (IsaWitness.Forms.Export.Inventory.canon I hI) inv u c0 acc)
    (w : BitVec 32) (hcf : classifyForm w = some Forms.Branch.RET.form)
    (x : Forms.Branch.RET.Fields) (hx : Forms.Branch.RET.encode x = w)
    (hbti : ∀ s0 : State, (∃ sF drawn, ReachExec u sF s0 drawn w) →
      ∀ s' : State, s'.regs = Register.SEE.set Forms.Branch.RET.form.seeIndex s0.regs →
        btiFault s' = false) :
    CertiFFI.Card.Rules.Release.Export.CardCycle.FormRunOkAt real inv u w := by
  intro sF sX sExec drawn d cs hre hform
  have hshape := fun (d' : DecodedForm inv) (hd' : classify inv w = some d')
      (c' : Case d'.witness.spec.Fields) (hc' : c' ∈ d'.witness.spec.cases) =>
    case_transfer I hI (real := real) H.invCanon _ Forms.Branch.RET.data rfl w hcf x hx
      (BtiShape Forms.Branch.RET.form.seeIndex [4009]
          (IsaWitness.Forms.Impl.Forms.Branch.Return.program x.Rn))
      (btiCases_shapeG Forms.Branch.RET.exec Forms.Branch.RET.form.seeIndex [4009] x _ rfl real)
          d' hd' c' hc'
  have hb0 := hbti sX ⟨sF, drawn, hre⟩
  obtain ⟨-, -, eu, -, -⟩ := site_mem Forms.Branch.RET.form.seeIndex H hre
  have hSR : StepReady
      { sX with regs := Register.SEE.set Forms.Branch.RET.form.seeIndex sX.regs } :=
    eu.1.1.1.1
  have hFr : ExecFrame (Register.SEE.set Forms.Branch.RET.form.seeIndex sX.regs) := eu.1.1.2.1
  have hgcs0 : featureAt (Register.SEE.set Forms.Branch.RET.form.seeIndex sX.regs) .FEAT_GCS =
      false := CertiFFI.Card.Rules.Release.Export.ExcCallOk.gcsOff
    (s := { sX with regs := Register.SEE.set Forms.Branch.RET.form.seeIndex sX.regs })
    (CertiFFI.Card.Rules.Release.Export.ExcCallOk.excCtx_of hSR.off hSR.user hFr)
  have hWK := IsaWitness.Export.RetWriteKeep.stepReady_ret sX Forms.Branch.RET.form.seeIndex
    (IsaWitness.Std.SveV1.sveFetchFrame (reachFetchHyp H) hre H.memCfg).1.1
  -- the run of any RET case program from `sX`
  have runOk : ∀ (d' : DecodedForm inv) (hd' : classify inv w = some d')
      (c' : Case d'.witness.spec.Fields) (hc' : c' ∈ d'.witness.spec.cases),
      ∃ t, (c'.prog real d'.fields).run sX = .ok () t ∧ t.regs.PSTATE.EL = 0#2 := by
    intro d' hd' c' hc'
    obtain ⟨s', hrun, e', m'⟩ := btiShape_run _ _ _ _ (hshape d' hd' c' hc') sX hb0
    have hgcs : IsaWitness.Forms.Impl.Forms.Branch.gcsPushAt s'.regs = false := by
      rw [e']; exact CertiFFI.Card.Rules.Release.Export.ExcCallOk.gcsPushAtOff hgcs0
    obtain ⟨t, hok, u', ku', ht, -⟩ := ret_prog_run_K x.Rn s' hgcs StepReady
      (fun st h1 _ => IsaWitness.Std.UserView.CycleReads.stepReady_same_regs
        (s := { sX with regs := retRegs (Register.SEE.set Forms.Branch.RET.form.seeIndex
          sX.regs) }) (by rw [h1, e']) hWK)
      (fun st op hs => by
        obtain ⟨t, run, mem, tags, ev, -, rest⟩ :=
          IsaWitness.ModelIface.Arch.S3ProfileOff.Facts.profileOff st op hs.off hs.user
        have dbg := IsaWitness.ModelIface.Arch.S3ProfileOff.Facts.call_profile_readinessDebug_of_off
          hs.off op run
        exact ⟨t, run, IsaWitness.Std.UserView.CycleExecuteFrames.stepReady_of_quiet hs mem tags
          ev rest dbg⟩)
    refine ⟨t, hrun.trans hok, ?_⟩
    rw [ht]; exact ku'.user.el0
  obtain ⟨hcs, _, harm⟩ := hform
  rcases harm with ⟨hd, rfl⟩ | ⟨d0, c0', e, hd0, hc0', _, herr, _⟩
  · exact runOk d hd cs hcs
  · obtain ⟨_, hok, _⟩ := runOk d0 hd0 c0' hc0'
    rw [hok] at herr
    cases herr

/-- No general register lies in `CycleAmbient`. -/
theorem gpr_avoids_ambient (i : Fin 31) :
    ∀ y ∈ CycleAmbient, y.overlaps (Loc.gpr i) = false := by
  revert i; decide

/-- A quiet call (agreement outside `CycleAmbient`) keeps the GPR file. -/
theorem gpr_of_ambient [IsaWitness.ModelIface.ModelFacts.Model.LocFrame.Restore.Facts]
    {a b : Regs} (h : Footprint.restore CycleAmbient a b = a) : b.gpr = a.gpr := by
  apply Vector.ext
  intro i hi
  have := congrArg (fun q : Regs => q.gpr[i])
    (IsaWitness.ModelIface.ModelFacts.Model.LocFrame.Restore.Facts.agree_of_restore h
      (gpr_avoids_ambient ⟨i, hi⟩) _ (List.mem_singleton.mpr rfl))
  simpa [Loc.copy] using this.symm

open IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.UserView
  IsaWitness.Cycle.Proof.User IsaWitness.Cycle.Proof.S3V2.SeeRetryInv in
/-- **`ret` under a user cycle** (replaces `ret_gpr`'s `RetReady`): the next PC is X30 (below
2^55), the GPR file is the start state's, memory is the executing state's. The only RET premise
is no BTI fault; profiling is the model's quiet calls. -/
theorem ret_gpr_K {Q : ∀ {α : Type}, State → Call α → Prop} {V : Prog → Prop}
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
    (h30 : x.Rn = 30#5) (hlow : (s.regs.gpr[30]).toNat < 2 ^ 55)
    (hend : ∀ (sX sExec sMid : State) (d : DecodedForm inv) (cs : Case d.witness.spec.Fields),
      ExecForm real inv w sX sExec d cs → (∃ sF drawn, ReachExec s sF sX drawn w) →
      (cs.prog real d.fields).run sExec = .ok () sMid →
      ∀ l : Loc, (∀ y ∈ InstrFrame.endFp, y.overlaps l = false) →
        Agree [l] sMid.regs t.regs) :
    t.regs._PC = s.regs.gpr[30] ∧ t.regs.gpr = s.regs.gpr ∧
      ∃ sExec : State, t.mem = sExec.mem := by
  obtain ⟨_, hout, hnexc, _⟩ := hcyc
  cases hout with
  | exc cls h => exact absurd h (hnexc cls)
  | instr w' sFetch sX sExec sMid d cs hform hfetch hexec hmid hendp _ =>
    have hw : w' = w := hfw w' sFetch hfetch
    subst hw
    have hreach0 := hexec
    obtain ⟨sF, drawn, hre⟩ := hexec
    have hproj : projRegs sExec = projRegs s :=
      CertiFFI.Card.Execution.Proof.projRegs_of_execForm hCL hS4 hP hClean hDraws H hre hform
    have hend' := hend sX sExec sMid d cs hform hreach0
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
        false := CertiFFI.Card.Rules.Release.Export.ExcCallOk.gcsOff
      (s := { sX with regs := Register.SEE.set Forms.Branch.RET.form.seeIndex sX.regs })
      (CertiFFI.Card.Rules.Release.Export.ExcCallOk.excCtx_of hSR.off hSR.user hFr)
    have hWK := IsaWitness.Export.RetWriteKeep.stepReady_ret sX Forms.Branch.RET.form.seeIndex
      (IsaWitness.Std.SveV1.sveFetchFrame (reachFetchHyp H) hre H.memCfg).1.1
    have runK : ∀ (d' : DecodedForm inv) (hd' : classify inv w' = some d')
        (c' : Case d'.witness.spec.Fields) (hc' : c' ∈ d'.witness.spec.cases),
        ∃ t1, (c'.prog real d'.fields).run sX = .ok () t1 ∧
          t1.regs._PC = IsaWitness.Forms.Impl.Forms.Branch.normalizedAddress
            (retRegs (Register.SEE.set Forms.Branch.RET.form.seeIndex sX.regs))
            (IsaWitness.Forms.Impl.Forms.Branch.Compare.gprValue x.Rn.toNat
              (Register.SEE.set Forms.Branch.RET.form.seeIndex sX.regs)) ∧
          Register.__BranchTaken.get t1.regs = true ∧
          t1.regs.gpr = sX.regs.gpr ∧ t1.mem = sX.mem := by
      intro d' hd' c' hc'
      obtain ⟨s', hrun, e', m'⟩ := btiShape_run _ _ _ _ (hshape d' hd' c' hc') sX hb0
      have hgcs : IsaWitness.Forms.Impl.Forms.Branch.gcsPushAt s'.regs = false := by
        rw [e']; exact CertiFFI.Card.Rules.Release.Export.ExcCallOk.gcsPushAtOff hgcs0
      obtain ⟨t1, hok, u', ⟨-, ug, um⟩, ht, hm⟩ := ret_prog_run_K x.Rn s' hgcs
        (fun st => StepReady st ∧ st.regs.gpr = sX.regs.gpr ∧ st.mem = sX.mem)
        (fun st h1 h2 => ⟨IsaWitness.Std.UserView.CycleReads.stepReady_same_regs
          (s := { sX with regs := retRegs (Register.SEE.set Forms.Branch.RET.form.seeIndex
            sX.regs) }) (by rw [h1, e']) hWK, by rw [h1, e']; rfl, h2.trans m'⟩)
        (fun st op ⟨hs, hg, hmm⟩ => by
          obtain ⟨t2, run, mem, tags, ev, -, rest⟩ :=
            IsaWitness.ModelIface.Arch.S3ProfileOff.Facts.profileOff st op hs.off hs.user
          have dbg :=
            IsaWitness.ModelIface.Arch.S3ProfileOff.Facts.call_profile_readinessDebug_of_off
              hs.off op run
          exact ⟨t2, run, IsaWitness.Std.UserView.CycleExecuteFrames.stepReady_of_quiet hs mem
            tags ev rest dbg, (gpr_of_ambient rest).trans hg, mem.trans hmm⟩)
      refine ⟨t1, hrun.trans hok, ?_, ?_, ?_, hm.trans um⟩
      · rw [ht, e']; rfl
      · rw [ht]; rfl
      · rw [ht]; exact ug
    obtain ⟨hcs, _, harm⟩ := hform
    rcases harm with ⟨hd, rfl⟩ | ⟨d0, c0', e, hd0, hc0', _, herr, _⟩
    · obtain ⟨t1, hok, hpc, hbt, hg1, hm1⟩ := runK d hd cs hcs
      have hmid' : (cs.prog real d.fields).run sExec = .ok () sMid := by
        rcases hmid with h | ⟨h, _⟩
        · exact h
        · rw [hok] at h; cases h
      rw [hok] at hmid'
      cases hmid'
      have hg : sExec.regs.gpr = s.regs.gpr := gpr_of_projRegs hproj
      refine ⟨?_, ?_, sExec, hendp.memPreserved.trans hm1⟩
      · rw [hendp.pcAdvance]
        simp only [hbt, ↓reduceIte]
        rw [hpc, h30]
        have hv : IsaWitness.Forms.Impl.Forms.Branch.Compare.gprValue (30#5).toNat
            (Register.SEE.set Forms.Branch.RET.form.seeIndex sExec.regs) = s.regs.gpr[30] := by
          simp [IsaWitness.Forms.Impl.Forms.Branch.Compare.gprValue, hg]
        rw [hv, normAddr_id _ _ hlow]
      · rw [gpr_of_endAgree (hend' hok), hg1, hg]
    · obtain ⟨_, hok, _⟩ := runK d0 hd0 c0' hc0'
      rw [hok] at herr
      cases herr

end CertiFFI.Card.Rules.Release.Export.SvebM1b
