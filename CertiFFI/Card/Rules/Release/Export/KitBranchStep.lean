/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Rules.Release.Export.KitBranchRun
public import IsaWitness.ModelIface.Step.Export.BranchWriteKeep
import IsaWitness.Release.Export.UserSveReached

/-!
# `Release.Export.KitBranchStep`: user cycles of the direct branches (card-kit lane L2)

Doug D1999. For an `.instr` cycle `InstrCycle s t` from EL0 whose fetched word decodes to a direct
branch, as `SvebRetArm.ret_gpr_K` for `ret`: the next PC is the branch's successor, the GPR file is
the start state's (with `X30 := PC + 4` for `BL`), and memory is the executing state's. The only
branch premise is no BTI fault at the SEE-set executing state; profiling is the model's quiet calls,
carried by `StepReady` (kept by the branch-type writes: `BranchWriteKeep`). The target must lie
below 2^55 (no top-byte normalization: `normAddr_id`). Each lemma also gives `BTypeNext = 0` at
the end (`EndOfInstructionPost.btypeNextZero`) and names the executing state's `ReachExec`, as
`ret_gpr_KR`, so cards bound its memory with `cycle_el0ReadByte` (the fetch prefix only sets
descriptor flags). `BL`'s GCS push is off from the readiness at the SEE-set executing state
(`ExcCallOk.gcsOff`), not a premise. `B.cond` reads the start state's NZCV (`nzcv_of_projRegs`).

* `b_gpr_K`: `B imm26`, next PC `B.target imm s.regs` (= PC + SignExtend(imm26:00)).
* `bcond_gpr_K`: `B.cond`, next PC the target if `cond` holds of the start PSTATE, else PC + 4.
* `cbz_gpr_K`: `CBZ`/`CBNZ`, next PC the target if the operand's zero test is `iszero`, else PC + 4.
* `bl_gpr_K`: `BL imm26`, next PC the target and `X30 := PC + 4`.
-/

open IsaWitness.Release.Export.SvebM1b (BtiShape)
open IsaWitness.Release.Export.SvebM1b (reachFetchHyp site_mem)
@[expose] public noncomputable section
open CertiFFI.Card.Rules.Release.Export.ExcCallOk
namespace CertiFFI.Card.Rules.Release.Export.KitBranch
open IsaWitness.Std IsaWitness.ModelIface.Model IsaWitness.Forms IsaWitness.Forms.Impl
open IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.UserView
open IsaWitness.Cycle.Proof.User IsaWitness.Cycle.Proof.S3V2.SeeRetryInv
open CertiFFI.Card.Rules.Release.Export.SvebM1b
set_option autoImplicit false

/-- The PC from user-register projections at EL0. -/
theorem pc_of_projRegs {s t : State} (h : projRegs t = projRegs s) (hs : s.regs.PSTATE.EL = 0#2)
    (ht : t.regs.PSTATE.EL = 0#2) : t.regs._PC = s.regs._PC := by
  have e := congrArg UserRegs.pc h
  simpa [projRegs, hs, ht] using e


/-- `PC` and `__BranchTaken` lie outside `CycleAmbient`. -/
theorem pc_avoids_ambient : ∀ y ∈ CycleAmbient, y.overlaps (Loc.field .«_PC») = false := by
  decide

theorem bt_avoids_ambient :
    ∀ y ∈ CycleAmbient, y.overlaps (Loc.field .«__BranchTaken») = false := by
  decide

/-- A quiet call (agreement outside `CycleAmbient`) keeps the PC and `__BranchTaken`. -/
theorem pc_bt_of_ambient [IsaWitness.ModelIface.ModelFacts.Model.LocFrame.Restore.Facts]
    {a b : Regs} (h : Footprint.restore CycleAmbient a b = a) :
    b._PC = a._PC ∧ Register.__BranchTaken.get b = Register.__BranchTaken.get a := by
  have e1 := IsaWitness.ModelIface.ModelFacts.Model.LocFrame.Restore.Facts.agree_of_restore h
    pc_avoids_ambient _ (List.mem_singleton.mpr rfl)
  have e2 := IsaWitness.ModelIface.ModelFacts.Model.LocFrame.Restore.Facts.agree_of_restore h
    bt_avoids_ambient _ (List.mem_singleton.mpr rfl)
  exact ⟨by simpa [Loc.copy] using (congrArg (fun q : Regs => q._PC) e1).symm,
    by simpa [Loc.copy, Register.__BranchTaken] using
      (congrArg (fun q : Regs => q.__BranchTaken) e2).symm⟩

/-- `holds` reads only N, Z, C, V. -/
theorem holds_congr (cond : BitVec 4) {p q : ProcState} (hn : p.N = q.N) (hz : p.Z = q.Z)
    (hc : p.C = q.C) (hv : p.V = q.V) :
    Impl.Forms.Conditional.holds cond p = Impl.Forms.Conditional.holds cond q := by
  simp only [Impl.Forms.Conditional.holds, hn, hz, hc, hv]

/-- NZCV from user-register projections at EL0. -/
theorem nzcv_of_projRegs {s t : State} (h : projRegs t = projRegs s)
    (hs : s.regs.PSTATE.EL = 0#2) (ht : t.regs.PSTATE.EL = 0#2) :
    t.regs.PSTATE.N = s.regs.PSTATE.N ∧ t.regs.PSTATE.Z = s.regs.PSTATE.Z ∧
      t.regs.PSTATE.C = s.regs.PSTATE.C ∧ t.regs.PSTATE.V = s.regs.PSTATE.V := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa [projRegs, hs, ht] using congrArg UserRegs.n h
  · simpa [projRegs, hs, ht] using congrArg UserRegs.z h
  · simpa [projRegs, hs, ht] using congrArg UserRegs.c h
  · simpa [projRegs, hs, ht] using congrArg UserRegs.v h

/-- The compare operand reads only the GPR file. -/
theorem operand_congr {sf : BitVec 1} {n : Nat} {r r' : Regs} (h : r.gpr = r'.gpr) :
    Impl.Forms.Branch.Compare.operand sf n r = Impl.Forms.Branch.Compare.operand sf n r' := by
  simp only [Impl.Forms.Branch.Compare.operand, Impl.Forms.Branch.Compare.gprValue, h]

/-- `BL`'s return address is PC + 4. -/
theorem returnAddress_eq (r : Regs) : Impl.Forms.Branch.BL.returnAddress r = r._PC + 4#64 := by
  simp only [Impl.Forms.Branch.BL.returnAddress]
  rfl

/-- **`B imm26` under a user cycle.** The next PC is the target (below 2^55), the GPR file is the
start state's, memory is the executing state's. -/
theorem b_gpr_K {Q : ∀ {α : Type}, State → Call α → Prop} {V : Prog → Prop}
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
    (hlow : (Impl.Forms.Branch.B.target x s.regs).toNat < 2 ^ 55)
    (hend : ∀ (sX sExec sMid : State) (d : DecodedForm inv) (cs : Case d.witness.spec.Fields),
      ExecForm real inv w sX sExec d cs → (∃ sF drawn, ReachExec s sF sX drawn w) →
      (cs.prog real d.fields).run sExec = .ok () sMid →
      ∀ l : Loc, (∀ y ∈ InstrFrame.endFp, y.overlaps l = false) →
        Agree [l] sMid.regs t.regs) :
    t.regs._PC = Impl.Forms.Branch.B.target x s.regs ∧ t.regs.gpr = s.regs.gpr ∧
      Register.BTypeNext.get t.regs = 0#2 ∧
      ∃ sExec : State, (∃ sF drawn, ReachExec s sF sExec drawn w) ∧ t.mem = sExec.mem := by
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
        (btiCases_shapeG Impl.Forms.Branch.B.exec Impl.Forms.Branch.B.form.seeIndex [] x _ rfl
          real) d' hd' c' hc'
    have hb0 := hbti sX hreach0
    have hR0 : StepReady sX :=
      (IsaWitness.Std.SveV1.sveFetchFrame (reachFetchHyp H) hre H.memCfg).1.1
    have hWK := IsaWitness.Export.BranchWriteKeep.stepReady_dir sX
      Impl.Forms.Branch.B.form.seeIndex .BranchType_DIR (fun h => by cases h) hR0
    have runK : ∀ (d' : DecodedForm inv) (hd' : classify inv w' = some d')
        (c' : Case d'.witness.spec.Fields) (hc' : c' ∈ d'.witness.spec.cases),
        ∃ t1, (c'.prog real d'.fields).run sX = .ok () t1 ∧
          t1.regs._PC = Impl.Forms.Branch.normalizedAddress
            (Register.Branchtypetaken.set .BranchType_DIR
              (Register.SEE.set Impl.Forms.Branch.B.form.seeIndex sX.regs))
            (Impl.Forms.Branch.B.target x
              (Register.SEE.set Impl.Forms.Branch.B.form.seeIndex sX.regs)) ∧
          Register.__BranchTaken.get t1.regs = true ∧
          t1.regs.gpr = sX.regs.gpr ∧ t1.mem = sX.mem := by
      intro d' hd' c' hc'
      obtain ⟨s', hrun, e', m'⟩ := btiShape_run _ _ _ _ (hshape d' hd' c' hc') sX hb0
      obtain ⟨t1, hok, u', ⟨-, ug, um⟩, ht, hm⟩ := b_prog_run_K x s'
        (fun st => StepReady st ∧ st.regs.gpr = sX.regs.gpr ∧ st.mem = sX.mem)
        (fun st h1 h2 => ⟨IsaWitness.Std.UserView.CycleReads.stepReady_same_regs
          (s := { sX with regs := (Register.Branchtypetaken.set .BranchType_DIR
            (Register.SEE.set Impl.Forms.Branch.B.form.seeIndex sX.regs)) }) (by rw [h1, e']) hWK,
          by rw [h1, e']; rfl, h2.trans m'⟩)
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
      have hpcX : sExec.regs._PC = s.regs._PC := pc_of_projRegs hproj hs0 hR0.user.el0
      refine ⟨?_, ?_, hendp.btypeNextZero, sExec, hreach0,
        hendp.memPreserved.trans hm1⟩
      · rw [hendp.pcAdvance]
        simp only [hbt, ↓reduceIte]
        rw [hpc]
        have htg : Impl.Forms.Branch.B.target x
            (Register.SEE.set Impl.Forms.Branch.B.form.seeIndex sExec.regs) =
              Impl.Forms.Branch.B.target x s.regs := by
          simp only [Impl.Forms.Branch.B.target]
          rw [← hpcX]; rfl
        rw [htg, normAddr_id _ _ hlow]
      · rw [gpr_of_endAgree (hend' hok), hg1, hg]
    · obtain ⟨_, hok, _⟩ := runK d0 hd0 c0' hc0'
      rw [hok] at herr
      cases herr

/-- **`B.cond` under a user cycle.** The next PC is the target (below 2^55) if `cond` holds of the
start PSTATE, else PC + 4; the GPR file is the start state's; memory is the executing state's. -/
theorem bcond_gpr_K {Q : ∀ {α : Type}, State → Call α → Prop} {V : Prog → Prop}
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
    (hlow : (Impl.Forms.Branch.Cond.target x.imm19 s.regs).toNat < 2 ^ 55)
    (hend : ∀ (sX sExec sMid : State) (d : DecodedForm inv) (cs : Case d.witness.spec.Fields),
      ExecForm real inv w sX sExec d cs → (∃ sF drawn, ReachExec s sF sX drawn w) →
      (cs.prog real d.fields).run sExec = .ok () sMid →
      ∀ l : Loc, (∀ y ∈ InstrFrame.endFp, y.overlaps l = false) →
        Agree [l] sMid.regs t.regs) :
    t.regs._PC = (if Impl.Forms.Conditional.holds x.cond s.regs.PSTATE then
        Impl.Forms.Branch.Cond.target x.imm19 s.regs else s.regs._PC + 4#64) ∧
      t.regs.gpr = s.regs.gpr ∧ Register.BTypeNext.get t.regs = 0#2 ∧
      ∃ sExec : State, (∃ sF drawn, ReachExec s sF sExec drawn w) ∧ t.mem = sExec.mem := by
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
    obtain ⟨-, -, eu, -, -⟩ := site_mem Impl.Forms.Branch.BCond.form.seeIndex H hre
    have hSR : StepReady
        { sX with regs := Register.SEE.set Impl.Forms.Branch.BCond.form.seeIndex sX.regs } :=
      eu.1.1.1.1
    have hbX : Register.__BranchTaken.get sX.regs = false :=
      (IsaWitness.Std.SveV1.reachedPc ⟨H.ready, H.hacc, H.tr, H.noResidual, H.noStep,
        H.hnoReset, H.hnoIllegal, H.syncCfg, H.nonSecure, H.hdataBacked⟩ hre).2
    have hWK := IsaWitness.Export.BranchWriteKeep.stepReady_dir sX
      Impl.Forms.Branch.BCond.form.seeIndex .BranchType_DIR (fun h => by cases h) hR0
    let K : State → Prop := fun st => StepReady st ∧ st.regs.gpr = sX.regs.gpr ∧
      st.mem = sX.mem ∧ st.regs._PC = sX.regs._PC ∧ Register.__BranchTaken.get st.regs = false
    have hprofK : ProfKeeps K := fun st op ⟨hs, hg, hmm, hp, hb⟩ => by
      obtain ⟨t2, run, mem, tags, ev, -, rest⟩ :=
        IsaWitness.ModelIface.Arch.S3ProfileOff.Facts.profileOff st op hs.off hs.user
      have dbg :=
        IsaWitness.ModelIface.Arch.S3ProfileOff.Facts.call_profile_readinessDebug_of_off
          hs.off op run
      obtain ⟨ep, eb⟩ := pc_bt_of_ambient rest
      exact ⟨t2, run, IsaWitness.Std.UserView.CycleExecuteFrames.stepReady_of_quiet hs mem
        tags ev rest dbg, (gpr_of_ambient rest).trans hg, mem.trans hmm, ep.trans hp,
        eb.trans hb⟩
    have runK : ∀ (d' : DecodedForm inv) (hd' : classify inv w' = some d')
        (c' : Case d'.witness.spec.Fields) (hc' : c' ∈ d'.witness.spec.cases),
        ∃ t1, (c'.prog real d'.fields).run sX = .ok () t1 ∧ t1.regs.gpr = sX.regs.gpr ∧
          t1.mem = sX.mem ∧
          (Impl.Forms.Conditional.holds x.cond sX.regs.PSTATE = true →
            t1.regs._PC = Impl.Forms.Branch.normalizedAddress
              (Register.Branchtypetaken.set .BranchType_DIR
                (Register.SEE.set Impl.Forms.Branch.BCond.form.seeIndex sX.regs))
              (Impl.Forms.Branch.Cond.target x.imm19
                (Register.SEE.set Impl.Forms.Branch.BCond.form.seeIndex sX.regs)) ∧
            Register.__BranchTaken.get t1.regs = true) ∧
          (Impl.Forms.Conditional.holds x.cond sX.regs.PSTATE = false →
            t1.regs._PC = sX.regs._PC ∧ Register.__BranchTaken.get t1.regs = false) := by
      intro d' hd' c' hc'
      obtain ⟨s', hrun, e', m'⟩ := btiShape_run _ _ _ _ (hshape d' hd' c' hc') sX hb0
      obtain ⟨t1, hok, u', ⟨-, ug, um, up, ub⟩, hm, htk, hnt⟩ :=
        cond_prog_run_K x.cond x.imm19 s' K
          (fun st h1 h2 => ⟨IsaWitness.Std.UserView.CycleReads.stepReady_same_regs
            (s := { sX with regs := (Register.SEE.set Impl.Forms.Branch.BCond.form.seeIndex
              sX.regs) }) (by rw [h1, e']) hSR,
            by rw [h1, e']; rfl, h2.trans m', by rw [h1, e']; rfl, by rw [h1, e']; exact hbX⟩)
          (fun st h1 h2 => ⟨IsaWitness.Std.UserView.CycleReads.stepReady_same_regs
            (s := { sX with regs := (Register.Branchtypetaken.set .BranchType_DIR
              (Register.SEE.set Impl.Forms.Branch.BCond.form.seeIndex sX.regs)) })
              (by rw [h1, e']) hWK,
            by rw [h1, e']; rfl, h2.trans m', by rw [h1, e']; rfl, by rw [h1, e']; exact hbX⟩)
          hprofK
      have hps : s'.regs.PSTATE = sX.regs.PSTATE := by rw [e']; rfl
      refine ⟨t1, hrun.trans hok, ?_, hm.trans um, fun hh => ?_, fun hh => ?_⟩
      · cases hc : Impl.Forms.Conditional.holds x.cond s'.regs.PSTATE
        · rw [hnt hc]; exact ug
        · rw [htk hc]; exact ug
      · rw [← hps] at hh
        rw [htk hh, e']; exact ⟨rfl, rfl⟩
      · rw [← hps] at hh
        rw [hnt hh]; exact ⟨up, ub⟩
    obtain ⟨hcs, _, harm⟩ := hform
    rcases harm with ⟨hd, rfl⟩ | ⟨d0, c0', e, hd0, hc0', _, herr, _⟩
    · obtain ⟨t1, hok, hg1, hm1, htk, hnt⟩ := runK d hd cs hcs
      have hmid' : (cs.prog real d.fields).run sExec = .ok () sMid := by
        rcases hmid with h | ⟨h, _⟩
        · exact h
        · rw [hok] at h; cases h
      rw [hok] at hmid'
      cases hmid'
      have hg : sExec.regs.gpr = s.regs.gpr := gpr_of_projRegs hproj
      have hpcX : sExec.regs._PC = s.regs._PC := pc_of_projRegs hproj hs0 hR0.user.el0
      obtain ⟨hn, hz, hc, hv⟩ := nzcv_of_projRegs hproj hs0 hR0.user.el0
      have hhold : Impl.Forms.Conditional.holds x.cond sExec.regs.PSTATE =
          Impl.Forms.Conditional.holds x.cond s.regs.PSTATE := holds_congr x.cond hn hz hc hv
      refine ⟨?_, ?_, hendp.btypeNextZero, sExec, hreach0,
        hendp.memPreserved.trans hm1⟩
      · rw [hendp.pcAdvance, ← hhold]
        cases hh : Impl.Forms.Conditional.holds x.cond sExec.regs.PSTATE
        · obtain ⟨hp1, hb1⟩ := hnt hh
          simp only [hb1, Bool.false_eq_true, ↓reduceIte, hp1, hpcX]
        · obtain ⟨hp1, hb1⟩ := htk hh
          simp only [hb1, ↓reduceIte, hp1]
          have htg : Impl.Forms.Branch.Cond.target x.imm19
              (Register.SEE.set Impl.Forms.Branch.BCond.form.seeIndex sExec.regs) =
                Impl.Forms.Branch.Cond.target x.imm19 s.regs := by
            simp only [Impl.Forms.Branch.Cond.target]
            rw [← hpcX]; rfl
          rw [htg, normAddr_id _ _ hlow]
      · rw [gpr_of_endAgree (hend' hok), hg1, hg]
    · obtain ⟨_, hok, _⟩ := runK d0 hd0 c0' hc0'
      rw [hok] at herr
      cases herr

/-- **`CBZ` under a user cycle.** The next PC is the target (below 2^55) if the start operand
(`Xt`/`Wt`, `sf`) is zero, else PC + 4; the GPR file is the start state's; memory is the
executing state's. -/
theorem cbz_gpr_K {Q : ∀ {α : Type}, State → Call α → Prop} {V : Prog → Prop}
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
    (hlow : (Impl.Forms.Branch.Compare.target x.imm19 s.regs).toNat < 2 ^ 55)
    (hend : ∀ (sX sExec sMid : State) (d : DecodedForm inv) (cs : Case d.witness.spec.Fields),
      ExecForm real inv w sX sExec d cs → (∃ sF drawn, ReachExec s sF sX drawn w) →
      (cs.prog real d.fields).run sExec = .ok () sMid →
      ∀ l : Loc, (∀ y ∈ InstrFrame.endFp, y.overlaps l = false) →
        Agree [l] sMid.regs t.regs) :
    t.regs._PC = (if IsZero (Impl.Forms.Branch.Compare.operand x.sf x.Rt.toNat s.regs) then
        Impl.Forms.Branch.Compare.target x.imm19 s.regs else s.regs._PC + 4#64) ∧
      t.regs.gpr = s.regs.gpr ∧ Register.BTypeNext.get t.regs = 0#2 ∧
      ∃ sExec : State, (∃ sF drawn, ReachExec s sF sExec drawn w) ∧ t.mem = sExec.mem := by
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
    obtain ⟨-, -, eu, -, -⟩ := site_mem Impl.Forms.Branch.CBZ.form.seeIndex H hre
    have hSR : StepReady
        { sX with regs := Register.SEE.set Impl.Forms.Branch.CBZ.form.seeIndex sX.regs } :=
      eu.1.1.1.1
    have hbX : Register.__BranchTaken.get sX.regs = false :=
      (IsaWitness.Std.SveV1.reachedPc ⟨H.ready, H.hacc, H.tr, H.noResidual, H.noStep,
        H.hnoReset, H.hnoIllegal, H.syncCfg, H.nonSecure, H.hdataBacked⟩ hre).2
    have hWK := IsaWitness.Export.BranchWriteKeep.stepReady_dir sX
      Impl.Forms.Branch.CBZ.form.seeIndex .BranchType_DIR (fun h => by cases h) hR0
    let K : State → Prop := fun st => StepReady st ∧ st.regs.gpr = sX.regs.gpr ∧
      st.mem = sX.mem ∧ st.regs._PC = sX.regs._PC ∧ Register.__BranchTaken.get st.regs = false
    have hprofK : ProfKeeps K := fun st op ⟨hs, hg, hmm, hp, hb⟩ => by
      obtain ⟨t2, run, mem, tags, ev, -, rest⟩ :=
        IsaWitness.ModelIface.Arch.S3ProfileOff.Facts.profileOff st op hs.off hs.user
      have dbg :=
        IsaWitness.ModelIface.Arch.S3ProfileOff.Facts.call_profile_readinessDebug_of_off
          hs.off op run
      obtain ⟨ep, eb⟩ := pc_bt_of_ambient rest
      exact ⟨t2, run, IsaWitness.Std.UserView.CycleExecuteFrames.stepReady_of_quiet hs mem
        tags ev rest dbg, (gpr_of_ambient rest).trans hg, mem.trans hmm, ep.trans hp,
        eb.trans hb⟩
    have runK : ∀ (d' : DecodedForm inv) (hd' : classify inv w' = some d')
        (c' : Case d'.witness.spec.Fields) (hc' : c' ∈ d'.witness.spec.cases),
        ∃ t1, (c'.prog real d'.fields).run sX = .ok () t1 ∧ t1.regs.gpr = sX.regs.gpr ∧
          t1.mem = sX.mem ∧
          ((IsZero (Impl.Forms.Branch.Compare.operand x.sf x.Rt.toNat sX.regs) == true) = true →
            t1.regs._PC = Impl.Forms.Branch.normalizedAddress
              (Register.Branchtypetaken.set .BranchType_DIR
                (Register.SEE.set Impl.Forms.Branch.CBZ.form.seeIndex sX.regs))
              (Impl.Forms.Branch.Compare.target x.imm19
                (Register.SEE.set Impl.Forms.Branch.CBZ.form.seeIndex sX.regs)) ∧
            Register.__BranchTaken.get t1.regs = true) ∧
          ((IsZero (Impl.Forms.Branch.Compare.operand x.sf x.Rt.toNat sX.regs) == true) = false →
            t1.regs._PC = sX.regs._PC ∧ Register.__BranchTaken.get t1.regs = false) := by
      intro d' hd' c' hc'
      obtain ⟨s', hrun, e', m'⟩ := btiShape_run _ _ _ _ (hshape d' hd' c' hc') sX hb0
      obtain ⟨t1, hok, u', ⟨-, ug, um, up, ub⟩, hm, htk, hnt⟩ :=
        compare_prog_run_K true x.sf x.Rt x.imm19 s' K
          (fun st h1 h2 => ⟨IsaWitness.Std.UserView.CycleReads.stepReady_same_regs
            (s := { sX with regs := (Register.SEE.set Impl.Forms.Branch.CBZ.form.seeIndex
              sX.regs) }) (by rw [h1, e']) hSR,
            by rw [h1, e']; rfl, h2.trans m', by rw [h1, e']; rfl, by rw [h1, e']; exact hbX⟩)
          (fun st h1 h2 => ⟨IsaWitness.Std.UserView.CycleReads.stepReady_same_regs
            (s := { sX with regs := (Register.Branchtypetaken.set .BranchType_DIR
              (Register.SEE.set Impl.Forms.Branch.CBZ.form.seeIndex sX.regs)) })
              (by rw [h1, e']) hWK,
            by rw [h1, e']; rfl, h2.trans m', by rw [h1, e']; rfl, by rw [h1, e']; exact hbX⟩)
          hprofK
      have hps : Impl.Forms.Branch.Compare.operand x.sf x.Rt.toNat s'.regs =
          Impl.Forms.Branch.Compare.operand x.sf x.Rt.toNat sX.regs :=
        operand_congr (by rw [e']; rfl)
      refine ⟨t1, hrun.trans hok, ?_, hm.trans um, fun hh => ?_, fun hh => ?_⟩
      · cases hc : (IsZero (Impl.Forms.Branch.Compare.operand x.sf x.Rt.toNat s'.regs) == true)
        · rw [hnt hc]; exact ug
        · rw [htk hc]; exact ug
      · rw [← hps] at hh
        rw [htk hh, e']; exact ⟨rfl, rfl⟩
      · rw [← hps] at hh
        rw [hnt hh]; exact ⟨up, ub⟩
    obtain ⟨hcs, _, harm⟩ := hform
    rcases harm with ⟨hd, rfl⟩ | ⟨d0, c0', e, hd0, hc0', _, herr, _⟩
    · obtain ⟨t1, hok, hg1, hm1, htk, hnt⟩ := runK d hd cs hcs
      have hmid' : (cs.prog real d.fields).run sExec = .ok () sMid := by
        rcases hmid with h | ⟨h, _⟩
        · exact h
        · rw [hok] at h; cases h
      rw [hok] at hmid'
      cases hmid'
      have hg : sExec.regs.gpr = s.regs.gpr := gpr_of_projRegs hproj
      have hpcX : sExec.regs._PC = s.regs._PC := pc_of_projRegs hproj hs0 hR0.user.el0
      have hop : Impl.Forms.Branch.Compare.operand x.sf x.Rt.toNat sExec.regs =
          Impl.Forms.Branch.Compare.operand x.sf x.Rt.toNat s.regs := operand_congr hg
      refine ⟨?_, ?_, hendp.btypeNextZero, sExec, hreach0,
        hendp.memPreserved.trans hm1⟩
      · rw [hendp.pcAdvance, ← hop]
        cases hh : IsZero (Impl.Forms.Branch.Compare.operand x.sf x.Rt.toNat sExec.regs)
        · obtain ⟨hp1, hb1⟩ := hnt (by simp [hh])
          simp only [hb1, Bool.false_eq_true, ↓reduceIte, hp1, hpcX]
        · obtain ⟨hp1, hb1⟩ := htk (by simp [hh])
          simp only [hb1, ↓reduceIte, hp1]
          have htg : Impl.Forms.Branch.Compare.target x.imm19
              (Register.SEE.set Impl.Forms.Branch.CBZ.form.seeIndex sExec.regs) =
                Impl.Forms.Branch.Compare.target x.imm19 s.regs := by
            simp only [Impl.Forms.Branch.Compare.target]
            rw [← hpcX]; rfl
          rw [htg, normAddr_id _ _ hlow]
      · rw [gpr_of_endAgree (hend' hok), hg1, hg]
    · obtain ⟨_, hok, _⟩ := runK d0 hd0 c0' hc0'
      rw [hok] at herr
      cases herr

/-- **`BL imm26` under a user cycle.** The next PC is the target (below 2^55), the GPR file is the
start state's with `X30 := PC + 4` (the return address), memory is the executing state's. The GCS
push is off (`ExcCallOk.gcsOff`, from the readiness at the SEE-set executing state). -/
theorem bl_gpr_K {Q : ∀ {α : Type}, State → Call α → Prop} {V : Prog → Prop}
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
    (hlow : (Impl.Forms.Branch.BL.target x s.regs).toNat < 2 ^ 55)
    (hend : ∀ (sX sExec sMid : State) (d : DecodedForm inv) (cs : Case d.witness.spec.Fields),
      ExecForm real inv w sX sExec d cs → (∃ sF drawn, ReachExec s sF sX drawn w) →
      (cs.prog real d.fields).run sExec = .ok () sMid →
      ∀ l : Loc, (∀ y ∈ InstrFrame.endFp, y.overlaps l = false) →
        Agree [l] sMid.regs t.regs) :
    t.regs._PC = Impl.Forms.Branch.BL.target x s.regs ∧
      t.regs.gpr = s.regs.gpr.set 30 (s.regs._PC + 4#64) (by decide) ∧
      Register.BTypeNext.get t.regs = 0#2 ∧
      ∃ sExec : State, (∃ sF drawn, ReachExec s sF sExec drawn w) ∧ t.mem = sExec.mem := by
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
        (btiCases_shapeG Impl.Forms.Branch.BL.exec Impl.Forms.Branch.BL.form.seeIndex [] x _ rfl
          real) d' hd' c' hc'
    have hb0 := hbti sX hreach0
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
    have runK : ∀ (d' : DecodedForm inv) (hd' : classify inv w' = some d')
        (c' : Case d'.witness.spec.Fields) (hc' : c' ∈ d'.witness.spec.cases),
        ∃ t1, (c'.prog real d'.fields).run sX = .ok () t1 ∧
          t1.regs._PC = Impl.Forms.Branch.normalizedAddress
            (Register.Branchtypetaken.set .BranchType_DIRCALL
              (Register.R30.set (Impl.Forms.Branch.BL.returnAddress sX.regs)
                (Register.SEE.set Impl.Forms.Branch.BL.form.seeIndex sX.regs)))
            (Impl.Forms.Branch.BL.target x
              (Register.SEE.set Impl.Forms.Branch.BL.form.seeIndex sX.regs)) ∧
          Register.__BranchTaken.get t1.regs = true ∧
          t1.regs.gpr = sX.regs.gpr.set 30 (Impl.Forms.Branch.BL.returnAddress sX.regs)
            (by decide) ∧ t1.mem = sX.mem := by
      intro d' hd' c' hc'
      obtain ⟨s', hrun, e', m'⟩ := btiShape_run _ _ _ _ (hshape d' hd' c' hc') sX hb0
      have hgcs : Impl.Forms.Branch.gcsPushAt s'.regs = false := by
        rw [e']; exact IsaWitness.Release.Export.ExcCallOk.gcsPushAtOff hgcs0
      obtain ⟨t1, hok, u', ⟨-, ug, um⟩, ht, hm⟩ := bl_prog_run_K x s' hgcs
        (fun st => StepReady st ∧ st.regs.gpr = sX.regs.gpr.set 30
          (Impl.Forms.Branch.BL.returnAddress sX.regs) (by decide) ∧ st.mem = sX.mem)
        (fun st h1 h2 => ⟨IsaWitness.Std.UserView.CycleReads.stepReady_same_regs
          (s := { sX with regs := (Register.Branchtypetaken.set .BranchType_DIRCALL
            (Register.R30.set (Impl.Forms.Branch.BL.returnAddress sX.regs)
              (Register.SEE.set Impl.Forms.Branch.BL.form.seeIndex sX.regs))) })
          (by rw [h1, e']; rfl) hWK,
          by rw [h1, e']; rfl, h2.trans m'⟩)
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
      have hpcX : sExec.regs._PC = s.regs._PC := pc_of_projRegs hproj hs0 hR0.user.el0
      refine ⟨?_, ?_, hendp.btypeNextZero, sExec, hreach0,
        hendp.memPreserved.trans hm1⟩
      · rw [hendp.pcAdvance]
        simp only [hbt, ↓reduceIte]
        rw [hpc]
        have htg : Impl.Forms.Branch.BL.target x
            (Register.SEE.set Impl.Forms.Branch.BL.form.seeIndex sExec.regs) =
              Impl.Forms.Branch.BL.target x s.regs := by
          simp only [Impl.Forms.Branch.BL.target]
          rw [← hpcX]; rfl
        rw [htg, normAddr_id _ _ hlow]
      · rw [gpr_of_endAgree (hend' hok), hg1, hg]
        rw [returnAddress_eq, hpcX]
    · obtain ⟨_, hok, _⟩ := runK d0 hd0 c0' hc0'
      rw [hok] at herr
      cases herr

/-- **`CBNZ` under a user cycle.** The next PC is the target (below 2^55) if the start operand
(`Xt`/`Wt`, `sf`) is zero, else PC + 4; the GPR file is the start state's; memory is the
executing state's. -/
theorem cbnz_gpr_K {Q : ∀ {α : Type}, State → Call α → Prop} {V : Prog → Prop}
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
    (hlow : (Impl.Forms.Branch.Compare.target x.imm19 s.regs).toNat < 2 ^ 55)
    (hend : ∀ (sX sExec sMid : State) (d : DecodedForm inv) (cs : Case d.witness.spec.Fields),
      ExecForm real inv w sX sExec d cs → (∃ sF drawn, ReachExec s sF sX drawn w) →
      (cs.prog real d.fields).run sExec = .ok () sMid →
      ∀ l : Loc, (∀ y ∈ InstrFrame.endFp, y.overlaps l = false) →
        Agree [l] sMid.regs t.regs) :
    t.regs._PC = (if IsZero (Impl.Forms.Branch.Compare.operand x.sf x.Rt.toNat s.regs) then
        s.regs._PC + 4#64 else Impl.Forms.Branch.Compare.target x.imm19 s.regs) ∧
      t.regs.gpr = s.regs.gpr ∧ Register.BTypeNext.get t.regs = 0#2 ∧
      ∃ sExec : State, (∃ sF drawn, ReachExec s sF sExec drawn w) ∧ t.mem = sExec.mem := by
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
    obtain ⟨-, -, eu, -, -⟩ := site_mem Impl.Forms.Branch.CBNZ.form.seeIndex H hre
    have hSR : StepReady
        { sX with regs := Register.SEE.set Impl.Forms.Branch.CBNZ.form.seeIndex sX.regs } :=
      eu.1.1.1.1
    have hbX : Register.__BranchTaken.get sX.regs = false :=
      (IsaWitness.Std.SveV1.reachedPc ⟨H.ready, H.hacc, H.tr, H.noResidual, H.noStep,
        H.hnoReset, H.hnoIllegal, H.syncCfg, H.nonSecure, H.hdataBacked⟩ hre).2
    have hWK := IsaWitness.Export.BranchWriteKeep.stepReady_dir sX
      Impl.Forms.Branch.CBNZ.form.seeIndex .BranchType_DIR (fun h => by cases h) hR0
    let K : State → Prop := fun st => StepReady st ∧ st.regs.gpr = sX.regs.gpr ∧
      st.mem = sX.mem ∧ st.regs._PC = sX.regs._PC ∧ Register.__BranchTaken.get st.regs = false
    have hprofK : ProfKeeps K := fun st op ⟨hs, hg, hmm, hp, hb⟩ => by
      obtain ⟨t2, run, mem, tags, ev, -, rest⟩ :=
        IsaWitness.ModelIface.Arch.S3ProfileOff.Facts.profileOff st op hs.off hs.user
      have dbg :=
        IsaWitness.ModelIface.Arch.S3ProfileOff.Facts.call_profile_readinessDebug_of_off
          hs.off op run
      obtain ⟨ep, eb⟩ := pc_bt_of_ambient rest
      exact ⟨t2, run, IsaWitness.Std.UserView.CycleExecuteFrames.stepReady_of_quiet hs mem
        tags ev rest dbg, (gpr_of_ambient rest).trans hg, mem.trans hmm, ep.trans hp,
        eb.trans hb⟩
    have runK : ∀ (d' : DecodedForm inv) (hd' : classify inv w' = some d')
        (c' : Case d'.witness.spec.Fields) (hc' : c' ∈ d'.witness.spec.cases),
        ∃ t1, (c'.prog real d'.fields).run sX = .ok () t1 ∧ t1.regs.gpr = sX.regs.gpr ∧
          t1.mem = sX.mem ∧
          ((IsZero (Impl.Forms.Branch.Compare.operand x.sf x.Rt.toNat sX.regs) == false) = true →
            t1.regs._PC = Impl.Forms.Branch.normalizedAddress
              (Register.Branchtypetaken.set .BranchType_DIR
                (Register.SEE.set Impl.Forms.Branch.CBNZ.form.seeIndex sX.regs))
              (Impl.Forms.Branch.Compare.target x.imm19
                (Register.SEE.set Impl.Forms.Branch.CBNZ.form.seeIndex sX.regs)) ∧
            Register.__BranchTaken.get t1.regs = true) ∧
          ((IsZero (Impl.Forms.Branch.Compare.operand x.sf x.Rt.toNat sX.regs) == false) = false →
            t1.regs._PC = sX.regs._PC ∧ Register.__BranchTaken.get t1.regs = false) := by
      intro d' hd' c' hc'
      obtain ⟨s', hrun, e', m'⟩ := btiShape_run _ _ _ _ (hshape d' hd' c' hc') sX hb0
      obtain ⟨t1, hok, u', ⟨-, ug, um, up, ub⟩, hm, htk, hnt⟩ :=
        compare_prog_run_K false x.sf x.Rt x.imm19 s' K
          (fun st h1 h2 => ⟨IsaWitness.Std.UserView.CycleReads.stepReady_same_regs
            (s := { sX with regs := (Register.SEE.set Impl.Forms.Branch.CBNZ.form.seeIndex
              sX.regs) }) (by rw [h1, e']) hSR,
            by rw [h1, e']; rfl, h2.trans m', by rw [h1, e']; rfl, by rw [h1, e']; exact hbX⟩)
          (fun st h1 h2 => ⟨IsaWitness.Std.UserView.CycleReads.stepReady_same_regs
            (s := { sX with regs := (Register.Branchtypetaken.set .BranchType_DIR
              (Register.SEE.set Impl.Forms.Branch.CBNZ.form.seeIndex sX.regs)) })
              (by rw [h1, e']) hWK,
            by rw [h1, e']; rfl, h2.trans m', by rw [h1, e']; rfl, by rw [h1, e']; exact hbX⟩)
          hprofK
      have hps : Impl.Forms.Branch.Compare.operand x.sf x.Rt.toNat s'.regs =
          Impl.Forms.Branch.Compare.operand x.sf x.Rt.toNat sX.regs :=
        operand_congr (by rw [e']; rfl)
      refine ⟨t1, hrun.trans hok, ?_, hm.trans um, fun hh => ?_, fun hh => ?_⟩
      · cases hc : (IsZero (Impl.Forms.Branch.Compare.operand x.sf x.Rt.toNat s'.regs) == false)
        · rw [hnt hc]; exact ug
        · rw [htk hc]; exact ug
      · rw [← hps] at hh
        rw [htk hh, e']; exact ⟨rfl, rfl⟩
      · rw [← hps] at hh
        rw [hnt hh]; exact ⟨up, ub⟩
    obtain ⟨hcs, _, harm⟩ := hform
    rcases harm with ⟨hd, rfl⟩ | ⟨d0, c0', e, hd0, hc0', _, herr, _⟩
    · obtain ⟨t1, hok, hg1, hm1, htk, hnt⟩ := runK d hd cs hcs
      have hmid' : (cs.prog real d.fields).run sExec = .ok () sMid := by
        rcases hmid with h | ⟨h, _⟩
        · exact h
        · rw [hok] at h; cases h
      rw [hok] at hmid'
      cases hmid'
      have hg : sExec.regs.gpr = s.regs.gpr := gpr_of_projRegs hproj
      have hpcX : sExec.regs._PC = s.regs._PC := pc_of_projRegs hproj hs0 hR0.user.el0
      have hop : Impl.Forms.Branch.Compare.operand x.sf x.Rt.toNat sExec.regs =
          Impl.Forms.Branch.Compare.operand x.sf x.Rt.toNat s.regs := operand_congr hg
      refine ⟨?_, ?_, hendp.btypeNextZero, sExec, hreach0,
        hendp.memPreserved.trans hm1⟩
      · rw [hendp.pcAdvance, ← hop]
        cases hh : IsZero (Impl.Forms.Branch.Compare.operand x.sf x.Rt.toNat sExec.regs)
        · obtain ⟨hp1, hb1⟩ := htk (by simp [hh])
          simp only [hb1, Bool.false_eq_true, ↓reduceIte, hp1]
          have htg : Impl.Forms.Branch.Compare.target x.imm19
              (Register.SEE.set Impl.Forms.Branch.CBNZ.form.seeIndex sExec.regs) =
                Impl.Forms.Branch.Compare.target x.imm19 s.regs := by
            simp only [Impl.Forms.Branch.Compare.target]
            rw [← hpcX]; rfl
          rw [htg, normAddr_id _ _ hlow]
        · obtain ⟨hp1, hb1⟩ := hnt (by simp [hh])
          simp only [hb1, Bool.false_eq_true, ↓reduceIte, hp1, hpcX]
      · rw [gpr_of_endAgree (hend' hok), hg1, hg]
    · obtain ⟨_, hok, _⟩ := runK d0 hd0 c0' hc0'
      rw [hok] at herr
      cases herr

end CertiFFI.Card.Rules.Release.Export.KitBranch
