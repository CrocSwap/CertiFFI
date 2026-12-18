/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Rules.Release.Export.SvebRet
public import CertiFFI.Card.Rules.Cycle.Interface.ProgramRun
public import CertiFFI.Card.Execution.Cycle.Export.Mid

/-!
# `Release.Export.SvebRetStep`: an `.instr` cycle of `ret` (Doug D1746; M1b B1c)

For a cycle `InstrCycle s t` whose fetched word decodes to `ret Xn`, with the branch-target check
off (`btiFault`), the control stack push off (`gcsPushAt`) and the profile calls register- and
memory-quiet (`hprof`) at the post-prefix state: the executing state has the start state's user
registers, `sMid` has `retFinal Rn` of the post-prefix registers (`PC := address`,
`__BranchTaken := true`) and `sExec`'s memory, and (`ret_step`) the next PC is that address.

Hypothesis kinds: `hP`, `hClean`, `hDraws` are release facts (supplied argument-free by the release
chain at `s3Canon`); `hend` and `hfw` are discharged by `SvebStepHyps.hend_of` / `hfw_of_fetch`;
`hpure` is `pure_AccessDescriptor`; the rest are card facts.
-/

@[expose] public section
namespace CertiFFI.Card.Rules.Release.Export.SvebM1b
open IsaWitness.Std IsaWitness.ModelIface.Model IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof
open IsaWitness.Std.UserView IsaWitness.Cycle.Proof.User IsaWitness.Cycle.Proof.S3V2.SeeRetryInv
open IsaWitness.Forms.Impl
set_option autoImplicit false

/-- The `ret` side conditions at the post-prefix state with registers `r`. DO NOT CITE: the
profile clause (all registers kept) is likely unsatisfiable (the PMU writes `CycleAmbient`); use
`SvebRetArm` (`ret_arm`, `ret_gpr_K`), which carries `StepReady` through profiling instead. -/
def RetReady (r : Regs) (m : Std.ExtHashMap Nat (BitVec 8)) : Prop :=
  IsaWitness.Forms.Impl.Forms.Branch.gcsPushAt r = false ∧
  ∀ (st : State) (op : ProfOp), st.regs = retRegs r → st.mem = m →
    ∃ t, (Call.profile op).run st = .ok () t ∧ t.regs = st.regs ∧ t.mem = st.mem

/-- A `ret` case program runs to `retFinal` of the post-prefix registers. -/
theorem ret_case_run (real : Type) [SailReal real] (Rn : BitVec 5) (p : Prog)
    (hp : BtiShape Forms.Branch.RET.form.seeIndex [4009]
        (IsaWitness.Forms.Impl.Forms.Branch.Return.program Rn) p) (s : State)
    (hbti : ∀ s' : State, s'.regs = Register.SEE.set Forms.Branch.RET.form.seeIndex s.regs →
        btiFault s' = false)
    (hready : RetReady (Register.SEE.set Forms.Branch.RET.form.seeIndex s.regs) s.mem) :
    ∃ t, p.run s = .ok () t ∧ t.regs = retFinal Rn (Register.SEE.set Forms.Branch.RET.form.seeIndex
        s.regs) ∧
      t.mem = s.mem := by
  obtain ⟨s', h, e, m⟩ := btiShape_run _ _ _ p hp s hbti
  obtain ⟨hg, hprof⟩ := hready
  obtain ⟨t, ht, et, mt⟩ := ret_prog_run Rn s' (by rw [e]; exact hg)
    (fun st op h1 h2 => hprof st op (by rw [h1, e]) (by rw [h2, m]))
  exact ⟨t, h.trans ht, by rw [et, e], by rw [mt, m]⟩

variable {Q : ∀ {α : Type}, State → Call α → Prop} {V : Prog → Prop}
  (I : IsaWitness.Forms.Api.Instance Q V) (hI : I.data = IsaWitness.Forms.Export.data)
  [IsaWitness.Forms.Export.Inventory.MissingSysValid Q V]

theorem ret_instr
    [IsaWitness.ModelIface.ModelFacts.ForArch]
    [IsaWitness.ModelIface.ModelFacts.Kit.Memory.Internal.Security.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.Facts.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.PropsWalk.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchWord.Facts]
    [IsaWitness.ModelIface.Step.S3ExecSet.Facts]
    [IsaWitness.ModelIface.Step.S3ExecChain.Facts]
    [IsaWitness.ModelIface.Step.S3MemHelpers.Facts]
    [IsaWitness.ModelIface.Arch.S3Fetch.Facts]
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
    (hreach : ∀ s0 : State, (∃ sF drawn, ReachExec s sF s0 drawn w) →
      (∀ s' : State, s'.regs = Register.SEE.set Forms.Branch.RET.form.seeIndex s0.regs → btiFault
          s' = false) ∧
      RetReady (Register.SEE.set Forms.Branch.RET.form.seeIndex s0.regs) s0.mem)
    (endFp : Footprint)
    (hend : ∀ (sX sExec sMid : State) (d : DecodedForm inv) (cs : Case d.witness.spec.Fields),
      ExecForm real inv w sX sExec d cs → (∃ sF drawn, ReachExec s sF sX drawn w) →
      (cs.prog real d.fields).run sExec = .ok () sMid →
      ∀ l : Loc, (∀ y ∈ endFp, y.overlaps l = false) → Agree [l] sMid.regs t.regs) :
    ∃ sExec sMid : State,
      (∃ sF drawn, ReachExec s sF sExec drawn w) ∧ projRegs sExec = projRegs s ∧
      sMid.regs = retFinal x.Rn (Register.SEE.set Forms.Branch.RET.form.seeIndex sExec.regs) ∧
      sMid.mem = sExec.mem ∧ EndOfInstructionPost sMid t ∧
      ∀ l : Loc, (∀ y ∈ endFp, y.overlaps l = false) → Agree [l] sMid.regs t.regs := by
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
    obtain ⟨hcs, _, harm⟩ := hform
    have hshape := fun (d' : DecodedForm inv) (hd' : classify inv w' = some d')
        (c' : Case d'.witness.spec.Fields) (hc' : c' ∈ d'.witness.spec.cases) =>
      case_transfer I hI (real := real) H.invCanon _ Forms.Branch.RET.data rfl w' hcf x hx
        (BtiShape Forms.Branch.RET.form.seeIndex [4009]
            (IsaWitness.Forms.Impl.Forms.Branch.Return.program x.Rn))
        (btiCases_shapeG Forms.Branch.RET.exec Forms.Branch.RET.form.seeIndex [4009] x _ rfl real)
            d' hd' c' hc'
    obtain ⟨hb0, hr0⟩ := hreach sX hreach0
    rcases harm with ⟨hd, rfl⟩ | ⟨d0, c0', e, hd0, hc0', _, herr, _⟩
    · obtain ⟨t0, hok, hr, hm⟩ := ret_case_run real x.Rn _ (hshape d hd cs hcs) sExec hb0 hr0
      have hmid' : (cs.prog real d.fields).run sExec = .ok () sMid := by
        rcases hmid with h | ⟨h, _⟩
        · exact h
        · rw [hok] at h; cases h
      rw [hok] at hmid'
      cases hmid'
      exact ⟨sExec, _, hreach0, hproj, hr, hm, hendp, hend' hok⟩
    · obtain ⟨_, hok, _, _⟩ := ret_case_run real x.Rn _ (hshape d0 hd0 c0' hc0') sX hb0 hr0
      rw [hok] at herr
      cases herr

/-- `ret` under an `.instr` cycle: the next PC is the (normalized) return address read from `Xn`
of the executing state, whose user registers are the start state's. -/
theorem ret_step
    [IsaWitness.ModelIface.ModelFacts.ForArch]
    [IsaWitness.ModelIface.ModelFacts.Kit.Memory.Internal.Security.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.Facts.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.PropsWalk.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchWord.Facts]
    [IsaWitness.ModelIface.Step.S3ExecSet.Facts]
    [IsaWitness.ModelIface.Step.S3ExecChain.Facts]
    [IsaWitness.ModelIface.Step.S3MemHelpers.Facts]
    [IsaWitness.ModelIface.Arch.S3Fetch.Facts]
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
    (hreach : ∀ s0 : State, (∃ sF drawn, ReachExec s sF s0 drawn w) →
      (∀ s' : State, s'.regs = Register.SEE.set Forms.Branch.RET.form.seeIndex s0.regs → btiFault
          s' = false) ∧
      RetReady (Register.SEE.set Forms.Branch.RET.form.seeIndex s0.regs) s0.mem)
    (endFp : Footprint)
    (hend : ∀ (sX sExec sMid : State) (d : DecodedForm inv) (cs : Case d.witness.spec.Fields),
      ExecForm real inv w sX sExec d cs → (∃ sF drawn, ReachExec s sF sX drawn w) →
      (cs.prog real d.fields).run sExec = .ok () sMid →
      ∀ l : Loc, (∀ y ∈ endFp, y.overlaps l = false) → Agree [l] sMid.regs t.regs) :
    ∃ sExec : State, projRegs sExec = projRegs s ∧
      t.regs._PC = (retFinal x.Rn (Register.SEE.set Forms.Branch.RET.form.seeIndex sExec.regs))._PC
          ∧
      t.mem = sExec.mem ∧
      ∀ l : Loc, (∀ y ∈ endFp, y.overlaps l = false) →
        Agree [l] (retFinal x.Rn (Register.SEE.set Forms.Branch.RET.form.seeIndex sExec.regs))
            t.regs := by
  obtain ⟨sExec, sMid, _, hp, hr, hm, he, ha⟩ := ret_instr I hI hCL hS4 hP hClean hDraws H hcyc
    w hfw hcf x hx hreach endFp hend
  refine ⟨sExec, hp, ?_, he.memPreserved.trans hm, fun l hl => hr ▸ ha l hl⟩
  rw [he.pcAdvance, hr]
  rfl

end CertiFFI.Card.Rules.Release.Export.SvebM1b
