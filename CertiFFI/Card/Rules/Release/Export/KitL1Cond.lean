/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Rules.Release.Export.KitL1Val
import IsaWitness.Release.Export.UserSveReached
/-!
# IsaWitness.Release.Export.KitL1Cond

Card kit lane L1 (Doug D1999), piece P6: conditional select (`CSEL`/`CSINC`/`CSINV`/`CSNEG`;
`CSET`/`CINC`/`CNEG` aliases). The program is `bumps [4095, 669] (test (holds cond PSTATE)
(setRegs (update .. true) ..) (setRegs (update .. false) ..))` followed by the SPE sample, not a
`RegShape`; the arm is decided by the condition on the flags, which at the executing state are
the user view's at `s`.

* `holdsU` (`holds` on the user view's flags), `holds_nzcv` (`holds` reads only N/Z/C/V),
  `holdsU_eq` (at EL0, `holdsU cond (projRegs m) = holds cond m.regs.PSTATE`);
* `selectU`: the model's `selectValue` at the decided arm, reading only GPRs (`Xn` if the
  condition holds, else `Xm` altered: `CSEL` `Xm`, `CSINC` `Xm + 1`, `CSINV` `~Xm`, `CSNEG`
  `-Xm`; register 31 as a source reads `0` through `rd64`/`rd32`, so `CSET` gives `0`/`1`);
* `SelShape` (= `BtiShape` at the conditional program), `selShape_cases` (every case of the
  form's data has it);
* `SelPost`, `condSel_run`: the program's run from any state is ok, keeps memory, writes `Rd`
  with the selected value and keeps PC, `__BranchTaken`, `PSTATE`, SP, the vector file, FPCR,
  FPSR and TLS; the SPE sample only writes the four SPE sample registers (`sample_keeps`), which
  miss every user location (reviewer-2 (6): if CT reuses this, those four are also outside its
  public locations);
* `btiForm_core`: a BTI-split form's cycle for any program after the decode prefix described by
  a register relation `R` (regForm_instr / regForm_core's argument, with `R` for `Wr`);
* `condSel_user`: the conditional-select cycle: `t`'s GPRs are `s`'s with `Rd` set to
  `selectU .. (projRegs s)`, flags, SP, vlow, FPCR, FPSR and TLS kept.
-/

@[expose] public noncomputable section
open CertiFFI.Card.Rules.Release.Export.SvebM1b
namespace CertiFFI.Card.Rules.Release.Export.KitL1
open IsaWitness.Std IsaWitness.ModelIface.Model IsaWitness.Std.Cycle IsaWitness.Std.UserView
open IsaWitness.Std.Cycle.Proof IsaWitness.Cycle.Proof.User IsaWitness.Cycle.Proof.S3V2.SeeRetryInv
open CertiFFI.Card.Rules.Release.Export.SvebM1b IsaWitness.Std.BtiStep
set_option autoImplicit false

/-- `holds cond` on the user view's flags. -/
def holdsU (cond : BitVec 4) (u : UserRegs) : Bool :=
  IsaWitness.Forms.Impl.Forms.Conditional.holds cond
    { (default : ProcState) with N := u.n, Z := u.z, C := u.c, V := u.v }

/-- `holds` reads only the flags. -/
theorem holds_nzcv (cond : BitVec 4) (p : ProcState) :
    IsaWitness.Forms.Impl.Forms.Conditional.holds cond p =
      IsaWitness.Forms.Impl.Forms.Conditional.holds cond
        { (default : ProcState) with N := p.N, Z := p.Z, C := p.C, V := p.V } := rfl

/-- At EL0, `holdsU` on the user view is the model's `holds` on `PSTATE` (reviewer-2: cards may
cite either). -/
theorem holdsU_eq (cond : BitVec 4) (m : State) (h : m.regs.PSTATE.EL = 0#2) :
    holdsU cond (projRegs m) =
      IsaWitness.Forms.Impl.Forms.Conditional.holds cond m.regs.PSTATE := by
  obtain ⟨hn, hz, hc, hv⟩ := projRegs_nzcv m h
  rw [holds_nzcv cond m.regs.PSTATE, holdsU, hn, hz, hc, hv]

/-- The selected value over the user view: `Xn` if the condition holds, else `Xm` altered
(`CSEL`: `Xm`; `CSINC`: `Xm + 1`; `CSINV`: `~Xm`; `CSNEG`: `~Xm + 1 = -Xm`); 32-bit forms
zero-extend. -/
def selectU (inc inv : Bool) (o : IsaWitness.Forms.Impl.Forms.Conditional.Operands)
    (u : UserRegs) : BitVec 64 :=
  IsaWitness.Forms.Impl.Forms.Conditional.selectValue inc inv (holdsU o.condition u) o
    (onGpr (gprVec u))

/-- The case-program shape of a conditional select at operands `o`. -/
def SelShape (see : Int) (ks : List Nat) (inc inv : Bool)
    (o : IsaWitness.Forms.Impl.Forms.Conditional.Operands) (p : Prog) : Prop :=
  ∃ bti : Bool, p = decodePrefix see ks (if bti then .test btiFault
    (.call (fun s => .exc (.branchTargetException (pcBits s))) fun _ =>
      IsaWitness.Forms.Impl.Forms.Conditional.execProg (.select inc inv) o)
    (IsaWitness.Forms.Impl.Forms.Conditional.execProg (.select inc inv) o)
    else IsaWitness.Forms.Impl.Forms.Conditional.execProg (.select inc inv) o)

/-- The user-visible effect of a conditional select's run from registers `a` (the arm decided by
the condition on `a`'s flags), as a relation to the end registers `b`. -/
def SelPost (incr invt : Bool) (o : IsaWitness.Forms.Impl.Forms.Conditional.Operands)
    (a b : Regs) : Prop :=
  b.gpr = a.gpr.setIfInBounds o.Rd.toNat (IsaWitness.Forms.Impl.Forms.Conditional.selectValue incr
    invt (IsaWitness.Forms.Impl.Forms.Conditional.holds o.condition a.PSTATE) o a) ∧
  b._PC = a._PC ∧ Register.__BranchTaken.get b = Register.__BranchTaken.get a ∧
  b.PSTATE = a.PSTATE ∧ b.SP_EL0 = a.SP_EL0 ∧ b._Z = a._Z ∧ b.FPCR = a.FPCR ∧ b.FPSR = a.FPSR ∧
  b.bank_BitVec_64 .TPIDR_EL0 = a.bank_BitVec_64 .TPIDR_EL0 ∧
  b.bank_BitVec_64 .TPIDRRO_EL0 = a.bank_BitVec_64 .TPIDRRO_EL0

/-- The SPE sample keeps every register `SelPost` names. -/
private theorem sample_keeps (taken : Bool) (r : Regs) :
    let r' := IsaWitness.Forms.Impl.Forms.Conditional.recordSample taken r
    r'.gpr = r.gpr ∧ r'._PC = r._PC ∧ Register.__BranchTaken.get r' = Register.__BranchTaken.get r ∧
      r'.PSTATE = r.PSTATE ∧ r'.SP_EL0 = r.SP_EL0 ∧ r'._Z = r._Z ∧ r'.FPCR = r.FPCR ∧
      r'.FPSR = r.FPSR ∧ r'.bank_BitVec_64 .TPIDR_EL0 = r.bank_BitVec_64 .TPIDR_EL0 ∧
      r'.bank_BitVec_64 .TPIDRRO_EL0 = r.bank_BitVec_64 .TPIDRRO_EL0 := by
  intro r'
  simp only [r', IsaWitness.Forms.Impl.Forms.Conditional.recordSample,
    IsaWitness.ModelIface.RegGet.SPESampleOpType_set,
    IsaWitness.ModelIface.RegGet.SPESampleClass_set,
    IsaWitness.ModelIface.RegGet.SPESampleSubclass_set,
    IsaWitness.ModelIface.RegGet.SPESampleEvents_set]
  simp [RegMap.set]

/-- **The run of a conditional select** from any state: ok, memory kept, `SelPost`. -/
theorem condSel_run (incr invt : Bool) (o : IsaWitness.Forms.Impl.Forms.Conditional.Operands)
    (s : State) :
    ∃ t, (IsaWitness.Forms.Impl.Forms.Conditional.execProg (.select incr invt) o).run s =
      .ok () t ∧ SelPost incr invt o s.regs t.regs ∧ t.mem = s.mem := by
  simp only [IsaWitness.Forms.Impl.Forms.Conditional.execProg,
    IsaWitness.Forms.Impl.Forms.Conditional.drawSites, IsaWitness.Forms.Impl.BtiStep.bumps,
    List.foldr, IsaWitness.Std.Prog.run_bump, SvebM1b.run_test,
    IsaWitness.Forms.Impl.Forms.Conditional.branchProg, IsaWitness.Std.Prog.run_setRegs,
    IsaWitness.Forms.Impl.Forms.Conditional.sampleProg]
  have h1 : (bumpState 669 (bumpState 4095 s)).regs = s.regs := rfl
  have m1 : (bumpState 669 (bumpState 4095 s)).mem = s.mem := rfl
  generalize bumpState 669 (bumpState 4095 s) = s1 at h1 m1 ⊢
  rw [h1]
  generalize hc : IsaWitness.Forms.Impl.Forms.Conditional.holds o.condition s.regs.PSTATE = c
  have key : ∀ taken : Bool, taken = IsaWitness.Forms.Impl.Forms.Conditional.holds o.condition
      s.regs.PSTATE →
      ∃ t, (IsaWitness.Std.Prog.test (fun s => Register.SPESampleInFlight.get s.regs)
        (IsaWitness.Std.Prog.setRegs
          (fun _ => IsaWitness.Forms.Impl.Forms.Conditional.recordSample taken)
          IsaWitness.Forms.Impl.Forms.Conditional.sampleFootprint IsaWitness.Std.Prog.done)
        IsaWitness.Std.Prog.done).run
        { s1 with regs :=
          IsaWitness.Forms.Impl.Forms.Conditional.update (.select incr invt) taken o s.regs } =
          .ok () t ∧
        SelPost incr invt o s.regs t.regs ∧ t.mem = s.mem := by
    intro taken htk
    subst htk
    have hu : SelPost incr invt o s.regs
        (IsaWitness.Forms.Impl.Forms.Conditional.update (.select incr invt)
          (IsaWitness.Forms.Impl.Forms.Conditional.holds o.condition s.regs.PSTATE) o s.regs) := by
      obtain ⟨k0, k1, k2, k3, k4, k5, k6⟩ := writeX64_kept o.Rd
        (IsaWitness.Forms.Impl.Forms.Conditional.selectValue incr invt
          (IsaWitness.Forms.Impl.Forms.Conditional.holds o.condition s.regs.PSTATE) o s.regs) s.regs
      obtain ⟨h1, h2, -⟩ := SvebM1b.writeX64_hW o.Rd
        (IsaWitness.Forms.Impl.Forms.Conditional.selectValue incr invt
          (IsaWitness.Forms.Impl.Forms.Conditional.holds o.condition s.regs.PSTATE) o s.regs) s.regs
      exact ⟨writeX64_gprA _ _ _, h1, h2, k0, k1, k2, k3, k4, k5, k6⟩
    rw [SvebM1b.run_test]
    split
    · refine ⟨_, rfl, ?_, m1⟩
      obtain ⟨g, p, b, ps, sp, z, fc, fs, t1, t2⟩ := hu
      obtain ⟨g', p', b', ps', sp', z', fc', fs', t1', t2'⟩ := sample_keeps
        (IsaWitness.Forms.Impl.Forms.Conditional.holds o.condition s.regs.PSTATE)
        (IsaWitness.Forms.Impl.Forms.Conditional.update (.select incr invt)
          (IsaWitness.Forms.Impl.Forms.Conditional.holds o.condition s.regs.PSTATE) o s.regs)
      exact ⟨g'.trans g, p'.trans p, b'.trans b, ps'.trans ps, sp'.trans sp, z'.trans z,
        fc'.trans fc, fs'.trans fs, t1'.trans t1, t2'.trans t2⟩
    · exact ⟨_, rfl, hu, m1⟩
  subst hc
  cases hh : IsaWitness.Forms.Impl.Forms.Conditional.holds o.condition s.regs.PSTATE
  · simpa [hh] using key false hh.symm
  · simpa [hh] using key true hh.symm

/-- Every case of a conditional select's form data has `SelShape` at its operands. -/
theorem selShape_cases {F : Type} (incr invt : Bool)
    (operands : F → IsaWitness.Forms.Impl.Forms.Conditional.Operands) (see : Int) (ks : List Nat)
    (x : F) (real : Type) [SailReal real] :
    ∀ c ∈ IsaWitness.Forms.Impl.BtiStep.cases
        (IsaWitness.Forms.Impl.Forms.Conditional.execSpec (.select incr invt) operands) see ks,
      SelShape see ks incr invt (operands x) (c.prog real x) :=
  btiCases_shapeG _ see ks x _ rfl real

variable {Q : ∀ {α : Type}, State → Call α → Prop} {V : Prog → Prop}
  (I : IsaWitness.Forms.Api.Instance Q V) (hI : I.data = IsaWitness.Forms.Export.data)
  [IsaWitness.Forms.Export.Inventory.MissingSysValid Q V]

/-- **A BTI-split form's cycle**, for any program `P0` after the decode prefix whose run from
every state is ok, keeps memory and relates the registers by `R`; `R` keeps PC,
`__BranchTaken` and EL. The executing state `sExec` (reached, same user view, EL0), `t`'s PC is
`s`'s plus 4, `t` has `sExec`'s memory, and the program's end registers `b` with
`R (SEE.set see sExec.regs) b` agree with `t` outside `InstrFrame.endFp`. -/
theorem btiForm_core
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
    (hcyc : InstrCycle real inv s t) (hs0 : s.regs.PSTATE.EL = 0#2)
    (w : BitVec 32)
    (hfw : ∀ w' sF, __FetchInstr s.regs._PC s = .ok (.__A64, w') sF → w' = w)
    (f : Form) (D : FormData f) (hdata : IsaWitness.Forms.Export.Inventory.fullData f = some D)
    (hcf : classifyForm w = some f)
    (see : Int) (ks : List Nat) (P0 : Prog) (x : D.Fields) (hx : D.encode x = w)
    (hprog : ∀ c ∈ D.cases, BtiShape see ks P0 (c.prog real x))
    (R : Regs → Regs → Prop)
    (hP0 : ∀ s' : State, ∃ t0, P0.run s' = .ok () t0 ∧ R s'.regs t0.regs ∧ t0.mem = s'.mem)
    (hR : ∀ a b : Regs, R a b → b._PC = a._PC ∧
      Register.__BranchTaken.get b = Register.__BranchTaken.get a ∧ b.PSTATE.EL = a.PSTATE.EL)
    (hbti : ∀ s0 : State, (∃ sF drawn, ReachExec s sF s0 drawn w) →
      ∀ s' : State, s'.regs = Register.SEE.set see s0.regs → btiFault s' = false)
    (hend : ∀ (sX sExec sMid : State) (dd : DecodedForm inv) (cs : Case dd.witness.spec.Fields),
      ExecForm real inv w sX sExec dd cs → (∃ sF drawn, ReachExec s sF sX drawn w) →
      (cs.prog real dd.fields).run sExec = .ok () sMid →
      ∀ l : Loc, (∀ y ∈ InstrFrame.endFp, y.overlaps l = false) → Agree [l] sMid.regs t.regs) :
    ∃ sExec : State, (∃ sF drawn, ReachExec s sF sExec drawn w) ∧
      projRegs sExec = projRegs s ∧ sExec.regs.PSTATE.EL = 0#2 ∧
      t.regs._PC = s.regs._PC + 4#64 ∧ t.mem = sExec.mem ∧
      ∃ b : Regs, R (Register.SEE.set see sExec.regs) b ∧
        ∀ l : Loc, (∀ y ∈ InstrFrame.endFp, y.overlaps l = false) → Agree [l] b t.regs := by
  have hfinal := hcyc.2.2.2
  obtain ⟨_, hout, hnexc, _⟩ := hcyc
  cases hout with
  | exc cls h => exact absurd h (hnexc cls)
  | instr w' sFetch sX sExec sMid d cs hform hfetch hexec hmid hendp _ =>
    have hw : w' = w := hfw w' sFetch hfetch
    subst hw
    have hreach0 := hexec
    obtain ⟨sF, drawn, hreach⟩ := hexec
    have hproj : projRegs sExec = projRegs s :=
      CertiFFI.Card.Execution.Proof.projRegs_of_execForm hCL hS4 hP hClean hDraws H hreach hform
    have hend' := hend sX sExec sMid d cs hform hreach0
    obtain ⟨hcs, _, harm⟩ := hform
    have hrun : ∀ (d' : DecodedForm inv) (hd' : classify inv w' = some d')
        (c' : Case d'.witness.spec.Fields) (hc' : c' ∈ d'.witness.spec.cases) (s0 : State)
        (hb : ∀ s' : State, s'.regs = Register.SEE.set see s0.regs → btiFault s' = false),
        ∃ t0, (c'.prog real d'.fields).run s0 = .ok () t0 ∧
          R (Register.SEE.set see s0.regs) t0.regs ∧ t0.mem = s0.mem := by
      intro d' hd' c' hc' s0 hb
      have hsh := case_transfer I hI (real := real) H.invCanon f D hdata w' hcf x hx
        (BtiShape see ks P0) hprog d' hd' c' hc'
      obtain ⟨s', hr, e', m'⟩ := btiShape_run see ks P0 _ hsh s0 hb
      obtain ⟨t0, h0, r0, k0⟩ := hP0 s'
      exact ⟨t0, hr.trans h0, e' ▸ r0, k0.trans m'⟩
    rcases harm with ⟨hd, rfl⟩ | ⟨d0, c0', e, hd0, hc0', _, herr, _⟩
    · obtain ⟨t0, hok, hregs, hmem⟩ := hrun d hd cs hcs sExec (hbti sExec hreach0)
      have hmid' : (cs.prog real d.fields).run sExec = .ok () sMid := by
        rcases hmid with h | ⟨h, _⟩
        · exact h
        · rw [hok] at h; cases h
      rw [hok] at hmid'
      cases hmid'
      obtain ⟨hWpc, hWbt, hWel⟩ := hR _ _ hregs
      have hEL : sExec.regs.PSTATE.EL = 0#2 := by
        have h1 := hendp.elPreserved
        rw [hWel] at h1
        rw [← hfinal, h1]
        rfl
      have hpc : sExec.regs._PC = s.regs._PC := by
        have h2 := congrArg UserRegs.pc hproj
        simpa [projRegs, hEL, hs0] using h2
      refine ⟨sExec, hreach0, hproj, hEL, ?_, hendp.memPreserved.trans hmem, _, hregs,
        hend' hok⟩
      have h3 := hendp.pcAdvance
      rw [hWbt, hWpc] at h3
      rw [h3]
      have hb : Register.__BranchTaken.get (Register.SEE.set see sExec.regs) = false := by
        obtain ⟨_, _, r⟩ := hreach0
        exact (IsaWitness.Std.SveV1.reachedPc ⟨H.ready, H.hacc, H.tr, H.noResidual, H.noStep,
          H.hnoReset, H.hnoIllegal, H.syncCfg, H.nonSecure, H.hdataBacked⟩ r).2
      rw [hb, ← hpc]
      rfl
    · obtain ⟨t0, hok, _⟩ := hrun d0 hd0 c0' hc0' sX (hbti sX hreach0)
      rw [hok] at herr
      cases herr

/-- **P6: a conditional-select cycle.** -/
theorem condSel_user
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
    (hcyc : InstrCycle real inv s t) (hs0 : s.regs.PSTATE.EL = 0#2)
    (w : BitVec 32)
    (hfw : ∀ w' sF, __FetchInstr s.regs._PC s = .ok (.__A64, w') sF → w' = w)
    (f : Form) (D : FormData f) (hdata : IsaWitness.Forms.Export.Inventory.fullData f = some D)
    (hcf : classifyForm w = some f)
    (see : Int) (ks : List Nat) (incr invt : Bool)
    (o : IsaWitness.Forms.Impl.Forms.Conditional.Operands)
    (x : D.Fields) (hx : D.encode x = w)
    (hprog : ∀ c ∈ D.cases, SelShape see ks incr invt o (c.prog real x))
    (hbti : ∀ s0 : State, (∃ sF drawn, ReachExec s sF s0 drawn w) →
      ∀ s' : State, s'.regs = Register.SEE.set see s0.regs → btiFault s' = false)
    (hend : ∀ (sX sExec sMid : State) (dd : DecodedForm inv) (cs : Case dd.witness.spec.Fields),
      ExecForm real inv w sX sExec dd cs → (∃ sF drawn, ReachExec s sF sX drawn w) →
      (cs.prog real dd.fields).run sExec = .ok () sMid →
      ∀ l : Loc, (∀ y ∈ InstrFrame.endFp, y.overlaps l = false) → Agree [l] sMid.regs t.regs) :
    ∃ sExec : State, (∃ sF drawn, ReachExec s sF sExec drawn w) ∧
      projRegs sExec = projRegs s ∧ t.regs._PC = s.regs._PC + 4#64 ∧ t.mem = sExec.mem ∧
      t.regs.gpr = s.regs.gpr.setIfInBounds o.Rd.toNat (selectU incr invt o (projRegs s)) ∧
      (t.regs.PSTATE.N = s.regs.PSTATE.N ∧ t.regs.PSTATE.Z = s.regs.PSTATE.Z ∧
        t.regs.PSTATE.C = s.regs.PSTATE.C ∧ t.regs.PSTATE.V = s.regs.PSTATE.V) ∧
      t.regs.SP_EL0 = s.regs.SP_EL0 ∧
      (∀ i : Fin 32, (t.regs._Z[i]).extractLsb' 0 128 = (s.regs._Z[i]).extractLsb' 0 128) ∧
      t.regs.FPCR = s.regs.FPCR ∧ t.regs.FPSR = s.regs.FPSR ∧
      t.regs.bank_BitVec_64 .TPIDR_EL0 = s.regs.bank_BitVec_64 .TPIDR_EL0 ∧
      t.regs.bank_BitVec_64 .TPIDRRO_EL0 = s.regs.bank_BitVec_64 .TPIDRRO_EL0 := by
  obtain ⟨sExec, hreach, hp, hEL, hpc, hm, b, hb, ha⟩ := btiForm_core I hI hCL hS4 hP hClean
    hDraws H hcyc hs0 w hfw f D hdata hcf see ks
    (IsaWitness.Forms.Impl.Forms.Conditional.execProg (.select incr invt) o) x hx hprog
    (SelPost incr invt o) (condSel_run incr invt o)
    (fun _ _ h => ⟨h.2.1, h.2.2.1, congrArg ProcState.EL h.2.2.2.1⟩) hbti hend
  obtain ⟨bg, -, -, bP, bS, bZ, bF, bFs, bT, bTr⟩ := hb
  obtain ⟨kN, kZ, kC, kV⟩ := nzcv_of_endAgree ha
  obtain ⟨kS, kZr, kF, kFs, kT, kTr⟩ := kept_of_endAgree ha
  obtain ⟨xn, xz, xc, xv⟩ := projRegs_nzcv sExec hEL
  obtain ⟨sn, sz, sc, sv⟩ := projRegs_nzcv s hs0
  have un := congrArg UserRegs.n hp
  have uz := congrArg UserRegs.z hp
  have uc := congrArg UserRegs.c hp
  have uv := congrArg UserRegs.v hp
  have uS := congrArg UserRegs.sp hp
  have uV := congrArg UserRegs.vlow hp
  have uF := congrArg UserRegs.fpControl hp
  have uFs := congrArg UserRegs.fpStatus hp
  have uT := congrArg UserRegs.tlsRW hp
  have uTr := congrArg UserRegs.tlsRO hp
  simp only [projRegs] at uS uV uF uFs uT uTr
  have hPN : (Register.SEE.set see sExec.regs).PSTATE = sExec.regs.PSTATE := rfl
  refine ⟨sExec, hreach, hp, hpc, hm, ?_, ⟨?_, ?_, ?_, ?_⟩, kS.trans (bS.trans uS),
    fun i => ?_, kF.trans (bF.trans uF), kFs.trans (bFs.trans uFs), kT.trans (bT.trans uT),
    kTr.trans (bTr.trans uTr)⟩
  · rw [gpr_of_endAgree ha, bg, see_gpr, gpr_of_projRegs hp]
    congr 1
    have hh : IsaWitness.Forms.Impl.Forms.Conditional.holds o.condition
        (Register.SEE.set see sExec.regs).PSTATE = holdsU o.condition (projRegs s) := by
      rw [hPN, ← hp, holdsU_eq _ _ hEL]
    rw [hh, selectU, gprVec_projRegs]
    show IsaWitness.Forms.Impl.Forms.Conditional.selectValue incr invt _ o
        (onGpr (Register.SEE.set see sExec.regs).gpr) = _
    rw [see_gpr, gpr_of_projRegs hp]
  · rw [kN, bP, hPN, ← xn, un, sn]
  · rw [kZ, bP, hPN, ← xz, uz, sz]
  · rw [kC, bP, hPN, ← xc, uc, sc]
  · rw [kV, bP, hPN, ← xv, uv, sv]
  · rw [kZr, bZ]
    exact congrFun uV i

end CertiFFI.Card.Rules.Release.Export.KitL1
