/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Rules.Release.Export.SvebRegForm
public import CertiFFI.Card.Rules.Cycle.Interface.ProgramRun
public import IsaWitness.Cycle.Export.InstructionFacts.Proof.User.FetchProjection
public import IsaWitness.Cycle.Export.InstructionFacts.Proof.User.SvcDecoded
public import IsaWitness.Cycle.Export.InstructionFacts.Proof.User.SeeProjection
public import CertiFFI.Card.Execution.Proof.ProjOfExec
public import IsaWitness.Cycle.Export.InstructionFacts.Proof.User.EntryProjection
import IsaWitness.Release.Export.UserSveReached

/-!
# `Release.Export.SvebRegFormStep`: an `.instr` cycle of a register form (Doug D1746; M1b B1a)

For a cycle `InstrCycle s t` whose fetched word `w` decodes to a register form (`regForm_case_run`):
the executing state `sExec` has the cycle start's user registers (User `IsaWitness.Release.Export.Proof.projRegs_of_execForm`), the
form's program ends at `Wr (SEE.set see sExec.regs)`, and the end of the instruction keeps every
location outside `endFp` (hypothesis `hend`, M1a P5-1 `endAgree`) and advances the PC by 4.

Hypothesis kinds: `hP`, `hClean`, `hDraws` are release facts (supplied argument-free by the release
chain at `s3Canon`); `hend` and `hfw` are discharged by `SvebStepHyps.hend_of` / `hfw_of_fetch`;
`hpure` is `pure_AccessDescriptor`; the rest are card facts.
-/

@[expose] public section
namespace CertiFFI.Card.Rules.Release.Export.SvebM1b
open IsaWitness.Std IsaWitness.ModelIface.Model IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof
open IsaWitness.Std.UserView IsaWitness.Cycle.Proof.User IsaWitness.Cycle.Proof.S3V2.SeeRetryInv
set_option autoImplicit false

variable {Q : ∀ {α : Type}, State → Call α → Prop} {V : Prog → Prop}
  (I : IsaWitness.Forms.Api.Instance Q V) (hI : I.data = IsaWitness.Forms.Export.data)
  [IsaWitness.Forms.Export.Inventory.MissingSysValid Q V]

theorem regForm_instr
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
    (f : Form) (D : FormData f) (hdata : IsaWitness.Forms.Export.Inventory.fullData f = some D)
    (hcf : classifyForm w = some f)
    (see : Int) (ks sites : List Nat) (Wr : Regs → Regs) (fp : Footprint)
    (x : D.Fields) (hx : D.encode x = w)
    (hprog : ∀ c ∈ D.cases, RegShape see ks sites Wr fp (c.prog real x))
    (hbti : ∀ s0 : State, (∃ sF drawn, ReachExec s sF s0 drawn w) →
      ∀ s' : State, s'.regs = Register.SEE.set see s0.regs → btiFault s' = false)
    (endFp : Footprint)
    (hend : ∀ (sX sExec sMid : State) (d : DecodedForm inv) (cs : Case d.witness.spec.Fields),
      ExecForm real inv w sX sExec d cs → (∃ sF drawn, ReachExec s sF sX drawn w) →
      (cs.prog real d.fields).run sExec = .ok () sMid →
      ∀ l : Loc, (∀ y ∈ endFp, y.overlaps l = false) → Agree [l] sMid.regs t.regs) :
    ∃ sExec sMid : State, (∃ sF drawn, ReachExec s sF sExec drawn w) ∧
      projRegs sExec = projRegs s ∧ sMid.regs = Wr (Register.SEE.set see sExec.regs) ∧
      sMid.mem = sExec.mem ∧ EndOfInstructionPost sMid t ∧
      ∀ l : Loc, (∀ y ∈ endFp, y.overlaps l = false) → Agree [l] sMid.regs t.regs := by
  obtain ⟨_, hout, hnexc, _⟩ := hcyc
  cases hout with
  | exc cls h => exact absurd h (hnexc cls)
  | instr w' sFetch sX sExec sMid d cs hform hfetch hexec hmid hendp _ =>
    have hw : w' = w := hfw w' sFetch hfetch
    subst hw
    have hreach0 := hexec
    obtain ⟨sF, drawn, hreach⟩ := hexec
    have hproj : projRegs sExec = projRegs s :=
      IsaWitness.Release.Export.Proof.projRegs_of_execForm hCL hS4 hP hClean hDraws H hreach hform
    have hend' := hend sX sExec sMid d cs hform hreach0
    obtain ⟨hcs, _, harm⟩ := hform
    have hrun := fun (d' : DecodedForm inv) (hd' : classify inv w' = some d')
        (c' : Case d'.witness.spec.Fields) (hc' : c' ∈ d'.witness.spec.cases) (s0 : State)
        (hb : ∀ s' : State, s'.regs = Register.SEE.set see s0.regs → btiFault s' = false) =>
      regForm_case_run I hI (real := real) H.invCanon f D hdata w' hcf see ks sites Wr fp x hx hprog
        d' hd' c' hc' s0 hb
    rcases harm with ⟨hd, rfl⟩ | ⟨d0, c0, e, hd0, hc0, _, herr, _⟩
    · obtain ⟨t0, hok, hregs, hmem⟩ := hrun d hd cs hcs sExec (hbti sExec hreach0)
      have hmid' : (cs.prog real d.fields).run sExec = .ok () sMid := by
        rcases hmid with h | ⟨h, _⟩
        · exact h
        · rw [hok] at h; cases h
      rw [hok] at hmid'
      cases hmid'
      exact ⟨sExec, _, hreach0, hproj, hregs, hmem, hendp, hend' hok⟩
    · obtain ⟨t0, hok, _⟩ := hrun d0 hd0 c0 hc0 sX (hbti sX hreach0)
      rw [hok] at herr
      cases herr

/-- **One register-form step.** Under `regForm_instr`'s hypotheses, with the cycle starting at
EL0, and `Wr` keeping the PC, `__BranchTaken`
and the EL: the PC advances by 4, and `t` agrees with `Wr (SEE.set see sExec.regs)` outside
`endFp`, where `sExec` has the start state's user registers. -/
theorem regForm_step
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
    (see : Int) (ks sites : List Nat) (Wr : Regs → Regs) (fp : Footprint)
    (x : D.Fields) (hx : D.encode x = w)
    (hprog : ∀ c ∈ D.cases, RegShape see ks sites Wr fp (c.prog real x))
    (hbti : ∀ s0 : State, (∃ sF drawn, ReachExec s sF s0 drawn w) →
      ∀ s' : State, s'.regs = Register.SEE.set see s0.regs → btiFault s' = false)
    (hW : ∀ r : Regs, (Wr r)._PC = r._PC ∧
      Register.__BranchTaken.get (Wr r) = Register.__BranchTaken.get r ∧
      (Wr r).PSTATE.EL = r.PSTATE.EL)
    (endFp : Footprint)
    (hend : ∀ (sX sExec sMid : State) (d : DecodedForm inv) (cs : Case d.witness.spec.Fields),
      ExecForm real inv w sX sExec d cs → (∃ sF drawn, ReachExec s sF sX drawn w) →
      (cs.prog real d.fields).run sExec = .ok () sMid →
      ∀ l : Loc, (∀ y ∈ endFp, y.overlaps l = false) → Agree [l] sMid.regs t.regs) :
    ∃ sExec : State, projRegs sExec = projRegs s ∧ t.regs._PC = s.regs._PC + 4#64 ∧
      t.mem = sExec.mem ∧ ∀ l : Loc, (∀ y ∈ endFp, y.overlaps l = false) →
        Agree [l] (Wr (Register.SEE.set see sExec.regs)) t.regs := by
  have hfinal := hcyc.2.2.2
  obtain ⟨sExec, sMid, hreach, hp, hm, hmm, he, ha⟩ :=
    regForm_instr I hI hCL hS4 hP hClean hDraws H hcyc
    w hfw f D hdata hcf see ks sites Wr fp x hx hprog hbti endFp hend
  obtain ⟨hWpc, hWbt, hWel⟩ := hW (Register.SEE.set see sExec.regs)
  have hEL : sExec.regs.PSTATE.EL = 0#2 := by
    have h1 := he.elPreserved
    rw [hm, hWel] at h1
    rw [← hfinal, h1]
    rfl
  have hpc : sExec.regs._PC = s.regs._PC := by
    have h2 := congrArg UserRegs.pc hp
    simpa [projRegs, hEL, hs0] using h2
  refine ⟨sExec, hp, ?_, he.memPreserved.trans hmm, fun l hl => hm ▸ ha l hl⟩
  have h3 := he.pcAdvance
  rw [hm, hWbt, hWpc] at h3
  rw [h3]
  have hb : Register.__BranchTaken.get (Register.SEE.set see sExec.regs) = false := by
    obtain ⟨_, _, r⟩ := hreach
    exact (IsaWitness.Std.SveV1.reachedPc ⟨H.ready, H.hacc, H.tr, H.noResidual, H.noStep,
      H.hnoReset, H.hnoIllegal, H.syncCfg, H.nonSecure, H.hdataBacked⟩ r).2
  rw [hb, ← hpc]
  rfl

end CertiFFI.Card.Rules.Release.Export.SvebM1b
