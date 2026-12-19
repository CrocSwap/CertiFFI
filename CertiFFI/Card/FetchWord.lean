/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Rules.Release.TwoRun.SecKeep
public import CertiFFI.Card.Rules.Release.Export.CodeFetchView
public import CertiFFI.Card.Rules.Release.Export.SveV1Closed
public import CertiFFI.Card.Bridge.Release.TwoRun.CycleFetchPair

@[expose] public section
namespace CertiFFI.Card.FetchWord
open Sail ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.ModelIface.Model IsaWitness.Std.UserView
open IsaWitness.Std.TwoRun
open IsaWitness.ModelIface.Step.TwoRun.WalkCongr
open IsaWitness.Release.Export.CodeFetchView CertiFFI.Card.Rules.Release.Export.CodeFetchView CertiFFI.Card.Rules.Release.Export.CodeFetchView
set_option autoImplicit false

private theorem walkRegsEq_fetchInstrRegs_none (r : Regs) :
    WalkRegsEq r (IsaWitness.ModelIface.Step.TwoRun.fetchInstrRegs r none) := by
  refine ⟨rfl, rfl, rfl, rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl,
    fun _ _ => rfl, ?_, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩
  intro reg hreg
  have hne : reg ≠ .__InstructionStep := by
    intro h; subst h; exact absurd hreg (by decide)
  simp [IsaWitness.ModelIface.Step.TwoRun.fetchInstrRegs, Register.__InstructionStep,
    Register.BTypeCompatible, Regs.ref_Bool, hne]

/-- The fetch scope at the fetch-register update holds at the state itself. -/
private theorem inScope_of_fetchInstrRegs_none [IsaWitness.ModelIface.Step.StepFacts]
    {s : State} {va : BitVec 64} {acc : AccessDescriptor} {c : Translate.Cfg}
    (hI : Translate.InScope
      { s with regs := IsaWitness.ModelIface.Step.TwoRun.fetchInstrRegs s.regs none } va acc c) :
    Translate.InScope s va acc c := by
  have hw := walkRegsEq_symm (walkRegsEq_fetchInstrRegs_none s.regs)
  have hs : SamePub (fun _ => True)
      { s with regs := IsaWitness.ModelIface.Step.TwoRun.fetchInstrRegs s.regs none } s :=
    samePub_of_sameNonReg ⟨hw, rfl⟩
  have hcfg : Translate.cfgAt s va =
      Translate.cfgAt
        { s with regs := IsaWitness.ModelIface.Step.TwoRun.fetchInstrRegs s.regs none } va :=
    CertiFFI.Card.Rules.Release.TwoRun.cfgAt_eq_of_walkRegsEqHDE_closed (walkRegsEqHDE_of_walkRegsEq
      (walkRegsEq_fetchInstrRegs_none s.regs)) va
  have hrv := fun {α : Type} {m : SailM α} (hm : WalkCongr m) => runVal_eq_of_walkCongr hm hs
  refine {
    cfg := hcfg.trans hI.cfg
    el0 := hI.el0
    nonsecure := hI.nonsecure
    kind := hI.kind
    plain := hI.plain
    s1on := (hrv (WalkCongrLeaf.ArmFull.Functions.AArch64_S1Enabled c.regime
      acc.acctype)).symm.trans hI.s1on
    execEL0 := hI.execEL0
    aarch64 := hI.aarch64
    aa64el0 := hI.aa64el0
    noA32 := hI.noA32
    curSS := (hrv (WalkCongrLeaf.ArmFull.Functions.CurrentSecurityState ())).symm.trans hI.curSS
    noSPE := hI.noSPE
    debugQuiet := by
      have hg := hrv (WalkCongrLeaf.ArmFull.Functions.AArch64_GenerateDebugExceptions ())
      have hh := hrv (WalkCongrLeaf.ArmFull.Functions.HaltOnBreakpointOrWatchpoint ())
      rw [← hg, ← hh]; exact hI.debugQuiet
    descMem := hI.descMem
  }

/-- A fetch-ready state with code in the EL0 view has a successful instruction fetch. -/
theorem fetch_of_fetchReady {pubMem : Nat → Prop} {u : State}
    {b0 b1 b2 b3 : BitVec 8}
    (hr : IsaWitness.Release.TwoRun.FetchReady pubMem u)
    (hc : CodeAtPC u u.regs._PC b0 b1 b2 b3) :
    ∃ t, (__FetchInstr u.regs._PC : SailM (__InstrEnc × BitVec 32)) u =
      .ok (.__A64, codeWord b0 b1 b2 b3) t := by
  haveI := IsaWitness.Std.SveV1.stepSupplier
  obtain ⟨acc, c, -, -, hacc, -, -, hin, -⟩ := hr.inScope
  have hsc : IsaWitness.ModelIface.Arch.S3Fetch.FetchScopeF u :=
    ⟨hr.el0, hr.a64, hr.legal, hr.aligned, hr.ssOff, acc, c, hacc,
      inScope_of_fetchInstrRegs_none hin⟩
  obtain ⟨t', ht⟩ := IsaWitness.ModelIface.Arch.S3Fetch.Facts.s4_fetchInstr_mapped
    (self := CertiFFI.Card.Rules.Release.Export.SveV1Closed.arch_S3Fetch) u hsc _ (fetchWord_of_code hc)
  exact ⟨t', ht⟩

/-- At a fetch-ready state whose PC holds code bytes `b0 … b3` in the EL0 view, every
successful fetch at the PC returns the A64 word of those bytes. -/
theorem fetch_eq_of_fetchReady {pubMem : Nat → Prop} {u t : State}
    {b0 b1 b2 b3 : BitVec 8} {f : __InstrEnc × BitVec 32}
    (hr : IsaWitness.Release.TwoRun.FetchReady pubMem u)
    (hc : CodeAtPC u u.regs._PC b0 b1 b2 b3)
    (hf : (__FetchInstr u.regs._PC : SailM (__InstrEnc × BitVec 32)) u = .ok f t) :
    f = (.__A64, codeWord b0 b1 b2 b3) := by
  obtain ⟨_, ht⟩ := fetch_of_fetchReady hr hc
  rw [ht] at hf
  cases hf
  rfl

end CertiFFI.Card.FetchWord
