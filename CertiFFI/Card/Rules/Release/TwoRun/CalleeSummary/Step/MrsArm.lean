/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Step.MrsCycle
public import CertiFFI.Card.Rules.Release.Export.CardCycle
public import IsaWitness.Release.Export.KeyedSys
public import CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Step.Mrs
import IsaWitness.Release.Export.UserSveReached
/-! Successful execution arm for an in-scope TPIDR_EL0 read, including the
impossibility of a first-case SEE retry after a successful register read. -/
open IsaWitness.Release.Export.SvebM1b (BtiShape)
open IsaWitness.Release.Export.SvebM1b (reachFetchHyp)
@[expose] public noncomputable section
open Sail ArmFull IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof
open IsaWitness.Std.UserView IsaWitness.Release.Export CertiFFI.Card.Rules.Release.Export.SvebM1b
open IsaWitness.Forms.System.Missing11 IsaWitness.Release.KeyedSys
open IsaWitness.ModelIface.Model IsaWitness.Forms IsaWitness.Forms.Impl
open CertiFFI.Card.Execution.Proof IsaWitness.Cycle.Proof.S3V2.SeeRetryInv
open ArmFull.Functions IsaWitness.Std.Regime

namespace CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Step
open CertiFFI.Card.Rules.Release.Export
open CertiFFI.Card.Rules.Std.Cycle
open IsaWitness.Release.Export
set_option autoImplicit false
set_option linter.unusedSectionVars false

theorem mrsTpidr_exec {Q : ∀ {α : Type}, State → Call α → Prop} {V : Prog → Prop}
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
    [IsaWitness.ModelIface.Step.StepFacts]
    {real : Type} [SailReal real] [SailReal.Laws real]
    {inv : InventoryWitnesses} {s : State} {c0 : Translate.Cfg} {acc : AccessDescriptor}
    (hS4 : IsaWitness.Std.Cycle.s4_fetchInstr_stmt)
    (H : S3HypFullG (IsaWitness.Forms.Export.Inventory.canon I hI) inv s c0 acc)
    (w : BitVec 32)
    (hcf : classifyForm w = some Mrs.form)
    (rt : BitVec 5) (hx : Mrs.encode (tpidrFields rt) = w)
    (hbti : ∀ s0 : State, (∃ sF drawn, ReachExec s sF s0 drawn w) →
      ∀ s' : State, s'.regs = Register.SEE.set Mrs.form.seeIndex s0.regs → btiFault s' = false)
    (hFgt : FgtTpidrOff s.regs)
    {sF sX sExec : State} {drawn : __InstrEnc × BitVec 32} {d : DecodedForm inv}
    {cs : Case d.witness.spec.Fields}
    (hre : ReachExec s sF sX drawn w) (hform : ExecForm real inv w sX sExec d cs) :
    ∃ t1, (cs.prog real d.fields).run sExec = .ok () t1 ∧ t1.regs.PSTATE.EL = 0#2 ∧
      t1.regs = { Register.SEE.set Mrs.form.seeIndex sX.regs with
        gpr := sX.regs.gpr.setIfInBounds rt.toNat (Register.TPIDR_EL0.get sX.regs) } := by
  have hreach0 : ∃ sF drawn, ReachExec s sF sX drawn w := ⟨sF, drawn, hre⟩
  have hshape := fun (d' : DecodedForm inv) (hd' : classify inv w = some d')
      (c' : Case d'.witness.spec.Fields) (hc' : c' ∈ d'.witness.spec.cases) =>
    case_transfer I hI (real := real) H.invCanon _ Mrs.data rfl w hcf (tpidrFields rt) hx
      (BtiShape Mrs.form.seeIndex [] (Mrs.body false (tpidrFields rt)))
      (mrs_shape (tpidrFields rt) real) d' hd' c' hc'
  have hb0 := hbti sX hreach0
  have hFH := reachFetchHyp H
  have hInv := (IsaWitness.Std.SveV1.sveFetchFrame hFH hre H.memCfg).2.2.2
  have hAg := IsaWitness.Std.Cycle.InstrFrame.reachExec_agree mrsLocs_disjoint hS4 hFH hre
  have hF : s.regs.FeatureImpl = sX.regs.FeatureImpl := by
    have := congrArg (fun q : Regs => q.FeatureImpl) (hAg (.field .FeatureImpl) (by decide))
    simpa [Loc.copy] using this
  have hS : s.regs.bank_BitVec_64 .SCR_EL3 = sX.regs.bank_BitVec_64 .SCR_EL3 := by
    have := congrArg (fun q : Regs => q.bank_BitVec_64 .SCR_EL3)
      (hAg (.bBitVec_64 .SCR_EL3) (by decide))
    simpa [Loc.copy] using this
  have hH : Register.HCR_EL2.get s.regs = Register.HCR_EL2.get sX.regs := by
    have := congrArg (fun q : Regs => q.bank_BitVec_64 .HCR_EL2)
      (hAg (.bBitVec_64 .HCR_EL2) (by decide))
    simpa [Loc.copy, Register.HCR_EL2, Regs.ref_BitVec_64] using this
  have runK : ∀ (d' : DecodedForm inv) (hd' : classify inv w = some d')
      (c' : Case d'.witness.spec.Fields) (hc' : c' ∈ d'.witness.spec.cases),
      ∃ t1, (c'.prog real d'.fields).run sX = .ok () t1 ∧
        t1.regs.PSTATE.EL = 0#2 ∧
        t1.regs = { Register.SEE.set Mrs.form.seeIndex sX.regs with
          gpr := sX.regs.gpr.setIfInBounds rt.toNat (Register.TPIDR_EL0.get sX.regs) } := by
    intro d' hd' c' hc'
    obtain ⟨s', hrun, e', m'⟩ := btiShape_run _ _ _ _ (hshape d' hd' c' hc') sX hb0
    have hTme : featureAt s'.regs .FEAT_TME = false := by rw [e']; exact hInv.1.1.2.1.1.2.1
    have hel : s'.regs.PSTATE.EL = EL0 := by rw [e']; exact hInv.1.1.1.1.user.el0
    have h32 : noAArch32Above s'.regs := by rw [e']; exact hInv.1.1.1.1.user.noAArch32Above
    have h64 : featureAt s'.regs .FEAT_AA64EL0 = true := by
      rw [e']; exact hInv.1.1.1.1.user.aa64el0
    have hFg : FgtTpidrOff s'.regs := fgt_congr (by rw [e']; exact hF)
      (by rw [e']; exact hS) (by rw [e']; exact hH) hFgt
    obtain ⟨u', hu, hr', hm'⟩ := tpidrRead_run rt s' hTme hel h32 h64 hFg
    refine ⟨u', ?_, ?_, ?_⟩
    · rw [hrun, mrsTpidr_body_run, SvebM1b.run_call _ _ s' () u' hu]
      rfl
    · rw [hr']; exact hel
    · rw [hr', e']; rfl
  obtain ⟨hc, _, hroute⟩ := hform
  rcases hroute with ⟨hcl, rfl⟩ | ⟨d0, c0, e, hcl0, hc0, _, hrun0, _⟩
  · exact runK d hcl cs hc
  · obtain ⟨_, ok, _⟩ := runK d0 hcl0 c0 hc0
    rw [ok] at hrun0
    cases hrun0

theorem mrsTpidr_arm {Q : ∀ {α : Type}, State → Call α → Prop} {V : Prog → Prop}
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
    [IsaWitness.ModelIface.Step.StepFacts]
    {real : Type} [SailReal real] [SailReal.Laws real]
    {inv : InventoryWitnesses} {s : State} {c0 : Translate.Cfg} {acc : AccessDescriptor}
    (hS4 : IsaWitness.Std.Cycle.s4_fetchInstr_stmt)
    (H : S3HypFullG (IsaWitness.Forms.Export.Inventory.canon I hI) inv s c0 acc)
    (w : BitVec 32)
    (hcf : classifyForm w = some Mrs.form)
    (rt : BitVec 5) (hx : Mrs.encode (tpidrFields rt) = w)
    (hbti : ∀ s0 : State, (∃ sF drawn, ReachExec s sF s0 drawn w) →
      ∀ s' : State, s'.regs = Register.SEE.set Mrs.form.seeIndex s0.regs → btiFault s' = false)
    (hFgt : FgtTpidrOff s.regs)
    : CardCycle.FormRunOkAt real inv s w := by
  intro sF sX sExec drawn d cs hre hform
  obtain ⟨t, ok, el, -⟩ := mrsTpidr_exec I hI hS4 H w hcf rt hx hbti hFgt hre hform
  exact ⟨t, ok, el⟩

end CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Step
